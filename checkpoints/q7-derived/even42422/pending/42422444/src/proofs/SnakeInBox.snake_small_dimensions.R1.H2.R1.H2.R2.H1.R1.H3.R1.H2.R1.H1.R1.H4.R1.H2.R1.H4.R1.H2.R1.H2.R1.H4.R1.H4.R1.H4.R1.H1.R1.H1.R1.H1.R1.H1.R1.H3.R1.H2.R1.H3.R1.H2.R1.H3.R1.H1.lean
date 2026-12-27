import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s34046 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 17046790270) (lf 90117) (lf 90117)) (node (lf 15235063971) (lf 139646433312820) (lf 15235063971) (lf 15235063971)) (node (lf 48933166948361) (lf 1130493676355878932) (lf 48933166948361) (lf 48933166948361)) (node (lf 3449251) (lf 6494001586253917896712) (lf 3449251) (lf 3449251))) (node (node (lf 13490004101) (lf 109961632464968) (lf 13490004101) (lf 13490004101)) (node (lf 26941055131685) (lf 868410) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232775720983) (lf 1130534358689366042) (lf 52232775720983) (lf 52232775720983)) (node (lf 3424565) (lf 7969741118750436147220) (lf 3424565) (lf 3424565))) (node (node (lf 10403094675) (lf 123158187737128) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 1026943873765376072) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 57731273252903) (lf 1130534359494672422) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539321) (lf 7453277329477995986980) (lf 3539321) (lf 3539321))) (node (node (lf 86871821664394) (lf 9150449846254446313516) (lf 86871821664394) (lf 86871821664394)) (node (lf 106115691389105) (lf 1103464381204840456) (lf 106115691389105) (lf 106115691389105)) (node (lf 2056419) (lf 138001997692998) (lf 2056419) (lf 2056419)) (node (lf 116560446799883) (lf 972881980096708670) (lf 116560446799883) (lf 116560446799883)))) (node (node (node (lf 1597573) (lf 139646433312779) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 954873084379725878) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 113263322349706) (lf 1130488178931875862) (lf 113263322349706) (lf 113263322349706)) (node (lf 3260687) (lf 7453277314084833198088) (lf 3260687) (lf 3260687))) (node (node (lf 702640716170477700) (lf 15302099044) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 130303739076749) (lf 954873085050814528) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101272265) (lf 1130514567882424352) (lf 15101272265) (lf 15101272265)) (node (lf 3440961) (lf 8191102048734865047574) (lf 3440961) (lf 3440961))) (node (node (lf 14295408773) (lf 704552) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925142) (lf 1736810) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 57731273498697) (lf 1130534359763107882) (lf 57731273498697) (lf 57731273498697)) (node (lf 14228357255) (lf 882806693175001126) (lf 14228357255) (lf 14228357255))) (node (node (lf 4228128799) (lf 1026943871886327852) (lf 4228128799) (lf 4228128799)) (node (lf 6644392003) (lf 1130507969201946632) (lf 6644392003) (lf 6644392003)) (node (lf 8523800663) (lf 134706147213416) (lf 8523800663) (lf 8523800663)) (lf 139647037456442))) (node (node (node (lf 1409392645) (lf 116559776546860) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 139650191573046) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1827023) (lf 1130512368188047382) (lf 1827023) (lf 1827023)) (node (lf 3277083) (lf 7969885227341442498568) (lf 3277083) (lf 3277083))) (node (node (lf 1695889) (lf 1026915279751708712) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 126456722931776) (lf 7449600047) (lf 7449600047)) (node (lf 139652943691934) (lf 1130507971080994852) (lf 139652943691934) (lf 139652943691934)) (node (lf 3277145) (lf 999881587628425238) (lf 3277145) (lf 3277145))) (node (node (lf 14563860629) (lf 125351439925288) (lf 14563860629) (lf 14563860629)) (node (lf 12953559213) (lf 139653010145366) (lf 12953559213) (lf 12953559213)) (node (lf 1941677) (lf 134704671424600) (lf 1941677) (lf 1941677)) (node (lf 1138728) (lf 7969786166841337839658) (lf 1138728) (lf 1138728))) (node (node (lf 14966579351) (lf 125351036928052) (lf 14966579351) (lf 14966579351)) (node (lf 125908377215173) (lf 1130488178260787212) (lf 125908377215173) (lf 125908377215173)) (node (lf 136905708437688) (lf 7305577260705321746440) (lf 136905708437688) (lf 136905708437688)) (lf 123158725189704))) (node (node (node (lf 1105927) (lf 100066027585590) (lf 1105927) (lf 1105927)) (node (lf 57727649128457) (lf 1116998268757737530) (lf 57727649128457) (lf 57727649128457)) (node (lf 1728595) (lf 1103475377529241626) (lf 1728595) (lf 1728595)) (node (lf 3457321) (lf 828753600296828940) (lf 3457321) (lf 3457321))) (node (node (lf 11879456909) (lf 900819985864507432) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 1026937276695609416) (lf 1466419) (lf 1466419)) (node (lf 57731139264549) (lf 1130500274633703462) (lf 57731139264549) (lf 57731139264549)) (node (lf 3539307) (lf 792721502327144480) (lf 3539307) (lf 3539307))) (node (node (lf 14564139145) (lf 1116987273641361452) (lf 14564139145) (lf 14564139145)) (node (lf 96114251527134608588390430) (lf 17046683754) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1941681) (lf 1130534361105285182) (lf 1941681) (lf 1941681)) (node (lf 123156846141484) (lf 891817192172601406) (lf 123156846141484) (lf 123156846141484))) (node (node (lf 12953329821) (lf 125358553464884) (lf 12953329821) (lf 12953329821)) (node (lf 98531217821735768226848774) (lf 1130512367516958732) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 140203773386943) (lf 6125039683181291503624) (lf 140203773386943) (lf 140203773386943)) (lf 126452897726550)))) (node (node (node (node (lf 286727) (lf 15033491562) (lf 286727) (lf 286727)) (node (lf 12013887651) (lf 1026920777309962294) (lf 12013887651) (lf 12013887651)) (node (lf 119310502125765) (lf 1130496974890811412) (lf 119310502125765) (lf 119310502125765)) (node (lf 3227913) (lf 7453232278088559411208) (lf 3227913) (lf 3227913))) (node (node (lf 221195) (lf 1035937875927810120) (lf 221195) (lf 221195)) (node (lf 1351106279510458404) (lf 126458870415418) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1777753) (lf 1130494776672829472) (lf 1777753) (lf 1777753)) (node (lf 3408183) (lf 7305793440084505690132) (lf 3408183) (lf 3408183))) (node (node (lf 12013723795) (lf 116561654906920) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 8486529204579442917448) (lf 105015777091751) (lf 105015777091751)) (node (lf 108203214782563847118798886) (lf 1130507971483648042) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359103) (lf 101166076461092) (lf 3359103) (lf 3359103))) (node (node (lf 103914386186389) (lf 9150485875051465343020) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115288670369) (lf 1103469878763061256) (lf 106115288670369) (lf 106115288670369)) (node (lf 1859763) (lf 1130522267282505802) (lf 1859763) (lf 1859763)) (node (lf 1026920777309929483) (lf 999906876395864132) (lf 1026920777309929483) (lf 1026920777309929483)))) (node (node (node (lf 1204363) (lf 109961632350248) (lf 1204363) (lf 1204363)) (node (lf 125355869642914) (lf 1026937275487649846) (lf 125355869642914) (lf 125355869642914)) (node (lf 614469) (lf 1130493676490096662) (lf 614469) (lf 614469)) (node (lf 3195157) (lf 891813890416492552) (lf 3195157) (lf 3195157))) (node (node (lf 139275) (lf 17046929534) (lf 139275) (lf 139275)) (node (lf 8707709976289488486540) (lf 8486403099391829803072) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1826911) (lf 1130525562998865952) (lf 1826911) (lf 1826911)) (node (lf 3195205) (lf 792716004769005590) (lf 3195205) (lf 3195205))) (node (node (lf 47832446984211) (lf 139646433148968) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953526455) (lf 126458871316582) (lf 12953526455) (lf 12953526455)) (node (lf 57731273269289) (lf 1130514568956166192) (lf 57731273269289) (lf 57731273269289)) (node (lf 1278091) (lf 999900283486847014) (lf 1278091) (lf 1278091))) (node (node (lf 6375596059) (lf 9150620983040286703660) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 1103492968507588616) (lf 15235326147) (lf 15235326147)) (node (lf 17114800375) (lf 6124949611188743929864) (lf 17114800375) (lf 17114800375)) (lf 116561117970439))) (node (node (node (lf 4630814725) (lf 1116987276057837612) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981061849222) (lf 1117015865104990262) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714443) (lf 1103503964563554326) (lf 16040714443) (lf 16040714443)) (node (lf 3244321) (lf 7969903241739952013320) (lf 3244321) (lf 3244321))) (node (node (lf 1695879) (lf 1144008871808172072) (lf 1695879) (lf 1695879)) (node (lf 35737416605737) (lf 1035951072483262528) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709958062240) (lf 1130512369127571492) (lf 123709958062240) (lf 123709958062240)) (node (lf 3391845) (lf 7010528444612839030810) (lf 3391845) (lf 3391845))) (node (node (lf 12416376969) (lf 1144040757645852712) (lf 12416376969) (lf 12416376969)) (node (lf 1564735) (lf 15302656100) (lf 1564735) (lf 1564735)) (node (lf 61030076833871) (lf 16845832296) (lf 61030076833871) (lf 61030076833871)) (node (lf 126452897726504) (lf 7305766430581369323562) (lf 126452897726504) (lf 126452897726504))) (node (node (lf 1297071879269629968) (lf 1026926274868150324) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 1026937276696404162) (lf 1130493675819008012) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 2089211) (lf 5903633718300100444168) (lf 2089211) (lf 2089211)) (lf 109960223342664))) (node (node (node (lf 581639) (lf 1278010) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 109958276907066) (lf 1400875) (lf 1400875)) (node (lf 14295916739) (lf 138001058578458) (lf 14295916739) (lf 14295916739)) (node (lf 3260715) (lf 7010528436916257636364) (lf 3260715) (lf 3260715))) (node (node (lf 1187977) (lf 1026920777309929512) (lf 1187977) (lf 1187977)) (node (lf 3959873587) (lf 1144030867007455304) (lf 3959873587) (lf 3959873587)) (node (lf 1603338648727339044) (lf 1103489671985922086) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3285391) (lf 7969885240535582031904) (lf 3285391) (lf 3285391))) (node (node (lf 972878684649324680) (lf 8486322023603420708908) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 140200551833759) (lf 1117019166458445926) (lf 140200551833759) (lf 140200551833759)) (node (lf 811059) (lf 1103500669115629636) (lf 811059) (lf 811059)) (node (lf 105557411659787) (lf 999906881764573252) (lf 105557411659787) (lf 105557411659787))) (node (node (lf 123708011454621) (lf 125351037157428) (lf 123708011454621) (lf 123708011454621)) (node (lf 8486430125394151096454) (lf 1103503963892465676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1148555359906676926) (lf 7453205256490795139080) (lf 1148555359906676926) (lf 1148555359906676926)) (lf 1835019)))) (node (node (node (node (lf 286739) (lf 139653010145291) (lf 286739) (lf 286739)) (node (lf 29139809902627) (lf 1144014369366425654) (lf 29139809902627) (lf 29139809902627)) (node (lf 14564270277) (lf 1130507970007253012) (lf 14564270277) (lf 14564270277)) (node (lf 3178765) (lf 7305676339897124077576) (lf 3178765) (lf 3178765))) (node (node (lf 1269899) (lf 125358553923684) (lf 1269899) (lf 1269899)) (node (lf 97318390292621) (lf 1035953265466703930) (lf 97318390292621) (lf 97318390292621)) (node (lf 1549304248486510664) (lf 134702523744288) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3440955) (lf 891794097059708948) (lf 3440955) (lf 3440955))) (node (node (lf 1220629) (lf 1035937872303685672) (lf 1220629) (lf 1220629)) (node (lf 105015642841255) (lf 9150620998433449492552) (lf 105015642841255) (lf 105015642841255)) (node (lf 131407143297191) (lf 1130512369530224682) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473791) (lf 972867686445547556) (lf 3473791) (lf 3473791))) (node (node (lf 720662262378037388) (lf 1144030865128407084) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 869299194036617376) (lf 1103473177297993736) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 2007269) (lf 1103512764146368586) (lf 2007269) (lf 2007269)) (node (lf 14227554315) (lf 972886378143219782) (lf 14227554315) (lf 14227554315)))) (node (node (node (lf 1597587) (lf 15033663528) (lf 1597587) (lf 1597587)) (node (lf 30239321546787) (lf 12214517814) (lf 30239321546787) (lf 30239321546787)) (node (lf 5302214727) (lf 1130496975025029142) (lf 5302214727) (lf 5302214727)) (node (lf 3211543) (lf 8191210127429340741640) (lf 3211543) (lf 3211543))) (node (node (lf 647185) (lf 819749693805658152) (lf 647185) (lf 647185)) (node (lf 3288719399) (lf 1026937276158738496) (lf 3288719399) (lf 3288719399)) (node (lf 12913288357382309134366) (lf 1103473179177041956) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3260743) (lf 101165136936982) (lf 3260743) (lf 3260743))) (node (node (lf 84023517546408279781031942) (lf 16643981352) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136352328261814) (lf 139652204839018) (lf 136352328261814) (lf 136352328261814)) (node (lf 66527500509225) (lf 1130534360165761072) (lf 66527500509225) (lf 66527500509225)) (node (lf 94560953106443) (lf 8191210143922015158310) (lf 94560953106443) (lf 94560953106443))) (node (node (lf 10805829787) (lf 12214255668) (lf 10805829787) (lf 10805829787)) (node (lf 15235375299) (lf 1103503963624030216) (lf 15235375299) (lf 15235375299)) (node (lf 17114783927) (lf 7305541231908302716936) (lf 17114783927) (lf 17114783927)) (lf 123158188318784))) (node (node (node (lf 13221568645) (lf 109961632350260) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 9371981917422762115126) (lf 22542605918217) (lf 22542605918217)) (node (lf 15101190345) (lf 1103512760656707606) (lf 15101190345) (lf 15101190345)) (node (lf 3260709) (lf 999873891047030792) (lf 3260709) (lf 3260709))) (node (node (lf 1140957193) (lf 426024) (lf 1140957193) (lf 1140957193)) (node (lf 11215841098488869093392) (lf 1026926275271098432) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6778806339) (lf 1103503965503078436) (lf 6778806339) (lf 6778806339)) (node (lf 3408231) (lf 101165405372442) (lf 3408231) (lf 3408231))) (node (node (lf 12416458901) (lf 864785690750517292) (lf 12416458901) (lf 12416458901)) (node (lf 35738356211759) (lf 17047486590) (lf 35738356211759) (lf 35738356211759)) (node (lf 13503516619794991923246) (lf 1130511271360757822) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 94561490010123) (lf 891813893100847152) (lf 94561490010123) (lf 94561490010123))) (node (node (lf 158333969637392) (lf 13422362676) (lf 158333969637392) (lf 158333969637392)) (node (lf 1026937276495052932) (lf 1130496974353940492) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2007229) (lf 7231799291609604079624) (lf 2007229) (lf 2007229)) (lf 1736843))) (node (node (node (lf 1630343) (lf 900825489059938368) (lf 1630343) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 14227947578) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 117112149942421) (lf 1130511268944838682) (lf 117112149942421) (lf 117112149942421)) (node (lf 3457325) (lf 792710507210866700) (lf 3457325) (lf 3457325))) (node (node (lf 1204243) (lf 14227554344) (lf 1204243) (lf 1204243)) (node (lf 169328347856932) (lf 109958277021768) (lf 169328347856932) (lf 169328347856932)) (node (lf 1099008066820260036) (lf 1103492970520854566) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3359091) (lf 828753601907441700) (lf 3359091) (lf 3359091))) (node (node (lf 10404224882845061103626) (lf 123156845510700) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1144019871287656606) (lf 9150621013826612281444) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 2056437) (lf 1103512763743715396) (lf 2056437) (lf 2056437)) (node (lf 425991) (lf 108864000032838) (lf 425991) (lf 425991))) (node (node (lf 8265006124671624773776) (lf 868404) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1646665) (lf 1103512759985618956) (lf 1646665) (lf 1646665)) (node (lf 3219847) (lf 6125057697579801018376) (lf 3219847) (lf 3219847)) (lf 15435874315)))) (node (node (node (node (lf 1106053) (lf 126452897759334) (lf 1106053) (lf 1106053)) (node (lf 55528894308389) (lf 8412580088802280210486) (lf 55528894308389) (lf 55528894308389)) (node (lf 1663051) (lf 1130525562193559572) (lf 1663051) (lf 1663051)) (node (lf 3293453) (lf 828759097586614280) (lf 3293453) (lf 3293453))) (node (node (lf 9887652990688889487364) (lf 139652205084798) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390243469) (lf 1144040757645852730) (lf 97318390243469) (lf 97318390243469)) (node (lf 136903762026697) (lf 1103489671583268896) (lf 136903762026697) (lf 136903762026697)) (node (lf 3277119) (lf 720658410730946582) (lf 3277119) (lf 3277119))) (node (node (lf 14295408787) (lf 15034122280) (lf 14295408787) (lf 14295408787)) (node (lf 135802505322647) (lf 126458065109078) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108012517094375590) (lf 1130525563669954602) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 10470088744) (lf 7305703377987562766374) (lf 10470088744) (lf 10470088744))) (node (node (lf 846764701413179532) (lf 126455380754476) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 5033730115) (lf 1130500272620437512) (lf 5033730115) (lf 5033730115)) (node (lf 8121147495) (lf 1103512765085892696) (lf 8121147495) (lf 8121147495)) (node (lf 125351036928011) (lf 999917871512141912) (lf 125351036928011) (lf 125351036928011)))) (node (node (node (lf 872488965) (lf 136349911810088) (lf 872488965) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 125356540198966) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449731143) (lf 1103486372377247766) (lf 7449731143) (lf 7449731143)) (node (lf 3326231) (lf 7969876220142187741192) (lf 3326231) (lf 3326231))) (node (node (lf 81605370723245044590002182) (lf 116559775629352) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 1144030866470584384) (lf 4228243499) (lf 4228243499)) (node (lf 123160269275294) (lf 1130500274499485732) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244363) (lf 8191246163922941165590) (lf 3244363) (lf 3244363))) (node (node (lf 819742003734659206) (lf 15033253928) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1414164371814629418) (lf 17046683734) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1630363545429098538) (lf 134703463465030) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 105557411561483) (lf 891803992664358950) (lf 105557411561483) (lf 105557411561483))) (node (node (lf 10671579287) (lf 14227554356) (lf 10671579287) (lf 10671579287)) (node (lf 11953940559313576148996) (lf 1103512759717183496) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 206716307161192) (lf 5534689829625983565832) (lf 206716307161192) (lf 206716307161192)) (lf 116561654906887))) (node (node (node (lf 11074183301) (lf 15033663540) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241161) (lf 12885426234) (lf 57727112241161) (lf 57727112241161)) (node (lf 15101141137) (lf 1103472078994309146) (lf 15101141137) (lf 15101141137)) (node (lf 3260711) (lf 7305631306099873546252) (lf 3260711) (lf 3260711))) (node (node (lf 3288473609) (lf 7113965608) (lf 3288473609) (lf 3288473609)) (node (lf 12953460909) (lf 9372062987713613070400) (lf 12953460909) (lf 12953460909)) (node (lf 15369789603) (lf 1103512761596231716) (lf 15369789603) (lf 15369789603)) (node (lf 3359083) (lf 828753601639006240) (lf 3359083) (lf 3359083))) (node (node (lf 14564139157) (lf 123156845461548) (lf 14564139157) (lf 14564139157)) (node (lf 69823216705591) (lf 15435907174) (lf 69823216705591) (lf 69823216705591)) (node (lf 16040911055) (lf 1130522266477199422) (lf 16040911055) (lf 16040911055)) (node (lf 900814492534374444) (lf 7969885249331675054128) (lf 900814492534374444) (lf 900814492534374444))) (node (node (lf 12953329823) (lf 109958276907060) (lf 12953329823) (lf 12953329823)) (node (lf 56630687899719) (lf 1103486371706159116) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826438225983) (lf 675614717875765256) (lf 69826438225983) (lf 69826438225983)) (lf 1106006))) (node (node (node (lf 9740205138888510980100) (lf 123158188490816) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11544125578) (lf 139646433148986) (lf 11544125578) (lf 11544125578)) (node (lf 9002984002601856041108) (lf 1130522264061280282) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260721) (lf 7305586274501646270484) (lf 3260721) (lf 3260721))) (node (node (lf 1812127763) (lf 139646432919592) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 125357748158536) (lf 1499191) (lf 1499191)) (node (lf 1099008066820014244) (lf 1130525563401519142) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3408249) (lf 7305676355290286866468) (lf 3408249) (lf 3408249))) (node (node (lf 87421711769747) (lf 954868685662060588) (lf 87421711769747) (lf 87421711769747)) (node (lf 175926223028272) (lf 1103458883646619656) (lf 175926223028272) (lf 175926223028272)) (node (lf 2056439) (lf 1130522267014070342) (lf 2056439) (lf 2056439)) (node (lf 139646432870411) (lf 7969885257028256448574) (lf 139646432870411) (lf 139646432870411))) (node (node (lf 2886000675) (lf 136354475212852) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745223) (lf 1130488178797658132) (lf 57730333745223) (lf 57730333745223)) (node (lf 3285391) (lf 7453223270889304653832) (lf 3285391) (lf 3285391)) (lf 1138794))))) (node (node (node (node (node (lf 155653) (lf 125359359058020) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 1144050653250650164) (lf 11476983971) (lf 11476983971)) (node (lf 57729259970569) (lf 1103473178103300116) (lf 57729259970569) (lf 57729259970569)) (node (lf 3383707) (lf 828753600028393480) (lf 3383707) (lf 3383707))) (node (node (lf 900799099506311300) (lf 13423050824) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055131661) (lf 16643981370) (lf 26941055131661) (lf 26941055131661)) (node (lf 48934106488855) (lf 1103472079396962336) (lf 48934106488855) (lf 48934106488855)) (node (lf 3473717) (lf 7305703368091958116372) (lf 3473717) (lf 3473717))) (node (node (lf 12013707411) (lf 1026926274868150312) (lf 12013707411) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 1035951073020133448) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 56631493189671) (lf 1130500274902138922) (lf 56631493189671) (lf 56631493189671)) (node (lf 3187075) (lf 7969786163542802956324) (lf 3187075) (lf 3187075))) (node (node (lf 88521223397525) (lf 900814489246040108) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691389089) (lf 1130485978969063432) (lf 106115691389089) (lf 106115691389089)) (node (lf 2056403) (lf 1103512763877933126) (lf 2056403) (lf 2056403)) (node (lf 100064618528822) (lf 7969885260326791331908) (lf 100064618528822) (lf 100064618528822)))) (node (node (node (lf 1204359) (lf 94568469332008) (lf 1204359) (lf 1204359)) (node (lf 125905692565667) (lf 900819986804178998) (lf 125905692565667) (lf 125905692565667)) (node (lf 13826089098) (lf 1103469879702585366) (lf 13826089098) (lf 13826089098)) (node (lf 3293455) (lf 7969786148149640167432) (lf 3293455) (lf 3293455))) (node (node (lf 774698310208405636) (lf 15436316774) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 6936768500368374268044) (lf 900825484362317888) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16711950553) (lf 1103500666699710496) (lf 16711950553) (lf 16711950553)) (node (lf 3522881) (lf 7231916392896497319958) (lf 3522881) (lf 3522881))) (node (node (lf 117108525670533) (lf 15033090088) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076626847213796245654) (lf 16644735096) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 57731273498665) (lf 138001058758704) (lf 57731273498665) (lf 57731273498665)) (node (lf 14228357259) (lf 891813892429758502) (lf 14228357259) (lf 14228357259))) (node (node (lf 6375612447) (lf 1117015864433901612) (lf 6375612447) (lf 6375612447)) (node (lf 13356277955) (lf 1103489669972656136) (lf 13356277955) (lf 13356277955)) (node (lf 8523800631) (lf 138004682096744) (lf 8523800631) (lf 8523800631)) (lf 139646432919563))) (node (node (node (lf 2483134469) (lf 11544002604) (lf 2483134469) (lf 2483134469)) (node (lf 127005875298467) (lf 1026943872557416502) (lf 127005875298467) (lf 127005875298467)) (node (lf 1958095) (lf 1103492969447112726) (lf 1958095) (lf 1958095)) (node (lf 3293467) (lf 8191246156226359771144) (lf 3293467) (lf 3293467))) (node (node (lf 1302667) (lf 1035922479140667432) (lf 1302667) (lf 1302667)) (node (lf 1450033) (lf 12885770304) (lf 1450033) (lf 1450033)) (node (lf 15101321433) (lf 1103489671851704356) (lf 15101321433) (lf 15101321433)) (node (lf 3277151) (lf 1071939182069088278) (lf 3277151) (lf 3277151))) (node (node (lf 10805764233) (lf 1117018059967332392) (lf 10805764233) (lf 10805764233)) (node (lf 12953559197) (lf 1035953265466703958) (lf 12953559197) (lf 12953559197)) (node (lf 15906676909) (lf 134705074077790) (lf 15906676909) (lf 15906676909)) (node (lf 15033491496) (lf 909828291207708714) (lf 15033491496) (lf 15033491496))) (node (node (lf 14966841503) (lf 7114014772) (lf 14966841503) (lf 14966841503)) (node (lf 117111478853765) (lf 1103469879031496716) (lf 117111478853765) (lf 117111478853765)) (node (lf 1121531563521802424) (lf 7969660047360073564168) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1026930675263766600))) (node (node (node (lf 73735) (lf 116560447635510) (lf 73735) (lf 73735)) (node (lf 10920940892388331929636) (lf 109956934729786) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5839151171) (lf 1130496975293464602) (lf 5839151171) (lf 5839151171)) (node (lf 3162411) (lf 7305658327697637818380) (lf 3162411) (lf 3162411))) (node (node (lf 1187981) (lf 116560446799912) (lf 1187981) (lf 1187981)) (node (lf 3691421747) (lf 1035944475950366792) (lf 3691421747) (lf 3691421747)) (node (lf 55531981545509) (lf 134702523793446) (lf 55531981545509) (lf 55531981545509)) (node (lf 3162479) (lf 891813892027105312) (lf 3162479) (lf 3162479))) (node (node (lf 828750302433935496) (lf 1144008871808237612) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 106115691372703) (lf 139654620758136) (lf 106115691372703) (lf 106115691372703)) (node (lf 15973843120) (lf 1103490773510832196) (lf 15973843120) (lf 15973843120)) (node (lf 123156845395979) (lf 909831590682116158) (lf 123156845395979) (lf 123156845395979))) (node (node (lf 15100813469) (lf 139652204838964) (lf 15100813469) (lf 15100813469)) (node (lf 98531217821735768159698950) (lf 1103492968776024076) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1148555360443678942) (lf 6493974564656153624584) (lf 1148555360443678942) (lf 1148555360443678942)) (lf 126450683002891)))) (node (node (node (node (lf 155659) (lf 15033253899) (lf 155659) (lf 155659)) (node (lf 15235113123) (lf 1035927976698921014) (lf 15235113123) (lf 15235113123)) (node (lf 14564270279) (lf 1130500273425743892) (lf 14564270279) (lf 14564270279)) (node (lf 3260681) (lf 7969741112153366380552) (lf 3260681) (lf 3260681))) (node (node (lf 352267) (lf 14228357206) (lf 352267) (lf 352267)) (node (lf 1351104630041640972) (lf 15033253946) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 66526426882121) (lf 1103475377931894816) (lf 66526426882121) (lf 66526426882121)) (node (lf 3424567) (lf 882786897804951572) (lf 3424567) (lf 3424567))) (node (node (lf 14161207443) (lf 109956934729768) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 9150611991234194735176) (lf 105015777091735) (lf 105015777091735)) (node (lf 108203214755541699262988326) (lf 1103489672254357546) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3383707) (lf 882795693897973796) (lf 3383707) (lf 3383707))) (node (node (lf 103914386186381) (lf 14228488236) (lf 103914386186381) (lf 103914386186381)) (node (lf 869299194305118384) (lf 1130491476527284232) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1728691) (lf 1130525565817438282) (lf 1728691) (lf 1728691)) (node (lf 1144014369366392843) (lf 7969903275824812474438) (lf 1144014369366392843) (lf 1144014369366392843)))) (node (node (node (lf 1335435) (lf 14228357160) (lf 1335435) (lf 1335435)) (node (lf 125355399856260) (lf 1035944474742407222) (lf 125355399856260) (lf 125355399856260)) (node (lf 5033730061) (lf 1103473178237517846) (lf 5033730061) (lf 5033730061)) (node (lf 3227925) (lf 972878683709308936) (lf 3227925) (lf 3227925))) (node (node (lf 139271) (lf 125359359230052) (lf 139271) (lf 139271)) (node (lf 8707709974640019669132) (lf 900825485704495168) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1576312102153994270) (lf 134700912672800) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3162439) (lf 891813891356016662) (lf 3162439) (lf 3162439))) (node (node (lf 10256632915856606773254) (lf 1835048) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136902151184567) (lf 136354475966584) (lf 136902151184567) (lf 136902151184567)) (node (lf 66527500738633) (lf 1130522265537675312) (lf 66527500738633) (lf 66527500738633)) (node (lf 15033663623) (lf 101166210678822) (lf 15033663623) (lf 15033663623))) (node (node (lf 4228112407) (lf 1116987273641803820) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 1130514566271811592) (lf 13624729795) (lf 13624729795)) (node (lf 16712130791) (lf 6272523563778688778248) (lf 16712130791) (lf 16712130791)) (lf 116561117970443))) (node (node (node (lf 9463472261) (lf 1144008873822109740) (lf 9463472261) (lf 9463472261)) (node (lf 126456052375686) (lf 1144037462869262390) (lf 126456052375686) (lf 126456052375686)) (node (lf 14966972615) (lf 1130525562327777302) (lf 14966972615) (lf 14966972615)) (node (lf 3277089) (lf 8191327221019652587528) (lf 3277089) (lf 3277089))) (node (node (lf 1695903) (lf 105557411659816) (lf 1695903) (lf 1695903)) (node (lf 35737416605713) (lf 123158188081216) (lf 35737416605713) (lf 35737416605713)) (node (lf 1859683) (lf 1103492970386636836) (lf 1859683) (lf 1859683)) (node (lf 3424613) (lf 7453250302382673575962) (lf 3424613) (lf 3424613))) (node (node (lf 14563860617) (lf 136347495776296) (lf 14563860617) (lf 14563860617)) (node (lf 35738356244535) (lf 15436873830) (lf 35738356244535) (lf 35738356244535)) (node (lf 69826438324303) (lf 134706147819630) (lf 69826438324303) (lf 69826438324303)) (node (lf 126450682626059) (lf 8191210146121038413866) (lf 126450682626059) (lf 126450682626059))) (node (node (lf 158331889238032) (lf 105560230330420) (lf 158331889238032) (lf 158331889238032)) (node (lf 954873085387358340) (lf 1103473177566429196) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 2056429) (lf 6051207670890045292552) (lf 2056429) (lf 2056429)) (lf 1117002667811340360))) (node (node (node (lf 1122439) (lf 125354795368506) (lf 1122439) (lf 1122439)) (node (lf 58827026571307) (lf 1736762) (lf 58827026571307) (lf 58827026571307)) (node (lf 14295916691) (lf 1103486372645683226) (lf 14295916691) (lf 14295916691)) (node (lf 3309867) (lf 7969759128750899150860) (lf 3309867) (lf 3309867))) (node (node (lf 11879587985) (lf 1144014369366392872) (lf 11879587985) (lf 11879587985)) (node (lf 12282388643) (lf 123158724788296) (lf 12282388643) (lf 12282388643)) (node (lf 1603336999258325028) (lf 1130511269750145062) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3309935) (lf 891800694129475616) (lf 3309935) (lf 3309935))) (node (node (lf 972878685320429704) (lf 864785690750566444) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 105565935550622) (lf 1144040764222718054) (lf 105565935550622) (lf 105565935550622)) (node (lf 679987) (lf 1103503967650562116) (lf 679987) (lf 679987)) (node (lf 109960223064116) (lf 107764488405060) (lf 109960223064116) (lf 109960223064116))) (node (node (lf 12953329809) (lf 1835060) (lf 12953329809) (lf 12953329809)) (node (lf 1035937878814244998) (lf 1130525561656688652) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 3162371) (lf 7969714090555602108424) (lf 3162371) (lf 3162371)) (lf 1835147)))) (node (node (node (node (lf 548883) (lf 125351439925259) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 954868686333149238) (lf 55528894275619) (lf 55528894275619)) (node (lf 13490495625) (lf 1130514567077117972) (lf 13490495625) (lf 13490495625)) (node (lf 3195149) (lf 7453250292487068925960) (lf 3195149) (lf 3195149))) (node (node (lf 1400971) (lf 126458065551462) (lf 1400971) (lf 1400971)) (node (lf 103915460059301) (lf 125351439925306) (lf 103915460059301) (lf 103915460059301)) (node (lf 123709622493385) (lf 138001058627616) (lf 123709622493385) (lf 123709622493385)) (node (lf 3473723) (lf 972858890352525332) (lf 3473723) (lf 3473723))) (node (node (lf 1243022085866012676) (lf 1117002666804314152) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 105015642841239) (lf 1736790) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108016365720846534) (lf 1130514568553513002) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3539327) (lf 828755801064947750) (lf 3539327) (lf 3539327))) (node (node (lf 846764701413228692) (lf 1035922479141011500) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 869298094524989600) (lf 1130494775062216712) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 2007253) (lf 1130534361910591562) (lf 2007253) (lf 2007253)) (node (lf 1105978) (lf 8781623065464292442182) (lf 1105978) (lf 1105978)))) (node (node (node (lf 1597603) (lf 125354795368488) (lf 1597603) (lf 1597603)) (node (lf 30239724216359) (lf 1026920777310191670) (lf 30239724216359) (lf 30239724216359)) (node (lf 6375989323) (lf 1130500273559961622) (lf 6375989323) (lf 6375989323)) (node (lf 3227927) (lf 855758702970912776) (lf 3227927) (lf 3227927))) (node (node (lf 385035) (lf 94561892663336) (lf 385035) (lf 385035)) (node (lf 4228259887) (lf 1035944475413495872) (lf 4228259887) (lf 4228259887)) (node (lf 140202833862863) (lf 1130494776941264932) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293511) (lf 8191210135125922136086) (lf 3293511) (lf 3293511))) (node (node (lf 10671546515) (lf 17046683688) (lf 10671546515) (lf 10671546515)) (node (lf 34638576115755) (lf 15301640278) (lf 34638576115755) (lf 34638576115755)) (node (lf 13282128667113555558440) (lf 134702926594110) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3489988619) (lf 855775195645329446) (lf 3489988619) (lf 3489988619))) (node (node (lf 10805829783) (lf 100062672109620) (lf 10805829783) (lf 10805829783)) (node (lf 8338874188302428700867) (lf 1130525561388253192) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16577781943) (lf 7453115184498247565320) (lf 16577781943) (lf 16577781943)) (lf 123158187737099))) (node (node (node (lf 10000375941) (lf 14228357172) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241189) (lf 1144014369366818870) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695945) (lf 1130534358420930582) (lf 1695945) (lf 1695945)) (node (lf 3162407) (lf 1071931485487693832) (lf 3162407) (lf 3162407))) (node (node (lf 2214731789) (lf 15032811560) (lf 2214731789) (lf 2214731789)) (node (lf 11215908654132681342992) (lf 9371972915721065496640) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7181492323) (lf 1130525563267301412) (lf 7181492323) (lf 7181492323)) (node (lf 3424615) (lf 7453340374375221149722) (lf 3424615) (lf 3424615))) (node (node (lf 14563942549) (lf 900814488306352172) (lf 14563942549) (lf 14563942549)) (node (lf 69823350956087) (lf 126459138850916) (lf 69823350956087) (lf 69823350956087)) (node (lf 13503584176538449985582) (lf 1130512370872401982) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 94561892663307) (lf 972878686393663536) (lf 94561892663307) (lf 94561892663307))) (node (node (lf 10805829789) (lf 123158724673588) (lf 10805829789) (lf 10805829789)) (node (lf 1026937276696404100) (lf 1130500272888872972) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1941693) (lf 7305586267904576503816) (lf 1941693) (lf 1941693)) (lf 15034122375))) (node (node (node (lf 1122313) (lf 116561118724160) (lf 1122313) (lf 1122313)) (node (lf 90068884532267570048622602) (lf 139652204838970) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 119311307415701) (lf 1130512368456482842) (lf 119311307415701) (lf 119311307415701)) (node (lf 3522861) (lf 101164465848332) (lf 3522861) (lf 3522861))) (node (node (lf 1543675923) (lf 475176) (lf 1543675923) (lf 1543675923)) (node (lf 169328347856916) (lf 1117002666804428872) (lf 169328347856916) (lf 169328347856916)) (node (lf 1099008066820260004) (lf 1130514568285077542) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3391859) (lf 7305658340891777351716) (lf 3391859) (lf 3391859))) (node (node (lf 1270031589404983306) (lf 1026915279751823404) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 139650796011678) (lf 1117018059967381604) (lf 139650796011678) (lf 139650796011678)) (node (lf 2007267) (lf 1130534361507938372) (lf 2007267) (lf 2007267)) (node (lf 15033491508) (lf 1071965575314260038) (lf 15033491508) (lf 15033491508))) (node (node (lf 1335331) (lf 16643981364) (lf 1335331) (lf 1335331)) (node (lf 48933166964805) (lf 1130534357749841932) (lf 48933166964805) (lf 48933166964805)) (node (lf 3227907) (lf 6493992579054663139336) (lf 3227907) (lf 3227907)) (lf 15436177510)))) (node (node (node (node (lf 1138821) (lf 1144040758250029158) (lf 1138821) (lf 1138821)) (node (lf 29140078338053) (lf 8486367065097252634678) (lf 29140078338053) (lf 29140078338053)) (node (lf 7181295691) (lf 134700107366420) (lf 7181295691) (lf 7181295691)) (node (lf 3162383) (lf 7010555456314998652936) (lf 3162383) (lf 3162383))) (node (node (lf 95118293082253) (lf 1278038) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915728511117) (lf 136347495776314) (lf 103915728511117) (lf 103915728511117)) (node (lf 14564368585) (lf 1130511269347491872) (lf 14564368585) (lf 14564368585)) (node (lf 3350935) (lf 6125057705276382412822) (lf 3350935) (lf 3350935))) (node (node (lf 117108525670547) (lf 125358553464872) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968320663) (lf 136353669906518) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108016365720617126) (lf 134701583761450) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 100066028216374) (lf 7969786164642314584102) (lf 100066028216374) (lf 100066028216374))) (node (node (lf 1302559) (lf 11543593004) (lf 1302559) (lf 1302559)) (node (lf 5570601027) (lf 134702523547656) (lf 5570601027) (lf 5570601027)) (node (lf 8121147479) (lf 1130534362850115672) (lf 8121147479) (lf 8121147479)) (node (lf 7114014727) (lf 1071975465952804952) (lf 7114014727) (lf 7114014727)))) (node (node (node (lf 1409359877) (lf 139648446742568) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 126456051843126) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449862223) (lf 1130507970141470742) (lf 7449862223) (lf 7449862223)) (node (lf 3162395) (lf 8191237149027105013768) (lf 3162395) (lf 3162395))) (node (node (lf 1187979) (lf 94563771711528) (lf 1187979) (lf 1187979)) (node (lf 7449468971) (lf 123158187917376) (lf 7449468971) (lf 7449468971)) (node (lf 139653010940062) (lf 134702523777060) (lf 139653010940062) (lf 139653010940062)) (node (lf 3293515) (lf 891795196571336726) (lf 3293515) (lf 3293515))) (node (node (lf 10805764245) (lf 136354475212840) (lf 10805764245) (lf 10805764245)) (node (lf 1414164371814629402) (lf 125359358771286) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1630363545428901930) (lf 138001998348358) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 109960223064104) (lf 8191327237512327004198) (lf 109960223064104) (lf 109960223064104))) (node (node (lf 12819095707) (lf 5771837492) (lf 12819095707) (lf 12819095707)) (node (lf 117111478853827) (lf 1130534357481406472) (lf 117111478853827) (lf 117111478853827)) (node (lf 206716307161176) (lf 5903624711100845686792) (lf 206716307161176) (lf 206716307161176)) (lf 116561655423048))) (node (node (node (lf 13221666949) (lf 125354795368500) (lf 13221666949) (lf 13221666949)) (node (lf 26940786647049) (lf 123158187737146) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646737) (lf 1130493676758532122) (lf 1646737) (lf 1646737)) (node (lf 3309863) (lf 7453223273088327909388) (lf 3309863) (lf 3309863))) (node (node (lf 3288604689) (lf 139646432870440) (lf 3288604689) (lf 3288604689)) (node (lf 11879686289) (lf 116561655021640) (lf 11879686289) (lf 11879686289)) (node (lf 15504007363) (lf 1130534359360454692) (lf 15504007363) (lf 15504007363)) (node (lf 3391851) (lf 7305658338692754096160) (lf 3391851) (lf 3391851))) (node (node (lf 12416458889) (lf 1026915279751774252) (lf 12416458889) (lf 12416458889)) (node (lf 69823216672799) (lf 136354877866086) (lf 69823216672799) (lf 69823216672799)) (node (lf 17114718415) (lf 1130525565012131902) (lf 17114718415) (lf 17114718415)) (node (lf 94567060389932) (lf 891809490222497840) (lf 94567060389932) (lf 94567060389932))) (node (node (lf 15100813471) (lf 14227783732) (lf 15100813471) (lf 15100813471)) (node (lf 98530627489893313900199942) (lf 1130507969470382092) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1720444884563640414) (lf 8781325793804024987656) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1138774))) (node (node (node (lf 79791760605864921497911300) (lf 1026926278626541632) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 94569476931722) (lf 1835066) (lf 94569476931722) (lf 94569476931722)) (node (lf 1098995421161226388) (lf 1130525562596212762) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3309873) (lf 7969669061156398088212) (lf 3309873) (lf 3309873))) (node (node (lf 5570224147) (lf 900825483422728232) (lf 5570224147) (lf 5570224147)) (node (lf 30239992635415) (lf 126457259802696) (lf 30239992635415) (lf 30239992635415)) (node (lf 1892455) (lf 134701315325990) (lf 1892455) (lf 1892455)) (node (lf 3424633) (lf 7453250307880231714852) (lf 3424633) (lf 3424633))) (node (node (lf 711654513434574986) (lf 105564659515436) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 175926223028256) (lf 1130480481410842632) (lf 175926223028256) (lf 175926223028256)) (node (lf 2023651) (lf 1103503967784779846) (lf 2023651) (lf 2023651)) (node (lf 100059450884107) (lf 8191246185913173721150) (lf 100059450884107) (lf 100059450884107))) (node (node (lf 11208532131) (lf 139653010145332) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964745) (lf 1103469879568367636) (lf 48933166964745) (lf 48933166964745)) (node (lf 3318163) (lf 7969732104954111623176) (lf 3318163) (lf 3318163)) (lf 16643981323))))) (node (node (node (node (node (lf 286725) (lf 125359358771211) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 12214288438) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745161) (lf 1130494775867523092) (lf 57730333745161) (lf 57730333745161)) (node (lf 3178761) (lf 7231871349203642138632) (lf 3178761) (lf 3178761))) (node (node (lf 1138699) (lf 123158725361736) (lf 1138699) (lf 1138699)) (node (lf 24741897609229) (lf 17046683706) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232641372183) (lf 1130493677161185312) (lf 52232641372183) (lf 52232641372183)) (node (lf 3522869) (lf 7969786154746709934100) (lf 3522869) (lf 3522869))) (node (node (lf 14161191059) (lf 105560230330408) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091763) (lf 123158724952136) (lf 105015777091763) (lf 105015777091763)) (node (lf 61029808136231) (lf 134702523826218) (lf 61029808136231) (lf 61029808136231)) (node (lf 3219847) (lf 792723701350400036) (lf 3219847) (lf 3219847))) (node (node (lf 88521223397517) (lf 109962706092076) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691323553) (lf 1103466580228128776) (lf 106115691323553) (lf 106115691323553)) (node (lf 2056371) (lf 1130534361642156102) (lf 2056371) (lf 2056371)) (node (lf 123157517230134) (lf 891820485338775620) (lf 123157517230134) (lf 123157517230134)))) (node (node (node (lf 1335431) (lf 10469408808) (lf 1335431) (lf 1335431)) (node (lf 125905692565637) (lf 8412616117599299239990) (lf 125905692565637) (lf 125905692565637)) (node (lf 13624688778) (lf 1130491477466808342) (lf 13624688778) (lf 13624688778)) (node (lf 3326223) (lf 792708308187611144) (lf 3326223) (lf 3326223))) (node (node (lf 774704907479523466) (lf 1278058) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8707709976289488486564) (lf 1008916280579260480) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16711885001) (lf 1130522264463933472) (lf 16711885001) (lf 16711885001)) (node (lf 3547567) (lf 7305703369191469744150) (lf 3547567) (lf 3547567))) (node (node (lf 954848892909928580) (lf 125351037157416) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 17047388286) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66527500755017) (lf 1130507971886301232) (lf 66527500755017) (lf 66527500755017)) (node (lf 10470088790) (lf 909828290939273254) (lf 10470088790) (lf 10470088790))) (node (node (lf 2080595991) (lf 1144037462198173740) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 1103490769484300296) (lf 13624713411) (lf 13624713411)) (node (lf 7986798647) (lf 5534653800828964536328) (lf 7986798647) (lf 7986798647)) (lf 139647305891898))) (node (node (node (lf 2483200005) (lf 123156846313516) (lf 2483200005) (lf 2483200005)) (node (lf 100066766635142) (lf 1035951071812173878) (lf 100066766635142) (lf 100066766635142)) (node (lf 13893198023) (lf 1130514567211335702) (lf 13893198023) (lf 13893198023)) (node (lf 3178785) (lf 891787499989942280) (lf 3178785) (lf 3178785))) (node (node (lf 1695883) (lf 94565113888808) (lf 1695883) (lf 1695883)) (node (lf 35737416622125) (lf 136352327729216) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101321377) (lf 1130511269615927332) (lf 15101321377) (lf 15101321377)) (node (lf 3318163) (lf 828753601236353050) (lf 3318163) (lf 3318163))) (node (node (lf 12416458903) (lf 1144039658134208552) (lf 12416458903) (lf 12416458903)) (node (lf 12684992669) (lf 1117019159478976598) (lf 12684992669) (lf 12684992669)) (node (lf 1957999) (lf 138003608961118) (lf 1957999) (lf 1957999)) (node (lf 15032713227) (lf 999900283755282474) (lf 15032713227) (lf 15032713227))) (node (node (lf 8191210140627843104918) (lf 116561117970484) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907571875973) (lf 1130491476795719692) (lf 125907571875973) (lf 125907571875973)) (node (lf 1121531563521802424) (lf 8191020976244990836744) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1026930672914726923))) (node (node (node (lf 188423) (lf 12215091254) (lf 188423) (lf 188423)) (node (lf 10920940888539839889416) (lf 13422362682) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 5839151123) (lf 1130500273828397082) (lf 5839151123) (lf 5839151123)) (node (lf 3195179) (lf 747674510937079820) (lf 3195179) (lf 3195179))) (node (node (lf 10805715081) (lf 12214255656) (lf 10805715081) (lf 10805715081)) (node (lf 3959857203) (lf 116561655185480) (lf 3959857203) (lf 3959857203)) (node (lf 57731139018789) (lf 138001058676774) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244399) (lf 7453340377673756033056) (lf 3244399) (lf 3244399))) (node (node (lf 972865490509791368) (lf 819749695953223724) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 140200686117047) (lf 1035953273654001764) (lf 140200686117047) (lf 140200686117047)) (node (lf 974947) (lf 1103492972534120516) (lf 974947) (lf 974947)) (node (lf 94567328989228) (lf 104465953521726) (lf 94567328989228) (lf 94567328989228))) (node (node (lf 106113677893777) (lf 704564) (lf 106113677893777) (lf 106113677893777)) (node (lf 127007083520195) (lf 1130514566540247052) (lf 127007083520195) (lf 127007083520195)) (node (lf 1148555360443678910) (lf 7231844327605877866504) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 7114244107)))) (node (node (node (node (lf 286731) (lf 136354475335800) (lf 286731) (lf 286731)) (node (lf 8338730055520019054755) (lf 100062672142390) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490512009) (lf 134702523645972) (lf 13490512009) (lf 13490512009)) (node (lf 3293449) (lf 747672311913824264) (lf 3293449) (lf 3293449))) (node (node (lf 614411) (lf 1736860) (lf 614411) (lf 614411)) (node (lf 1351106279510409228) (lf 136354475212858) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 189121973370952) (lf 1130496975696117792) (lf 189121973370952) (lf 189121973370952)) (node (lf 3359035) (lf 7969885233938512265236) (lf 3359035) (lf 3359035))) (node (node (lf 14161240211) (lf 123158724673576) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 9371972920119112007752) (lf 101717107859607) (lf 101717107859607)) (node (lf 131407143526567) (lf 1130511270018580522) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408255) (lf 7969885242734605287460) (lf 3408255) (lf 3408255))) (node (node (lf 88521223348365) (lf 123159530799148) (lf 88521223348365) (lf 88521223348365)) (node (lf 869299194305118368) (lf 1103472077786349576) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 9224480056518695862450) (lf 134703731245130) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 105557411708939) (lf 909835983359918150) (lf 105557411708939) (lf 105557411708939)))) (node (node (node (lf 1597579) (lf 10469687336) (lf 1597579) (lf 1597579)) (node (lf 125355869642884) (lf 116560447225910) (lf 125355869642884) (lf 125355869642884)) (node (lf 614413) (lf 1130494776001740822) (lf 614413) (lf 614413)) (node (lf 3277077) (lf 999900281473581064) (lf 3277077) (lf 3277077))) (node (node (lf 253969) (lf 139648446742634) (lf 253969) (lf 253969)) (node (lf 8707709976289488437388) (lf 116561118150720) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1576329145188204574) (lf 137999447556128) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3211591) (lf 972878684648833046) (lf 3211591) (lf 3211591))) (node (node (lf 10256777031044682629126) (lf 15435874344) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16711622839) (lf 139653010849918) (lf 16711622839) (lf 16711622839)) (node (lf 66527500738601) (lf 1130525564072607792) (lf 66527500738601) (lf 66527500738601)) (node (lf 126454307283046) (lf 1071957877524906022) (lf 126454307283046) (lf 126454307283046))) (node (node (lf 6375596055) (lf 1144008871808679980) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 1103500665089097736) (lf 14161600707) (lf 14161600707)) (node (lf 16712130743) (lf 6493884492663606050824) (lf 16712130743) (lf 16712130743)) (lf 105562176667712))) (node (node (node (lf 10000343173) (lf 10469457972) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981061849222) (lf 1026920777712959542) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714439) (lf 134700241584150) (lf 16040714439) (lf 16040714439)) (node (lf 3293473) (lf 972852293282758664) (lf 3293473) (lf 3293473))) (node (node (lf 927828394321723526) (lf 109955995041832) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 35737416572945) (lf 1117015865776078912) (lf 35737416572945) (lf 35737416572945)) (node (lf 6913040483) (lf 1130514568150859812) (lf 6913040483) (lf 6913040483)) (node (lf 3457381) (lf 792718203792261146) (lf 3457381) (lf 3457381))) (node (node (lf 14564139159) (lf 1144050653250650152) (lf 14564139159) (lf 14564139159)) (node (lf 35738356244527) (lf 1835114) (lf 35738356244527) (lf 35738356244527)) (node (lf 69826438324271) (lf 138004682702958) (lf 69826438324271) (lf 69826438324271)) (node (lf 136348502523944) (lf 855777394668585002) (lf 136348502523944) (lf 136348502523944))) (node (node (lf 1297071879269629968) (lf 116561654906932) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 1026930679425286276) (lf 1130494775330652172) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2056381) (lf 6124994647185017716744) (lf 2056381) (lf 2056381)) (lf 1144024265575612488))) (node (node (node (lf 1237127) (lf 10469851194) (lf 1237127) (lf 1237127)) (node (lf 58827831877675) (lf 15034122298) (lf 58827831877675) (lf 58827831877675)) (node (lf 116562394103954) (lf 1130507970409906202) (lf 116562394103954) (lf 116562394103954)) (node (lf 3326251) (lf 8191120057635816423436) (lf 3326251) (lf 3326251))) (node (node (lf 1319057) (lf 105557411708968) (lf 1319057) (lf 1319057)) (node (lf 12282388627) (lf 1026930672914841672) (lf 12282388627) (lf 12282388627)) (node (lf 1603338648727093284) (lf 1103490771497566246) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3342703) (lf 972865487422292000) (lf 3342703) (lf 3342703))) (node (node (lf 972878685320413320) (lf 116559775744044) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 139650863194294) (lf 136354475212906) (lf 139650863194294) (lf 139650863194294)) (node (lf 1666396739890462770) (lf 1130525565414785092) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 109955995041803) (lf 972886383511928902) (lf 109955995041803) (lf 109955995041803))) (node (node (lf 15101075617) (lf 15301640244) (lf 15101075617) (lf 15101075617)) (node (lf 1035941177416278150) (lf 134699570495500) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 3187075) (lf 8191075019440519381000) (lf 3187075) (lf 3187075)) (lf 15301640203)))) (node (node (node (node (lf 548899) (lf 1117018059967332363) (lf 548899) (lf 548899)) (node (lf 29140078370853) (lf 105565330604086) (lf 29140078370853) (lf 29140078370853)) (node (lf 14564270217) (lf 1103500665894404116) (lf 14564270217) (lf 14564270217)) (node (lf 3244301) (lf 7969759126551875895304) (lf 3244301) (lf 3244301))) (node (node (lf 1663115) (lf 14228357226) (lf 1663115) (lf 1663115)) (node (lf 95119232770189) (lf 1144039658134208570) (lf 95119232770189) (lf 95119232770189)) (node (lf 136904298930389) (lf 1103486373048336416) (lf 136904298930389) (lf 136904298930389)) (node (lf 3522875) (lf 999880488116797460) (lf 3522875) (lf 3522875))) (node (node (lf 151734014066692) (lf 1144024264971190312) (lf 151734014066692) (lf 151734014066692)) (node (lf 100617327796375) (lf 15034122326) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108016365720846502) (lf 1103500667370799146) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 14228185099) (lf 765703203097755686) (lf 14228185099) (lf 14228185099))) (node (node (lf 846764701413228684) (lf 15033794604) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1597507) (lf 1103475376321282056) (lf 1597507) (lf 1597507)) (node (lf 2023543) (lf 1130525566756962392) (lf 2023543) (lf 2023543)) (node (lf 1138746) (lf 999907975907491910) (lf 1138746) (lf 1138746)))) (node (node (node (lf 7158066364012550996100) (lf 126454307012648) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628003282983) (lf 1035927976699150390) (lf 56628003282983) (lf 56628003282983)) (node (lf 7449731147) (lf 134702523662358) (lf 7449731147) (lf 7449731147)) (node (lf 3277079) (lf 7305793433487435923464) (lf 3277079) (lf 3277079))) (node (node (lf 385055) (lf 864785690750451752) (lf 385055) (lf 385055)) (node (lf 7449485359) (lf 116561118314560) (lf 7449485359) (lf 7449485359)) (node (lf 140202833862815) (lf 1103475378200330276) (lf 140202833862815) (lf 140202833862815)) (node (lf 3342663) (lf 882787997316579350) (lf 3342663) (lf 3342663))) (node (node (lf 12282159251) (lf 125359358771240) (lf 12282159251) (lf 12282159251)) (node (lf 34638576050203) (lf 15435874390) (lf 34638576050203) (lf 34638576050203)) (node (lf 61030076604459) (lf 138001461477438) (lf 61030076604459) (lf 61030076604459)) (node (lf 100064618266664) (lf 7969885243834116915238) (lf 100064618266664) (lf 100064618266664))) (node (node (lf 12819112095) (lf 1144014369366392884) (lf 12819112095) (lf 12819112095)) (node (lf 1613893) (lf 134699302060040) (lf 1613893) (lf 1613893)) (node (lf 2039929) (lf 7969624018563054534664) (lf 2039929) (lf 2039929)) (lf 105560230330375))) (node (node (node (lf 11074117765) (lf 10469687348) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663433) (lf 9372062982216054931510) (lf 26940786663433) (lf 26940786663433)) (node (lf 1843407) (lf 1103469879971020826) (lf 1843407) (lf 1843407)) (node (lf 3211559) (lf 7231799293808627335180) (lf 3211559) (lf 3211559))) (node (node (lf 3288473613) (lf 125351036878888) (lf 3288473613) (lf 3288473613)) (node (lf 11215908654132681310224) (lf 1116998268758081600) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 15504023779) (lf 134701181108260) (lf 15504023779) (lf 15504023779)) (node (lf 3457383) (lf 7305649331493499338784) (lf 3457383) (lf 3457383))) (node (node (lf 12416360585) (lf 116559775694892) (lf 12416360585) (lf 12416360585)) (node (lf 69823350956063) (lf 15301689444) (lf 69823350956063) (lf 69823350956063)) (node (lf 13503584176538181550126) (lf 1130514569895690302) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 94567328596012) (lf 101166881767472) (lf 94567328596012) (lf 94567328596012))) (node (node (lf 106113677910173) (lf 1026930672914726964) (lf 106113677910173) (lf 106113677910173)) (node (lf 1630279) (lf 134702523580428) (lf 1630279) (lf 1630279)) (node (lf 137455329968316) (lf 7969669054559328321544) (lf 137455329968316) (lf 137455329968316)) (lf 125358553751652))) (node (node (node (lf 40134926016521) (lf 105563585953856) (lf 40134926016521) (lf 40134926016521)) (node (lf 90068884532267569981440010) (lf 704570) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1098997070630109380) (lf 1130514567479771162) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3178801) (lf 7453340366678639755276) (lf 3178801) (lf 3178801))) (node (node (lf 1812111379) (lf 125351036928040) (lf 1812111379) (lf 1812111379)) (node (lf 1387137825643986964) (lf 1144024264971305032) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1099004218327990436) (lf 1103500667102363686) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3252619) (lf 7969741127546529169444) (lf 3252619) (lf 3252619))) (node (node (lf 1270046982769172490) (lf 94565114003500) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 1581121) (lf 1144039658134257764) (lf 1581121) (lf 1581121)) (node (lf 2007251) (lf 1130514570432561222) (lf 2007251) (lf 2007251)) (node (lf 125351036878859) (lf 999917876880851032) (lf 125351036878859) (lf 125351036878859))) (node (node (lf 2617548835) (lf 17046683700) (lf 2617548835) (lf 2617548835)) (node (lf 57729259987013) (lf 1130485979774369812) (lf 57729259987013) (lf 57729259987013)) (node (lf 3252619) (lf 828752500516749320) (lf 3252619) (lf 3252619)) (lf 868359)))) (node (node (node (node (lf 1204357) (lf 1144040757645852683) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 864791191127326774) (lf 55528894341157) (lf 55528894341157)) (node (lf 7181262915) (lf 1130534358286712852) (lf 7181262915) (lf 7181262915)) (node (lf 3211535) (lf 7231916385199915925512) (lf 3211535) (lf 3211535))) (node (node (lf 95118293049477) (lf 15033663574) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577741) (lf 139646433312826) (lf 130304007577741) (lf 130304007577741)) (node (lf 16711885013) (lf 1103490771094913056) (lf 16711885013) (lf 16711885013)) (node (lf 3375425) (lf 828753600967917590) (lf 3375425) (lf 3375425))) (node (node (lf 10537312389) (lf 126458065109032) (lf 10537312389) (lf 10537312389)) (node (lf 7010591510958326464662) (lf 1835220) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076870067985174806694) (lf 138000118644778) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 109961632866376) (lf 792724800862027814) (lf 109961632866376) (lf 109961632866376))) (node (node (lf 2214846491) (lf 136350985551916) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 138001058430984) (lf 5033746499) (lf 5033746499)) (node (lf 8121147447) (lf 138003608305758) (lf 8121147447) (lf 8121147447)) (lf 7114014731))) (node (node (node (lf 2483101701) (lf 94568469397548) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 12214681654) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1695947) (lf 1103489670912180246) (lf 1695947) (lf 1695947)) (node (lf 3195163) (lf 882780300735184904) (lf 3195163) (lf 3195163))) (node (node (lf 1187975) (lf 11543085096) (lf 1187975) (lf 1187975)) (node (lf 4228243495) (lf 15033958464) (lf 4228243495) (lf 4228243495)) (node (lf 1144037465621381278) (lf 138001058660388) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3277139) (lf 8191327228716233981974) (lf 3277139) (lf 3277139))) (node (node (lf 10134659209) (lf 139653010145320) (lf 10134659209) (lf 10134659209)) (node (lf 1414164371814563866) (lf 126458870415446) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1630361895557480490) (lf 134703731900490) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 14228185128) (lf 972868785957175334) (lf 14228185128) (lf 14228185128))) (node (node (lf 14966579355) (lf 475188) (lf 14966579355) (lf 14966579355)) (node (lf 125907571876035) (lf 1103463281961631756) (lf 125907571876035) (lf 125907571876035)) (node (lf 206716307046488) (lf 828743704423596040) (lf 206716307046488) (lf 206716307046488)) (lf 109960223178824))) (node (node (node (lf 13221798021) (lf 10469851188) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128485) (lf 1026926274868150330) (lf 57727649128485) (lf 57727649128485)) (node (lf 1843345) (lf 1103473178505953306) (lf 1843345) (lf 1843345)) (node (lf 3326247) (lf 7969732107153134878732) (lf 3326247) (lf 3326247))) (node (node (lf 9731940489) (lf 100059450884136) (lf 9731940489) (lf 9731940489)) (node (lf 12953460881) (lf 14228717640) (lf 12953460881) (lf 12953460881)) (node (lf 15504007331) (lf 1103475378334548006) (lf 15504007331) (lf 15504007331)) (node (lf 3441003) (lf 747685506053357600) (lf 3441003) (lf 3441003))) (node (node (lf 14563942537) (lf 1035922479140732972) (lf 14563942537) (lf 14563942537)) (node (lf 96111964126363120197550110) (lf 139653412798566) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 139654017630414) (lf 134702925938750) (lf 139654017630414) (lf 139654017630414)) (node (lf 94563771711499) (lf 972874283515314224) (lf 94563771711499) (lf 94563771711499))) (node (node (lf 123708011454623) (lf 1736756) (lf 123708011454623) (lf 123708011454623)) (node (lf 98531217785703672605851654) (lf 1103489670241091596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1720444884563640382) (lf 6493947543058389352456) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 15033491542))) (node (node (node (lf 9740205152082650513412) (lf 105563586117696) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11476942986) (lf 15301640250) (lf 11476942986) (lf 11476942986)) (node (lf 1098997070629994644) (lf 134700510019610) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3375413) (lf 828753600833699860) (lf 3375413) (lf 3375413))) (node (node (lf 3422773267) (lf 116561117970472) (lf 3422773267) (lf 3422773267)) (node (lf 34638307581975) (lf 136352864600136) (lf 34638307581975) (lf 34638307581975)) (node (lf 61029942616135) (lf 137999850209318) (lf 61029942616135) (lf 61029942616135)) (node (lf 3449251) (lf 7969759141945038684196) (lf 3449251) (lf 3449251))) (node (node (lf 86871888846986) (lf 8412580083304722071596) (lf 86871888846986) (lf 86871888846986)) (node (lf 175926222913568) (lf 1103463281693196296) (lf 175926222913568) (lf 175926222913568)) (node (lf 2023635) (lf 1130525565549002822) (lf 2023635) (lf 2023635)) (node (lf 864791188308672523) (lf 891817186803892286) (lf 864791188308672523) (lf 864791188308672523))) (node (node (lf 11476967587) (lf 1144039658134208564) (lf 11476967587) (lf 11476967587)) (node (lf 57729259986953) (lf 1130491477332590612) (lf 57729259986953) (lf 57729259986953)) (node (lf 3350935) (lf 738665112659066888) (lf 3350935) (lf 3350935)) (lf 16644137080))))) (node (node (node (node (node (lf 548869) (lf 126458870685798) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 123157516599350) (lf 15235080355) (lf 15235080355)) (node (lf 13490512069) (lf 1103475377126588436) (lf 13490512069) (lf 13490512069)) (node (lf 3211529) (lf 7305658325498614562824) (lf 3211529) (lf 3211529))) (node (node (lf 106507) (lf 1026930676673052744) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 125359358771258) (lf 26941055082509) (lf 26941055082509)) (node (lf 65427317907479) (lf 1103473178908606496) (lf 65427317907479) (lf 65427317907479)) (node (lf 3359031) (lf 7453340371076686266388) (lf 3359031) (lf 3359031))) (node (node (lf 10403111059) (lf 1144019866924613672) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957927) (lf 1144037464077221960) (lf 101717107957927) (lf 101717107957927)) (node (lf 108203214782563847118798918) (lf 138001058709546) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3416479) (lf 855785095276511268) (lf 3416479) (lf 3416479))) (node (node (lf 86322065875085) (lf 8486403088396713525292) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557171377) (lf 1130488177992351752) (lf 106115557171377) (lf 106115557171377)) (node (lf 1859795) (lf 1103500669518282826) (lf 1859795) (lf 1859795)) (node (lf 123157516566539) (lf 972885278631592004) (lf 123157516566539) (lf 123157516566539)))) (node (node (node (lf 1597575) (lf 100066027552808) (lf 1597575) (lf 1597575)) (node (lf 94569074278532) (lf 14228570166) (lf 94569074278532) (lf 94569074278532)) (node (lf 113263322349706) (lf 1103472078725873686) (lf 113263322349706) (lf 113263322349706)) (node (lf 3178773) (lf 882806691161735176) (lf 3178773) (lf 3178773))) (node (node (lf 774704907278172292) (lf 16644276344) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8707655931444491223180) (lf 8412616123096857378880) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1117015867454554312) (lf 1103503965234642976) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3178821) (lf 7969786155846221561878) (lf 3178821) (lf 3178821))) (node (node (lf 1237015) (lf 126450683002920) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 125359359688804) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66527500754985) (lf 1130512369932877872) (lf 66527500754985) (lf 66527500754985)) (node (lf 1277963) (lf 972878685722574886) (lf 1277963) (lf 1277963))) (node (node (lf 4228112411) (lf 9371972904725949218860) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 1130512367248523272) (lf 14161584323) (lf 14161584323)) (node (lf 7986667575) (lf 5682227753418909384712) (lf 7986667575) (lf 7986667575)) (lf 900825487650652224))) (node (node (node (lf 4630683653) (lf 1026915283510263852) (lf 4630683653) (lf 4630683653)) (node (lf 126455045701766) (lf 123157516992566) (lf 126455045701766) (lf 126455045701766)) (node (lf 14966972619) (lf 1103500666028621846) (lf 14966972619) (lf 14966972619)) (node (lf 3211553) (lf 8781541966586139164680) (lf 3211553) (lf 3211553))) (node (node (lf 1302663) (lf 1116987273641295912) (lf 1302663) (lf 1302663)) (node (lf 35737416622121) (lf 139650862661696) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101272225) (lf 1103490771363348516) (lf 15101272225) (lf 15101272225)) (node (lf 3342687) (lf 828755800259641370) (lf 3342687) (lf 3342687))) (node (node (lf 14563942551) (lf 1117019159478976552) (lf 14563942551) (lf 14563942551)) (node (lf 105565801250972) (lf 139646433312854) (lf 105565801250972) (lf 105565801250972)) (node (lf 69826438324327) (lf 16443179112) (lf 69826438324327) (lf 69826438324327)) (node (lf 125351036780555) (lf 101166479114282) (lf 125351036780555) (lf 125351036780555))) (node (node (lf 1318945) (lf 12885426228) (lf 1318945) (lf 1318945)) (node (lf 125908377182341) (lf 1103472078054785036) (lf 125908377182341) (lf 125908377182341)) (node (lf 136905573990584) (lf 666607518621007880) (lf 136905573990584) (lf 136905573990584)) (lf 1035937874518523976))) (node (node (node (lf 319495) (lf 10469687354) (lf 319495) (lf 319495)) (node (lf 10920940892388331913224) (lf 1035937872303685690) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1522263958621798418) (lf 134702523695130) (lf 1522263958621798418) (lf 1522263958621798418)) (node (lf 3244331) (lf 828755799320117260) (lf 3244331) (lf 3244331))) (node (node (lf 11879456905) (lf 123157516566568) (lf 11879456905) (lf 11879456905)) (node (lf 3557187603) (lf 1117009269243183176) (lf 3557187603) (lf 3557187603)) (node (lf 1603338648727339076) (lf 1130507971215212582) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3260783) (lf 882793494874718240) (lf 3260783) (lf 3260783))) (node (node (lf 972878685320429716) (lf 8412535047308448284716) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 140200686117023) (lf 1144039664711090276) (lf 140200686117023) (lf 140200686117023)) (node (lf 974899) (lf 1130514570298343492) (lf 974899) (lf 974899)) (node (lf 1144008871808172043) (lf 891820490707484740) (lf 1144008871808172043) (lf 1144008871808172043))) (node (node (lf 123705863938193) (lf 15033090100) (lf 123705863938193) (lf 123705863938193)) (node (lf 927851487757353094) (lf 1103500665357533196) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1148555360443547838) (lf 7305631303900850290696) (lf 1148555360443547838) (lf 1148555360443547838)) (lf 139647037456470)))) (node (node (node (node (lf 548875) (lf 139653010219134) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 1116992771199549494) (lf 1351717) (lf 1351717)) (node (lf 119310502125705) (lf 1103486372243030036) (lf 119310502125705) (lf 119310502125705)) (node (lf 3326217) (lf 6494019600652427411464) (lf 3326217) (lf 3326217))) (node (node (lf 1155211) (lf 15034122396) (lf 1155211) (lf 1155211)) (node (lf 97318390292645) (lf 139653010145338) (lf 97318390292645) (lf 97318390292645)) (node (lf 1549304248486510664) (lf 1130500274231050272) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3391803) (lf 8191246162823429537812) (lf 3391803) (lf 3391803))) (node (node (lf 7748434236364146507923) (lf 1026930672914726952) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 1035937872572366920) (lf 135802102669479) (lf 135802102669479)) (node (lf 135805726941351) (lf 1103490771766001706) (lf 135805726941351) (lf 135805726941351)) (node (lf 3441023) (lf 891802893152731172) (lf 3441023) (lf 3441023))) (node (node (lf 103914654638221) (lf 1026937274816561196) (lf 103914654638221) (lf 103914654638221)) (node (lf 869299194305052832) (lf 1130493675550572552) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 2040053) (lf 138002266128458) (lf 2040053) (lf 2040053)) (node (lf 109960223064122) (lf 8191327255104513048646) (lf 109960223064122) (lf 109960223064122)))) (node (node (node (lf 1335443) (lf 1277992) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 1144030865799495734) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 1103475377260806166) (lf 1695823) (lf 1695823)) (node (lf 3162391) (lf 101164197412872) (lf 3162391) (lf 3162391))) (node (node (lf 385041) (lf 94561490010152) (lf 385041) (lf 385041)) (node (lf 3288719403) (lf 14228652096) (lf 3288719403) (lf 3288719403)) (node (lf 12913288357382309134366) (lf 1130534359092019232) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3227975) (lf 999900282413105174) (lf 3227975) (lf 3227975))) (node (node (lf 10256777044239291965446) (lf 868392) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16711688377) (lf 1144039663905783908) (lf 16711688377) (lf 16711688377)) (node (lf 57731139051561) (lf 138000521297968) (lf 57731139051561) (lf 57731139051561)) (node (lf 136349911933048) (lf 7305766428382346068006) (lf 136349911933048) (lf 136349911933048))) (node (node (lf 6375858207) (lf 9372062976718496792620) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 1130522262853320712) (lf 15235342531) (lf 15235342531)) (node (lf 17114783975) (lf 7231754255613330292744) (lf 17114783975) (lf 17114783975)) (lf 105558888153099))) (node (node (node (lf 11074084997) (lf 105563585773620) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663461) (lf 9371972910223507357750) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040845519) (lf 137998776467478) (lf 16040845519) (lf 16040845519)) (node (lf 3195173) (lf 8781623031379431981064) (lf 3195173) (lf 3195173))) (node (node (lf 1187857) (lf 14227505192) (lf 1187857) (lf 1187857)) (node (lf 91880723694654925561987088) (lf 1144037463540351040) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 7181475939) (lf 1103500666968145956) (lf 7181475939) (lf 7181475939)) (node (lf 3539301) (lf 909828290133966874) (lf 3539301) (lf 3539301))) (node (node (lf 10805747849) (lf 94561892728876) (lf 10805747849) (lf 10805747849)) (node (lf 69823350956091) (lf 16644833400) (lf 69823350956091) (lf 69823350956091)) (node (lf 69826438291535) (lf 1103489673596534846) (lf 69826438291535) (lf 69826438291535)) (node (lf 139646432772107) (lf 909820590197129258) (lf 139646432772107) (lf 139646432772107))) (node (node (lf 1297071879269629968) (lf 109956934729780) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 8412670170696942895236) (lf 1103475376589717516) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2007277) (lf 6493929528659879837704) (lf 2007277) (lf 2007277)) (lf 14227783691))) (node (node (node (lf 1368199) (lf 139648446742586) (lf 1368199) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 125358553464890) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119311307530437) (lf 1103489671180615706) (lf 119311307530437) (lf 119311307530437)) (node (lf 3391789) (lf 7969786150348663422988) (lf 3391789) (lf 3391789))) (node (node (lf 1450129) (lf 109955995090984) (lf 1450129) (lf 1450129)) (node (lf 100067571941522) (lf 1035937872303800392) (lf 100067571941522) (lf 100067571941522)) (node (lf 125909316706469) (lf 1130512369261789222) (lf 125909316706469) (lf 125909316706469)) (node (lf 3482023) (lf 6494001601647080685604) (lf 3482023) (lf 3482023))) (node (node (lf 1269787) (lf 11543199788) (lf 1269787) (lf 1269787)) (node (lf 139650863194270) (lf 1035953265735155812) (lf 139650863194270) (lf 139650863194270)) (node (lf 2023669) (lf 134703328591940) (lf 2023669) (lf 2023669)) (node (lf 9060401204) (lf 999907981276201030) (lf 9060401204) (lf 9060401204))) (node (node (lf 123708011454609) (lf 15435874356) (lf 123708011454609) (lf 123708011454609)) (node (lf 1035941177349128326) (lf 137998105378828) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 3195139) (lf 720650714149552136) (lf 3195139) (lf 3195139)) (lf 15436144742)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144039658134208523) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 1008911881861595190) (lf 55528357437477) (lf 55528357437477)) (node (lf 972888033719779464) (lf 1103503964429336596) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 3260685) (lf 765686710423339016) (lf 3260685) (lf 3260685))) (node (node (lf 1155085) (lf 136353670201464) (lf 1155085) (lf 1155085)) (node (lf 103915728511141) (lf 126450951569466) (lf 103915728511141) (lf 103915728511141)) (node (lf 15101272277) (lf 1130507970812559392) (lf 15101272277) (lf 15101272277)) (node (lf 3244351) (lf 7305631311597431685142) (lf 3244351) (lf 3244351))) (node (node (lf 10537312403) (lf 14227783720) (lf 10537312403) (lf 10537312403)) (node (lf 105015642742935) (lf 125358553464918) (lf 105015642742935) (lf 105015642742935)) (node (lf 1071983720075411622) (lf 1130522265135022122) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 15033491467) (lf 828759099599880230) (lf 15033491467) (lf 15033491467))) (node (node (lf 846763051944411276) (lf 125355869110316) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4765294659) (lf 1130496974085505032) (lf 4765294659) (lf 4765294659)) (node (lf 8523817079) (lf 134704670769240) (lf 8523817079) (lf 8523817079)) (node (lf 15033491514) (lf 1071965570348154950) (lf 15033491514) (lf 15033491514)))) (node (node (node (lf 1089541) (lf 10469851176) (lf 1089541) (lf 1089541)) (node (lf 56628540153895) (lf 15033876534) (lf 56628540153895) (lf 56628540153895)) (node (lf 6375989319) (lf 138001058545686) (lf 6375989319) (lf 6375989319)) (node (lf 3293463) (lf 7453367386077380771848) (lf 3293463) (lf 3293463))) (node (node (lf 647215) (lf 900814488306286632) (lf 647215) (lf 647215)) (node (lf 3154468903) (lf 1117009268706312256) (lf 3154468903) (lf 3154468903)) (node (lf 139653010940110) (lf 1130496975964553252) (lf 139653010940110) (lf 139653010940110)) (node (lf 3195211) (lf 7969885235038023893014) (lf 3195211) (lf 3195211))) (node (node (lf 12282224791) (lf 126458870415400) (lf 12282224791) (lf 12282224791)) (node (lf 32439015923739) (lf 868438) (lf 32439015923739) (lf 32439015923739)) (node (lf 1630363545429098570) (lf 134703329247300) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 9060171816) (lf 8191246172719034187814) (lf 9060171816) (lf 9060171816))) (node (node (lf 14966595743) (lf 109955995090996) (lf 14966595743) (lf 14966595743)) (node (lf 6778593349) (lf 137997836943368) (lf 6778593349) (lf 6778593349)) (node (lf 1693419988264484952) (lf 630578721601978376) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 1144019866924613643))) (node (node (node (lf 13221601413) (lf 1278004) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128487) (lf 116561117970490) (lf 57727649128487) (lf 57727649128487)) (node (lf 1843401) (lf 1130491477735243802) (lf 1843401) (lf 1843401)) (node (lf 3227943) (lf 6272586616372495335436) (lf 3227943) (lf 3227943))) (node (node (lf 2214731785) (lf 126450682724392) (lf 2214731785) (lf 2214731785)) (node (lf 106114751766673) (lf 1144019866924957760) (lf 106114751766673) (lf 106114751766673)) (node (lf 15369789635) (lf 137999715991588) (lf 15369789635) (lf 15369789635)) (node (lf 3342697) (lf 6494001599448057430048) (lf 3342697) (lf 3342697))) (node (node (lf 14563844233) (lf 11543150636) (lf 14563844233) (lf 14563844233)) (node (lf 34638576148527) (lf 139653278580836) (lf 34638576148527) (lf 34638576148527)) (node (lf 17114718439) (lf 1103500668712976446) (lf 17114718439) (lf 17114718439)) (node (lf 864785690750451723) (lf 855780693203468336) (lf 864785690750451723) (lf 864785690750451723))) (node (node (lf 123705863954589) (lf 1035937872303685684) (lf 123705863954589) (lf 123705863954589)) (node (lf 47834058006599) (lf 138001058463756) (lf 47834058006599) (lf 47834058006599)) (node (lf 2089087) (lf 8191029983444245594120) (lf 2089087) (lf 2089087)) (lf 14227947531))) (node (node (node (lf 9740061023700435124228) (lf 12886179904) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 94569476931722) (lf 15033090106) (lf 94569476931722) (lf 94569476931722)) (node (lf 1098997070630109332) (lf 1103500666297057306) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3244337) (lf 891789699013197836) (lf 3244337) (lf 3244337))) (node (node (lf 5570207763) (lf 7114014760) (lf 5570207763) (lf 5570207763)) (node (lf 169328347742228) (lf 15034024008) (lf 169328347742228) (lf 169328347742228)) (node (lf 9003074083391570215076) (lf 1130522264866586662) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375481) (lf 747687705076613156) (lf 3375481) (lf 3375481))) (node (node (lf 10404224882845061103626) (lf 1116987273641410604) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 35738356162593) (lf 1144050653250650218) (lf 35738356162593) (lf 35738356162593)) (node (lf 2007219) (lf 1103500669249847366) (lf 2007219) (lf 2007219)) (node (lf 136347495333899) (lf 118759604682840) (lf 136347495333899) (lf 136347495333899))) (node (node (lf 2885984291) (lf 125359358771252) (lf 2885984291) (lf 2885984291)) (node (lf 40136939708425) (lf 1103466581033435156) (lf 40136939708425) (lf 40136939708425)) (node (lf 3260675) (lf 7305649318299359805448) (lf 3260675) (lf 3260675)) (lf 868363)))) (node (node (node (node (lf 1335429) (lf 136347495776267) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 9150449851752004452406) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12175328513094792527882) (lf 1103466581167652886) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 3244303) (lf 7305703361494888349704) (lf 3244303) (lf 3244303))) (node (node (lf 6346382602072256233604) (lf 1835164) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915460010125) (lf 1144050653250650170) (lf 103915460010125) (lf 103915460010125)) (node (lf 136904298930377) (lf 1130512368859136032) (lf 136904298930377) (lf 136904298930377)) (node (lf 3408193) (lf 7010510428015306260502) (lf 3408193) (lf 3408193))) (node (node (lf 14295474325) (lf 139652204838952) (lf 14295474325) (lf 14295474325)) (node (lf 9076653869361651925158) (lf 15302557796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66527500755045) (lf 1103512761998884906) (lf 66527500755045) (lf 66527500755045)) (node (lf 109961632899144) (lf 855785095410728998) (lf 109961632899144) (lf 109961632899144))) (node (node (lf 2214846487) (lf 139649520484396) (lf 2214846487) (lf 2214846487)) (node (lf 5570650179) (lf 1103486371437723656) (lf 5570650179) (lf 5570650179)) (node (lf 8523800679) (lf 1130534363252768862) (lf 8523800679) (lf 8523800679)) (lf 136347495383051))) (node (node (node (lf 4630585349) (lf 94568469446700) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952419553286) (lf 136351656640566) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1695943) (lf 1103490770423824406) (lf 1695943) (lf 1695943)) (node (lf 3244315) (lf 7453376393276635529224) (lf 3244315) (lf 3244315))) (node (node (lf 1302673) (lf 123156845396008) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 125357211287616) (lf 7449468967) (lf 7449468967)) (node (lf 1144037465621381278) (lf 1103486373316771876) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3178841) (lf 972859989864153110) (lf 3178841) (lf 3178841))) (node (node (lf 12416376981) (lf 1035953265466703912) (lf 12416376981) (lf 12416376981)) (node (lf 1414162721943142426) (lf 15033253974) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1941733) (lf 138002266783818) (lf 1941733) (lf 1941733)) (node (lf 9060401192) (lf 7305703380186586021930) (lf 9060401192) (lf 9060401192))) (node (node (lf 12819095703) (lf 15032860724) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182403) (lf 1130485979237498892) (lf 125908377182403) (lf 125908377182403)) (node (lf 136905708437720) (lf 7231790284410349322248) (lf 136905708437720) (lf 136905708437720)) (lf 109960491614280))) (node (node (node (lf 7231862348606289805445) (lf 139648446742580) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112224777) (lf 105560230330426) (lf 57727112224777) (lf 57727112224777)) (node (lf 123159128375440) (lf 1130494776270176282) (lf 123159128375440) (lf 123159128375440)) (node (lf 3408169) (lf 6494001588452941152268) (lf 3408169) (lf 3408169))) (node (node (lf 10805715085) (lf 864791188308672552) (lf 10805715085) (lf 10805715085)) (node (lf 105564995944592) (lf 123159531028552) (lf 105564995944592) (lf 105564995944592)) (node (lf 1876069) (lf 1130496976098770982) (lf 1876069) (lf 1876069)) (node (lf 3457387) (lf 7305703374689027883040) (lf 3457387) (lf 3457387))) (node (node (lf 14564139169) (lf 94565113954348) (lf 14564139169) (lf 14564139169)) (node (lf 96114251527134608856825886) (lf 16643981418) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1958065) (lf 138001460822078) (lf 1958065) (lf 1958065)) (node (lf 11543863340) (lf 1071953475720249392) (lf 11543863340) (lf 11543863340))) (node (node (lf 10805813393) (lf 15034122292) (lf 10805813393) (lf 10805813393)) (node (lf 98531217821732469624815622) (lf 1103490769752735756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1720444884563509310) (lf 7305604282303086018568) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 15033524310))) (node (node (node (lf 9740205152083120300038) (lf 116561655595080) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1417261) (lf 15435874362) (lf 1417261) (lf 1417261)) (node (lf 52232775721031) (lf 137999044902938) (lf 52232775721031) (lf 52232775721031)) (node (lf 3391797) (lf 7305658332095684329492) (lf 3391797) (lf 3391797))) (node (node (lf 10134659219) (lf 12885426216) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 139651399532616) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 61029942616103) (lf 1103512761730449446) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473785) (lf 7305703376888051138596) (lf 3473785) (lf 3473785))) (node (node (lf 85772310036618) (lf 864785693569187884) (lf 85772310036618) (lf 85772310036618)) (node (lf 106115691421881) (lf 1130484879457419272) (lf 106115691421881) (lf 106115691421881)) (node (lf 2023603) (lf 134703462809670) (lf 2023603) (lf 2023603)) (node (lf 900819990092513334) (lf 8191327250706466537534) (lf 900819990092513334) (lf 900819990092513334))) (node (node (lf 12013838499) (lf 136347495776308) (lf 12013838499) (lf 12013838499)) (node (lf 57730333745221) (lf 1103472078591655956) (lf 57730333745221) (lf 57730333745221)) (node (lf 3416479) (lf 6272640657369000624136) (lf 3416479) (lf 3416479)) (lf 17046757502))))))
set_option maxRecDepth 524288 in
private def p34046 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42041488d21056e022c03385c90386367c81980b90c3e17d432b903f05f241327e8cd010bf242048438d310522348415b901d0b021614106906d195e336c0fa808f20fa172406b8bbb00963f440df81bb18a6320407c9059209b41341b6505980ce0be482c4fd180d617242c285830b0215e41b9836f019a0e0421e843f1f720c8c1d981351fa1421e80e8cdb1a0207d4840808f0bf209fc2e685cb05860a9413e802f20b63204044908720a2036c65788451a99421e840808f04fa009483e842f206603340e18d9ea0a30ac403385c9017240ec30f83750bea0db432b82f90471407684085f9052a0a646908d3101160abc80e819b038606fc0da8d9f18a632bc819806501b602e406d9060a09f023c0505021a0a2194a80ed0810bf20a64698908d1776413c8108255203a3402810d081210e32bc8478c81209e0be48468bbb00c617e414c8d31052a348415790910bda18bc329903f1a020c5c6299021212706940955091a10217e414c8d31211a2eec06c82951a420abc13f85c90cea0b3c1ba836ea11f0614833504fa10e32bc2e4904f06d942368438caf02b63532845c2cf1fba08e2844c7030ca5421e0e390810bf20a642e685c906e60dbc1948392a10342040619088a1032fcc2fc907f20da32bc0698087210234848439089018e070c0df81bb1b3e314c64080f900ca40cc820906101720adc680824505f204ac82fd05f0c5d42262fc907f0b924222843c5f920fe17248439089a09a0dba843cbf30bf241fc8368caf005e416c64090811a4217342e582ab03f6340415b806701a6410404381c3037e367c629903320e703e483950858e0a18f2840cbf30bf241fc8368caf01a64104043827f0b920a3c13e8cdb005e010c82d8c81013218442f6863b21020dbc0df8c53210703e40b950818bf2413483fc5cd0b960aa41569079812641e283ec5f90b9a172c2e480bb017e0dbc16b80e3055241ee156907983fa09f283bc447098141d638186aaa0e705cc05c90718c7a41be382861ca0db06d42e48385870a0dba2fcc5f91a9941ae2e4836f019a0dd42179069839202e481b8644a0cf02440be50658b920dca818c5850af201b40378323206117e62e488450bf234c41c0836f20bb02fc16f48458b9206d41c1836e8bf3412c69088450502336c1418bf3195e41745dd806301b64104157808b0bf2070c6cf903320c702e4830c61b20bf17b432281ca8bf30abc2e4837306de0c241ba85f91a01417602a808f0b9a0374113809f005e05540c9905b8376407a2fcc25501b641040e4864b0bf219e416a5059825608e482bc6350dd2196282ac12b00ee414e31790518e06181281ac7050c5121168288d4d070234c481a88bd108a17241148cdb049e34041848372a0a340d42e4836ea06b1d7c05f81bb036a40d2827c3831a9941361c08d4ca097024c13c502181e203e481050498bf6196a823c15b17751b6e38386daa08b196c05c85fb0c4508a6114801f0459410e2e4830b07060db2820c19b033a067c6408c53207b024481e503f83f208e245dc4c11b3d211645d9031108940f60838180a0770b3c81cc0b90cea40de381861aa06b173442181950326014c0515033886e10cc6c28fe11b2540c62e480c706e5211645d85c906da0dcc0e181bb036a21145dd88bd1a9a0e04698825504b63404817d01b19b521166a685cd02c205542648193108940b62e4902b817e0dca80dc1fb048926161c9836e917722ec2e585810ae213cc278901b0822261280dc05d2056368c2c0857907fa36147dd901d0a2922ee45d901aa0573ee45dd502980e20e8c1f55027804240960198226a04701447dc5021a03e320280dc5790ae216fc4ce48bba03622ea80fc091030122ee80e8d9b0b0215e46298da30a2a172445d84810906367c6c281c31327112c26048bb9326149c45d4fab8b2e3eaa80ec3091a99406e1858d4c9fef17242ae80cb06dd180e2ab85e48bff0cec346868f0c0617fc33e86f70d120bc42dc825305fd081e7fb868c840b0814103858ca03316a480bc58f065e170280ac58f093216fa809c5930ba940462cb85de9fe33fc4346500f8df24036383867e8c031bec30086a106f1402e2d690098b1e0cb42e0500783860dba802cfcf0069400e301869ca003168c2ef4fff8c061a741bd46878e161a1a7fec4a51fdd3fee08f81928d031a041bd86010d413fe63848ff78e1619f27fac2e3046e0bfa7f9c5c90b5217927f8c70b0ded3fbe2c785be9fdb1bf43404feb85ba03327f4c3430ba93f9e2c884749fcb168c1a982fe9fc7007401883ca9fc3025422283ab084d3f7e1688fdd8ca61c0c33a4fdb817e030425c4fd9868217527ebc07107cd3f563588fd38dd218d27e8c0c5019200d27e7c1ff040216327e6c071088a0f9a7e5c44f01993f262208fc7836e12e22e2c5ab0b893f1601881248b8f127c2e34fc38b1e171a7e0c5c915393efe03580e701053ef604a83a508413eee21f84bb80e2101c1d183e8896f12ec06584b69f7301ac074841301053ede0db84c5088212f27dac06b087e10341f44421887a10827d9c43f081a0f9a7d8c3450ba909de10182769f5f16e42748fad8df21b2638386c888b3114422c80cc9f5716e47d4c5dd1f4f1bdc7d2c70b0e113e8e2c3857d048a14627d0c59d0b753e7e234846b00693e76174834b0671) (ReplayFast.packedGroup 6 0x17b603382b50172187c2fa86570c3617b433a9128a0a3024c13c827d04fe07cc82851298b9244a481f513783f2141412051358dea195a899c12b186144c606c80d516f5407628a901ca25f093c12a8b8ea25b0a1c1418cb6a2571924891c6f50c11447e5d58fe1174d440603382552201410e2fc82b50eca1724893911f225a448c0df903d0616410c62f836d19120dd40ce81491726018c83451238eca44b488f85c9185a44ac0cf81ad22463222896c0850112022c62f8cdf0376433288fc0db223e3222895c765185a445403285f9224e0ad42e480b90c36187c2f685f50c8a18cc8958c8907060db417c812aa257445403285c902560be483e836ca2530be41b6837505a9449e21a8439224b33cc7f08ceea2473edc67c512180ca02e48618130a23f036488ec15b1725445607880f92229446e2e48485098233e288cc2f1040e0cea88bc4ff0a0a360288ad05b18bd444e0658372a2230254211510f81b603645c5510d85e2442e80785b8a213023c0515107833e069462b51058b96158a881c481166d2f261408bc8a20300ec03b50ff8cfe0bc287ec5c90b0a15e40da884506460dca87dccf30a0a35d287cc7050c2540e681c82d0a1ef0be481f50f598be31d42828fe118e543ce02a809ea1db02348798067037e43bc68c85c9035243b405c903b0c3e0dd42fa836d0cae0be411f50f381b603646468143172d43b60df90ef1a3206a40468067207a09fc2f880b9019e036406a8b9717a243ac87645f1811a019c30e861f0be217d431e8657047600440b946558caa43c63828664a183430432b50ef8896433a7efccf31756435c06c8fdea1db023c025809ea1d717340a190e9827a064a873c5cd009601340cb50d5887a4352872c435087235d22fec6b5017217f431245fb8ca6196c2f685fb0c0a1acc85850e38c3e02e2870c0b90c36187c2f685f50c0a1abc858d0b100f5437e37a86aea1bb196c36286b2a1b7019c0348ceea1b307cc13e50d783f208ea86ac08f0845434e2e685c90b0a15e4191839306d943461ce848507c5433e2e484c0a19b407c017827ca197423c64750c5886a10e485fcd291fc2349a848c535073a107a004c08b0506035400450879fc235f23b2d08720fe412c2fc90910eca341a859c633025542962e4843b1f6e346284ac0f101f2416c63147658bf2421c84885cd0b92022c84a876507260db41b782f9062e066c0e181bb21492f5e6398fe118e91d9684a85f9210e424483f85c9036a0dbc1b983170eca2f5a84fc077000604aa3b2cc3700de427c0d2806501aa0a0c1ba82bb01161d9407680cd085e42e23b2c0950eca14d469f509f98d2078483350958bf2421c6919091a0fe412c03785cd0b920c244228373048a030c065819b038606ec01981fb032a109c84a909117a632e468182851085424684e909f216642441408283179142ce15a8ca12166362a84fc5cd032a2f4465b8287108542560df80c320964254618508780de421c0fd909f0bf217342e490bf0336070c0df81bb036a0e4c1b682f92189432686180b8a18f1bd431950c5811e423484e8d23214b0ad461b8c9318d2019407c80db02564294861c63321831bd430f50bba1762e7285fc985210e07ec047806f019a091c85ec5810af210fc28950bb84c2352285cc0b90c460b4c85bc5fb0cf542d685a8c7b035a308285ac1a50352312a858c00707b9002615a82cf207619d4004806500d217b46188c410cc63f84138853518894276044808b18c542660fd8055044d421e047908d00de17e42e685cb0b920a94843836f06e60dd41848317130a0e4c066908f213242746838c371a4631a415d81a5216125762a3895ca1630224217808f00ca40ec06c90b11739428e63181a5186142766918cbd0502341a84dc7030c5d42662e483730612426c0259098a10f421c2e685cb011e4234152806f0bf216042bc80bf0336070c0df81bb036a427404582bb216a428c12282470612425c0258083013e064c08b803507ca144a85accb91852321466990b381b610ec85750a38bf2023c8469087213a0aec04581b5037e070c0cd80bf0b9a172c15290a3191e30cc696843b215a2e64858c04b014542be0329062a15b019401e80d7215701dc81bc0b9206e1812851c5f9011e4234843909d036a06fc0e1819b019617342e582a500de0a0484f90a3011e036c84890a988463282853c4850261428e15d808b214619d42f6861b214b30dc6a28065087602e2851c2bb05a14286037909f8612091284ec06f048a0c2468346418dd2190284dc5cd0b96023c84682a50b920dbc1b98309130a0e4c0f0809ea13332f484bcd2304b62e7284ac033019606fc2138c331852311414090918a6a266a843c5cd0b96023c84682a5210d26162e685c9017e037c4c25087803e420604780e3014533166628b8f07ee332280ec5c9118a23242a388c28bf317342e585f92102023c80e8fd1210e0a94846c20304f9421e7e890591a9941f61ba81c8a0b317241c0904186120db27e8d01d19b634047e882531b453f4680e8cdb1a0207d403385f904fe17247e880ad016a066c8208caf20da34c41b9836f209b0be41ba908a9fa3407466d8d0103ea019c840808f20fa17e42e490871a620a44690808b056e3f44826837306de0be41c082390cae1bd4818861f019a10bc05c504d8bf2)) (q (ReplayFast.packedGroup 6 0x416c19349c385920df24d6c0910b9a007402c805502fe06040d8819892bf467c4d6892f04be096c33185ff00e61a7437d86fd0d42257c54991430652270c4e59097869e0de24afc92f04be26b434e86fb0dfa1a8412d820f0cc640f404885ff00e6071c0d89097203e423c01791a122ce257c10a837d139645841c48d0292bf198c048820f0362423c80f802f234201cc49785ff207a425c4af897515a20ca44bf49ad925e083c331903d012217fc03985c9228a06c480f908f005e425c4f88215234226b44ba89ab15a20cac4bf51a18b9a172c13e82aaa12f16142bc832120da425a8a2c6630bfe01cc8a29143065a27fa8a2d19f0bfe198c0399143065a0ca44978ad515362b461a79144952724bc12f85ff0cc601cc8a1919f0d3a1bec37e86a10432096c10783290ae216042e58ad106f20d3c2798a9295a315c42c085cb09e62b428cfc5c916c1451617291450676096c8015143a07a16142bc8163107e0c8263cc70d0d1f1c1c3474bf980c6035c0cf81c902562936863864890bb06ec1b7466390ba2fe43318a4d170d198e497866322863192526c15518d1198e42e8bf90bfe16142bc866300d60134073808302aa055c0a7813d18f230841908a4d06c6463463d88ad8b9212dc22884c08cc72e1c331885d17f20564634466398f222b4331519d80e210fc8cdc3a307cd293663c85c920da0dbc0df81c3184231ec2648a4c8cc7198c63f51938cd61b1430c517198b6441e070829905bd198e031885d17f217fc17c892f04be09646348c5b18be01640fd830d0612089c6108c6d02a209fc14c828f220e315c5e08c63213a035c01c82b900f21814381862f0cc621f6095801104e121762ff82f9125e0444634832910ba05140ad815f18422e1c63c8065007621f463681ab227a18bc38186052286319407582df115a01e40688bc10532316c12f8c7e915b101463f487d861241b48c9485da3361734088819318d217fc19485c910ba21f4456886d05ca0d3c8b8519b8b9a04440c98c570bfe31a4194892f10ba21f44368377228a31b4127830918bd466604780e1053243ca8cbd06d18c946568c286a0a327317c12a8c64a3230fdc63851198532028a80ec6ef0cc12b5e00e804b147b06640bf45ff8bfe2a042e48a3d06b22d82526c481167d28062e6814f02aa0e322ffc5ff150126ce2e680bf0362407416f468d8b920e041b645ff8bfe26cc2ff892f0ae216042e582e506761a34385867d05e2083c10c84f314991a762cb85b88bff1a741748ad7041e17fc88c89ca8bff17fc5008d34a0cb06d4836905b211e00bc00e907f044d280683281bb18d117fe50085a3125e0cbc5af85ff13e1463e048818102fa1734017801d02024074113518d890212a42648b3ea03b0a640cc4b75a086338256bc2e9125e27c419d868d0e1619f417882190ae216042e584f316a917fe17485fe94030ba449785c915ae2ddc2ce85ff14012b5e34e85c915ae0cbc69a916518d11a7649785710b0217242e5837506da1a74174833b0d1a1c2c33e901d14020bc4107821909e62dd280ec2e906761a4437e868b125e40747f282571abd462e8638666a3130b0c8c3c5450ac51a762e4837506da24bc4d982e506761a34385867d0d3a0bc41bc825d1abd3ffe7ff868ca30b1bf437d518398da40f461d5181a0da41fa8bfc441098145f661b917ba07a31a28b7c2e505e53f0613e8d08943b0dd450e916f1f8145e62e48975135a0d3c4bf5177943a297a8bac067207e08e486c8c62a2e70e046344a1d8b9228741a5835915ad28762e48a53069e28728b8d0030675407680e900386f2400c346516f86a628328b6d03f06a60b528b5c2e505e145a66aa84351ac1459e0488278a2cb06ec1b95163880600fc03d516184d20e248478bc917a60a1465c515f8362423a8aec51f1f5d40f60dc903ca2b302448ac515b812200e401d8bdb18224566080818702fd4076174835906751d7e3858709202118a631487050c0d047616185810af21d7c2fc8765023a40728a9cc630a6a31d208ec2c30ebe1d9408e8ce504ae35223afc5c922a60dbc08e90310ebe455e221855c8ebf17341618393117a42ec2ac80e50ebe03328aac5c91f6d454e08e904b058617342e480cb033606ec0df81c3036a157484e839321a614441b682f912f634ec6a288bd086e0b1c1668c3718d2121407c9120a2a3110c06650a7855e0ac466f509580ca34646889095035a429a8a7c065172e347468883fd00fd449621b8433224945362e481bf06160dca894c25b196520fe080905a823b0b0c8949043108a0d242e6914b229206ec41f8193023e047445c8155229a453c12d8bb6a29f33f48a480c7061209140fd8cd6a29b09741308b93171e21260fd8226907f15142e48823107a212c41f884905ca3eac2cb825d0bba3fe4178514384c231fa894c3490b9a44a42a28845228605548a591490376064c8a651498b9245228a6c5c91046212c42482571f55452e2e4832f065a0db28a1d143117945261b9832906dd451e650819f188945161729118a287095412b8bb6a283441c610819d184944fe0cd8c8d033a067c631903d18613f7e28e8fe11fbd44f609580f901e62fe289dc0670c42196405c854f048144e6138906f817241bc332512d8e06198a894c2c322092f268968bc917a117d66898fe11a21) (ReplayFast.packedGroup 6 0x6c461280d70336018c04580b90c461b14375861f0dea1abc30d87030c0a05bc0be80cb018e030c11788e518a614d4622842700661df44d9c4fb048d239606580630b92157428884fb1882313c1fe90b0845f40f41178c3304c2313a117d03d037a312c8d581bb187602cc6168a9b18620ae40d88c2501ae066c031808b0172188c36286eb018e08bc61481fb048e13ec8d9877d8bb21552117d03d04be313a059c16f02fa06c40de81bb207a066c06580630b0a15e42e4822f064e02cc4728c251876312c06b82bd23561df48d789b301722efc30d861f00721c0c37a86110cae46dc1288c29152630c40fc824109f6157404c8c5304da176450851b7818640fc11c90d918611df681e81bb11ca30ec15e81b1184a035c05985850af208bc19380630b9a0e3c619825506ee1df48db48e5836201cc47291cb23a3035c8878c8ea3972394059903d037616142bc822f064e05bc0be81b1037a066c0658063239609541288d25191e32e48d386e90c96471c8d851cb8166066c8e582bd20a9473e061903f0472473686c8c8ca0ab018c84f86c50cb608e4008800520a9427e031860d0c6e427a8ddc43b20654306860823e91cb46ec059903d037616142bc822f064e23928e5c1bb0362066c031915b192e035c03b91c98c121bd432481caa37706ec12c8d5f237602cc81e81bb0b0a15e41178327238f1724520834f140947162118d8aa38732847f08c9ea37706c41288259237a46ec8e0ccd7152634728dfcc8d152632128dec0d7195946ee059816f02fa06c40de819b0196018c8d386e90c9632b48d8c19b039102ce0dd91b105fa02cc8dcc2591abd46c60d881bb207a018c2e685c9184a30ec06b82bd23620e3c83e825506ee46dc3c683590f6d46de81e81b1184a06ec61d8377037a312c8d5819b236b02e430d87030cea0b528d9c55f18a546c681e89b3177e00e40de8c4b235606ec61d82bd0362309406b819b00c646bc05c861b0e06191430880bf039202641ba827f05bd26ce81e81bd189646ac0dd8c3b057a06c461280d70336018c8d780b90c361c0c322860522b22fd401d807704a230a44d99198a35f022c0438c31235b457c5df51ab886610dc6228fe1188102ce0d881bb00c60bf48ad8c9701ae01dc30286070e061c1430d862f0c2646ac05982b1056e3494684916722be09fc04c8bdaa35706ec0d88c9701ae06f46ad819b00c646ac60880f3025a12146a98fe11aaa023421980b8a35706ec0d88c9701ae06f46ad819b0196030c031915917b6021c05c84330846355283ecd2505fa30ca4d9c1b1207a066c6148c2520fa26ca8d4c19b017e17342e582ab190a41f416f51a7856e07e404585c90c42196405c824109f615242ae90331b3d46962e4916494bf03e40d2808b066a0bf40b889cb218e18fa50eca1d14bd4686362866a997332e483c8d02a33f0c2c346518fa31e3202549c1fd1525463e19a8d20a317109c694517983fa0aa28b0c62507c21ad634d86b4a2bf023c1488278a28b015414a913d83fa089a85ec61d017141c605c907102e1428606b80d11912457c5e6504181ea03cc62f903d1859407689e812b012203c40bf4ad19a060cd46924aab8b92410254dc09321192a4e049828f04f529a689581c893ff07ec850484980b221224ecc06301a2026403c91230c29272e07c812a92bf0cd4137467f81d619fa384c5c910b91bee037901a8cff06c480f8023005e40f404885850af241b485e83268cc3022c137417d80e616142bc892f0bfe198c81e895f233e27fc54d8a9322c245148a183290cc219fc19381bb231e05f412c8ce08cff24bc2ff895f233e198c4ff8a9b152645848a2807322860ca433089ad045615c42e5858109e2165c81e8091045e01bc38485310cfe16ec2448165020200d41de8a6915562b444ec467f8df21bec38386fd0cfe1a844e58379069e2a02384c69d04c6407437f466184c2095467e869d195a0c2437c8d5f0e0e0ddc33f89ca82fb198c54d85ff152601cc4ff9161228640f42c2857902fa4524193417d93fe2a6c49785ff0cc6257c8cf8a9322c21734048817d203e04040cc829501e201cc8a18329228a1a7437c87070cfe272c37f86ef0cc209fc81e82f900c608bc184826301b20b1c3848c25191a325c04581ab069e04ac8c582728e131a7437b870b0e120ddc8c18d091f5640440cf812b011610ec86449cb94be45ac4e55161a07a02442e685850af2172c0d8901f211e008c8c08327211a0aa407590bd819a091c600c55921792a6e4ff866301222a6c0d8901f211e00bc8d04a9b92be198c81e8c2913fe467c04885ff05f224bc03180730b9a16142bc85cb228a450c642859701ae067c8d28327045e423415582a522b20b0c0b28c01091200ec07985bb02561bfc31786ef0e06198430282630a6201e24ffd19f12be198c2ff892f00e645844ff8a9b22860ca48bc91a5837645228bcd167196e33048bc91a319720984164869d14be272c37c833321ff1c1c87f51a38122173416f80bf01c205f456ad01f0202066254dc66312be45848b38091125e17fc0d8817d211e32f40f081df153633048bc8bc905be32e254dd06d061232e412a8cb293ff45844af8cbd0cc6451404881b102fa467c2ff892f065a078456a8a9b15a227fa8b0c6630bfe26b41138a93a07a16142bc802f03f6))) (q (q (ReplayFast.packedGroup 6 0x2244e5862f0c6a1c0c37486110c0a18841ef80b9013e32cc01e807704be33f204fc0d7017e030c03190b300ee00dc01c8bcd2332027c6708295214d42ce0598c5f01120dd406b80bf058e33848cc82df179a427e13f8a5f807202621efc5850af2449467c81c3064e471c673426b81ae02cc0cd904104d631941ef8c5b1526318c15b905504b231fa1efc0d70166066c06580630b9209440fa9055213e0afc3628c810cb642ca135c19b208209ac06b80630112272c31786350e061ba430286210cb20f7c5e98a5f0072094403b504181ae0954158905487bf018c0cd89cb0c6a1ba432c862f0e06181406b80cb0b920f7c820905500ee0afc002803d19ae42ce11e90a189f61572820c25104b2470266bcd211526336a1efc0630336272c31a86e90cd21964310808901ae032c05f85c903f20adc05c824109f60b7c2ae827f04e209bc8d38549066a070c6b0426b81ae066c031826b0112272c31786350e061ba430286210cb20f7c12a825104b2297c8838cd694bf066c06585c9197207e415b80b90482431427d822f8aba34c2094c375038e02cc2e68195045e09ac04485cd038e02cc0ca8063033604a413546aba2be441c6698cb70386297c66043df81ae066c06580630b92415403b82b1056e0afc002803d197208f48af84fb0aba3482135c0d70166066c135905505620adc632915f18c509ae059825504a245c4632424d8196030c211422f8166066c0318c5f011204a607c89cb0c661bd431f81728167066c06580c30b0a15e481e81bb037a06c4059822f025209341938ce719f232248ea8cdf22ce09f413f8033084e33cc04691c723c242840e48bf90c9641043748c050c2e456404c8bcc849b032c06185c9153609341a891d304d50d460458087011a2f4486a8d1284d72a6c094822f036206ec0cd806304d6342464680d707be02e430f83510dea000c85943df95360b041598d210abe340a1a8c1b11536323406b81bb1a1202fc30d87030c2219148d8837506ee340c16f86ab04fe0262135c351025208bc0dd819b00c609ac001915b02560ae48644351836201cc06b910f01a20f7c647426b836201cc13591d1037609ac60c81b10336018c05c861b0d561c0c1a886450506072c6474c1985720abc692426b8376066c031826b07be1aac05c82b9057626b62af8d608d5704a411781b10336018c30d861f0e061bd43228633025603cc0e58bc522b22ff21efc16f02fa06c406b8bc521aa476c650426b953605bc0be81b10336018c04b80d106a209fc13582850172186c3818645235207ec4d6822686a303441268129045e06ec0cd80cb018e018c04c89d90c2a184c1f886f50e0a18cc30e812f0172121415c82bb1aa6358428883ec849b2a6c094822f036206f40dd819b017e018c6ad8ca91a32035c04582b9049a02e430d861f0e061bd430886450c6646c4095837506ee000c0798d2d18320b7c8ac827f01322faa126ca9b037a346404580cb018647a46c58fe1084e35f41d284391ada367c01f83f721aa2fac2af89d9050634b2094c22f016606c40de81bb0336032c06380c300c60be41a88cf91ab632a454d80d71a32022c15c91cb19a600f40fb91e5215a01dc30287030d5617ac8f48d8b1fc2109c6be8033072a0e9412680171ada13ec09483f707bd47a606585c9086210d46be8d9f23cf14442ae51e586a206f417c80b319f2472c669825f1b39321629a8d8a86a302cc0d881bb0336032c0618063190a42846738c89224a47848ea8cdf22ce09f413f803303fa109c6598cf3011a0d44382861301322f348af8ce106ee0acc12d903a86a3187432380b906a207228eac0b323c244940dd8ce7214205bc0be819b00c6022c15c80b90c36187c38186f50c0a1abc8ea8cf30a6a340467e807704c2478e2af8ce0a3c300e401d8bcd22b230128efc063007e100c03c51d58166449411780cb0186018c7f0842719de0e541d2848507b60fdc6754c858196030c2e48c8523a710cc21d8437206615742888cc5884635d2642c1b10376018c66286ab0e061814642803d23a6325c06b807704be357a8e9cc85007a331435587030c0a2a6c0d8806323aa323406b91d300ed47761608d20a3ab321466286af0dea187c0b7817d0362066c031807301160ae405c80d7221e323c8ea91db8a6a47662af8cae990b331435786f50c3e0be40d881bb0336018c8e591d91982321404582b901ae02e28ebca9b0b96158c2888d111a4e327c6a982b901b240be1bb82d4998b0be411780c7205e475c80d80cb0186018c0398ccd1fc2109c6648395074a121466283daa3b32a6c8e58cb6a3af40bc8eaca9b05f208bc0d881bb0336032c06380c3048a00cc2138ca11aaa344c04582b9215a097c6c7502f95360be4117816f02fa06c40dd819b011a40bc29a8d09191a0b048e58cb7215a474e12f8d1ca397031c80d502f85f208bc06380632396474c8ea84fb21a240bc288901b199140be17c80c7205d475606580c70b9209342ae81fb19b5474e0468a9b045e06c40dd819b019617248ea855d011a2a6c03184fb21a214446a98c9f23a634428eacd61195e34848e9c2b92159472e0638063048a092c0fd84fb21a2472c66d825f1b45472e2888cc904be36028d7c25b04c2335a858c3f707b908be81e81bd189646ac0dd8c3b016630b454d8c310572) (ReplayFast.packedGroup 6 0x1b1431180b90cae1bd434b86670c32049c61881f9066a0d7c13a854b2365049e05981c1184202240db8c2501ae030c13c915f04fe297c5df409f81120af40cd80cb018646dc32d86530cae1b1438186f50c4619d434b80b906ba0cd4618827d04f200cc13f8427059e31146198435236500260cd80630b0a15e4093809f025226b40048349057a0bf419385ed197a42840689115036e19a48e78bc50cae457c37a8c8d0d2e0d5a88ac349024e02cc0e282fd21a709ac0ee8a36a143066c17e82bd0bda4152830c4350872470a334c2fd0bda32f41a485cd036e0e3c334423f819617242ae84fb180a08fa65ec2bd0166066c0618ceb22ea194c32b87030dea19d434b83610bb232042af8c6501b20b522f6c0b304b231fc12c825104aa0bf415e819b0196018c2e480890bda323c8de91bf03f20cd4508835d0d2e1a6437a86e90cae44ec12090a1195d17b6128825505fa281419a8cb90bda0e2413545ed9a0e2a4c65e4009825217b48dc80b30bda31b404f8c970252049c8ac9061135a434c69a800911fd43ce29a8d0883ab0afc03180d9236900260598c6d011221bc0cd80bf0186018c0ea838920fa03641588fdd1ac210ec81d827f04f23424004828117b643cc6604fdd8562032c2e4855d09f608ec602cfdd05a917b6093809f22b241844d68129016643f462b8c05222a17b415882b7191e32348cdc2d9209517b60598c570112066c06580c300c617246498381191e03642f68caf0aba13ec16a86770dea195c11d90d7239945c613e8c8c8bdb323c21d90510bda3232602c259195926b604f8127016630144d68c6d21fa315a8acc1b70386325a4d6cc050252027c09389ad04b2357c87e8cac935b049c602837502524454869915905620afc4d6907ca2b70fa41f8807aa2b321bc07c806322b608ec32d86c522b1456e06585c909f615746b084ff1abd4566044819b0c8605ca88cc7070de615b2869c86f0336018c88c90d30471446615882bf135a349288ac129013e049c2e490fd06da0be488a82b1057e4764647511580c6066c8e790d38cb61b1431b89caa0c3356c87e8ca8980b04a409385850af20d241938c04a087172447588dd869e2372334c08905fa0af40cd80bf00c606dc4e586350dd2196433491cf04aa094464791bf05be07e419a827f04dd33de37a8633139533ae63d81b718ad301617e91c68253027c09385850af2322487e832719ce04a4539c5c9238e0d2c1a98a848253027c64481b719f2449409390fd19ce16142bc83270166317c044819b0186018c0948cdf04f209fc13582d919c2036415990b884d7172450a8ac706b22962094c09f1912049c87e8ce70166317c19a8a59024e027c64490fd19ce0ae40db8cf9224a07540948ce107123392094c0b318be02240cd80bf0186018c06c90b904fe0a0c1408bcd21e632ca04fc09f025209ac5398c0505f21a346724c05813e04a4135911517f129ce094809f04d6035c0e381270336032c03185810af2172467090d32086157467e851904c229a403f807723be0fc42028037007633ac67b8c050cf30e8c23983ca84d7070c06b80b30336032c061806304d629cc83091590c92192c37a86e90be6182431986570c4219e488c807704aa08cc1188c651a5a022407c80b9002e10cc1ca918aa233035c0cd80cb00c60004001812d223209541198d2d017210cc8888d28a233035c06580c700c601fc1f89119197234b415b90d7090a13ec1f68d26a233035c88c515981ae46c288cc2b105a9432612a90b384b234ba830c0d703364182539c26b05f2070c06b819b0d1a35145398cbd20c329a47e04a73816631a404480d70336032c06180631526341c83082b7017210cc2118d3e84d702cc0cd904114e63194634838104d53f060318251007a01da094c09f016604a47e08a7318d93f060cd81291f82027c06b82bd20aa096453980b318fd427e16c838e9f8304a4059809f18be29ce07c8bf886af0cd41ae4129813e04a41ab8ce68d57098467e462fa24619da1abc62f179a02cc62f809f01ae066c06181c902e2192c1ab83350dd2337c33c827d04f2457c0fe827f19c232cc12d82ce8c5f02cc62f8089013e035c0cd80c3039205c432583350dd2337c30b909f04f105c607c808907be05c2094c1c70166035c0cd80cb018e018c2e682fd18da21bc04480f90252064c0ca862f0392014c1c786490c96457c37a86e91a1217cc30486330c420adc09680b90d5601e400b83f107ae0e541f38d528d5702fc061803d22323302094c2fd0d55027e2e48375013e0be41b6812905fa18bc355c6ab14e602fc0618037007202845ed4a7381ae066c03191c900f121be06181f303f23f02355c1c7024e02cc0e285c907e21aac6a884011ab2130c25b46ab816631b407c81c7024e071406b819b00c61aac82f812c8d57032c06385c9096e130c6ac84832336354a317c0b30b920be41b682fd18da03e40e38127038a035c0cd80cb018e018c0e586490dea1824319862f025a0fc425b84c31ab2120c2008d5323363542317c5cd038e02cc0ca85c905f20db417e8c6d024e071425480d700c601e403f803d04aa1aac83e43df8c7a1c1432381ca82530dd42e4809f05f20db40e380b30b9a339c1a583530252064c08f8a7282531724437409f86ea035c09380b30336018c094826b18be)) (q (ReplayFast.packedGroup 6 0x2a6c84e819b00c6027c6be8d8b086240e26a4c2af0b9a071c1c7860d15570ddc19a8a588cf700240e38a9b0166173408e838f11ca18341bb88b504c231fc4b58d1c8c1b002406585c90aba14440318d5f1aa609841fe82d10cf601fc362860c92d70ddc19a896a83ab002406580c30b92474c2e585630952071c0598009153642740cd8063013e07540e288e501721aac30d87030cea40bc69a830d2395239660c82b31a111aae05c90390c361c0c33a902f1a120a0466041d5838e12a4004809f019617242ae851101662a6c84e819b00c6075455583750d560abc8da46ab80122aac1ba81bf1536066c0398c3114d2453a0eac0090b9212a40df81c7013e2a6c2e6839306da0be40ea82af1a0d07560598009153642740cd80630172186c30f87030dea1814357863311ca272c63441279536347415780b90c361c0c33a902f05aa357c1ba8aab1a91027e00480b300e646bc85d91cb061a0c240e240098166066c031809f024e06fc0d990870012317c6448ce719f2449404480d70172186c381867503aa3384355902e83ab157c0ea400983aa049c0d9809f0186018c00491711952035c8ba855f1a5a0ddc7ee81f303f209f468c5171a10e032c2e481d50aba13ec09381b30166066c061806322ea45c462b80d717ae45dc13e803303e6109c1af808d18e945de84e8c6303f20d7a5ebc433086e2f5a8b8d175210e032c2e481d50aba13ec09381b30336018c044917722e2469c1af8433086e470a8d3c0d90abe323a8b8c0c303e607e48b85177811245d40049087019617240ea855d09f6066c06180630b0215e406b851907aa3f848bb81f3000a07e413e85f5086642aa8bbc35f047610cc32987030abe19d48178d28a2eb075412a82590abe34ba004d087019617240ea855d09f6049c0d981bf013e00240cd80632306325c4378d5b0112035c8ad91b906bd456e21984371aaa42c67f08d52a10f075409381bf210e0af4158855f1a49421e0ea8127037e339c15991e283ab049c0df81d5135b26b415f82c119cd26b668082bd1ac107564d68127037e027c059819b0186018c0ea8d01190235846cf9033011202e430d87030c0a421c690827d03fa3f0466d508781663204044819b00c640cc1abc0b90c3a1c1431e8275866a05d20eac9ad024e06fc04f80b303aa33e46ad8c7b06ae346419a8275086a10e452fd0871b1509d61ab8d1903f202cc63d80890336032c06180630172187430f87050dea199435782750a6a362c7f084271afa0e541d28505095b42c46b64357816631ec044819b0196031c061806304fa00cc0f981fd084e334c6c58251007a10d41af80b909f6141430d8d7d0e06297a0eac9ad024e06cc0df85cd0b9212b41c7835703aa456c6448ce719c22b1e2ec8ac6a2b745d48ad825504a232e28bac5cd037e06cc1c780c30b9207cc0fa886f04fa32e42ec8c8d158f0ddc563515b8876066c03180890172187c37a86570b9a06fc0d9838f06be08e428282f922b613ec06580c70186354c684827d00660fba8adc5d914e6172456341d58b9a049c0df81b3071e10ec059819b0b92317c6368c5718ca176412a83770f6e07521abc127037e06cc256843b0166066c045835718be31b462b8c6504aa0ddc0ea44ad887626b4059819b0196030c03184ad02fa317c8ad909d18c6454c05c85351fc2109c30f90f518e60e541d286f518e21abc858515b8166066c06580c70186018c13e915f152600cc0f98bc118b6021c01c825101720d7c30d84fb0a0a1c0c6398a5f8c0a456a256c43b135a066c031808901720d5c31086e90d86186c3818611024e06fc52f85d90959297e04480c31a1209e48af827f14be2f6a256c19b095944ee2ec84aca22b172468490a18bb22d721abc43b135a066c03180890172187438286b70c7a049c0df80cb0186108c044843b033641146aa853506ad41162e485d9197b0cd454246698cd2325a4d6c127036606fc05980d701b2034462b8c97195e323c5e2915f21aa3234334cca10c330cd42a4c5351501049e04f80090166066c0618063184230b46258089025246ac0938c3104fa00cc0fe8c2904a2152462982bf0c320d7c06c80d1235a30ca30cc0cb018e13ec28283ef1881152600480b31842027c62580c30196049c618827d185a07f46148251235604a4044819b00c617242ae84fb0bda0d7c158854886bf411411d41278012027c62591ab185a04a40598c210112066c06580630b920adc1af8c530aba13ec093823b0cb61b1431180b90bdb03642a4c55f18650d7e0048c2d056e027c62591ab01663084044819b00c617241268c450a6a2d842ec8c3b21fa309406b80b90c3a1c1431e86b706af107c0098172813f00240e08c2d013e049e12c8c4e813f00240e081c3187616142bc832714e600240e08c2d025202cc6108089038630ec15e81b7184a035c2c28579064e066c06580630b92027c11d84fb06ae15746198c530a0a31047f08c45086a02e430d861d0e061c143088665024e30c419a853504e90d5e09480b31842022461280d71876066c03185cd05860e3c8bb8fdd18a615240ea4129818607cc0fc827d1861027e03180090382070c61d80b3184230b40db8c2501ae027c15e86530e0619d409482d520f904a60e08009036e309406b80b31842022461681c318760af40cd80630cb6) (q (ReplayFast.packedGroup 6 0x34fa003c0cb018e018c1ca800707ce0fc403c518b845e34ea8bac0091536341a8b8c61d0e0a1adc31e909d033605d40b9801322e20cd46a98d611fc240cc6aa51718c421ba43618d091a3244ec69051618816117a642c5d91909456631280b88cef314c21a8c4487bf07040e1822f0166002454d909d0336327c1ef8676a29f453c15c82bb1aa612b46b0514f9536342468884ad1989352630f86f50c66186c38186450386002454d8d091a92323233bcc411a2219dc6a950e58dea17ca870c5f5086a3482656ccc521c912c62af91bb1afa47a4306422f8166002454d909d0336018c61b8cad045e320463184b1057602e2126c5351aa908be126822e936703e4618424da1c2093461b80091536071c0da8a791a1235844d98c3b090a42966aa8535166d08be870824d195a30dc0598009153642740cd8063045e02e48a785c9038a42942fc422fa1c2093403f80b300122a6c84e819b0c3a1c1431e817301f208bc61d514f8386439668482bb1ac143861268cad186e02cc0048a9b213a066c03181bf1a12358415d80b90c3a1c1435b89b3215342446aa49b38166002454d909d195a066c031824d186e358468482bb0172032c06380c3084e26cc1d28d50a14b0aec6188d19090a2cdc2a68b38896332b461b80090166032c06380c320e6109c4d983a518e10936059800915364274656819b00c630dc66280b90c421ba4361861f0dea18cc30d87030c8a093469084b1191a352484cd13b1a31093661b824d20e602cc0048a9b213a32b40cd8063198a02e430e87050cca0cd4852826f04fe4262852cc3700120f5406381f30b0215e42898246a13330dc1269073066a02cc0048a9b213a32b40cd8063198a02e431086e90d320f5403f80bf018e16042bc851304960b7c17c837506b9421e2e48a84a0e7002454d80b320e305f4830d153190140ce29a841e9a9302cc0048a9b18c6066c03181c11862272c0b8834b039133ae2e485d9115112c60cd81b3036e30c468c84850bb212c2662c2b923b926ce30f86f50d5e0e54019806307ee26cc1ee4cbd85f20912656cc3700122a6c059819b087210dc6408d210bf2367c6b081b703820cd4657817118a530de2af807e94f345646ad81b5195118be82c8d44845f416461b407f801202cc0cd80cb00c6172403f8c65045e34940df81c30eca30cc696855d095a03e427d8d2f1a4e0ff421b8485025a3f541f0422f801201fc06580c3045e431469884ad1a4e10c42118d28845f002454d807f1a0602cc6328335019608bc6938fe11a5212b42a48d30895b17248f3422f8166002454d909d00fe340c15c819b00c602e430f86f50d5e032c0618d2f07fa08bc1ee8395073a462a117c0cb0b9213ec27e822e824f12142ec8a7880ff02cc0048a9b213a066c06580c300c61724093855d09f6144425682b300fe06cc0db862f0172187c37a86af195a17f46ce8c4f21a212146c783e3072a109a2fec26107fa17f2656c0b300122a6c84e82b30336018c05c861d0e0a18f46398d11188219de19a80f902ed18be06580c30c5e35f42198cc48c5f032c06184370862471203fc4ad0566032c2e481270012157428884fb00fe02cc54d909d0336030c6568c9f04c20ff42fe8431215117f603190e0895b049c00480cb0b92157428884fb00fe02cc54d909d0336018c8ac84ad191a325c6568c9f19520abc0df83fd086e309405c848522c112b603f9159024e002406585c90aba144427d80b3153642740cd8063036606d461d88e51abe354c6ad83fd090a10dc2fe83e083ab00f412d8076824f002454d876511ca01fc059909d0336018c0ea8127190232bc8c781b3036e314c6cf80f9206641c2093c0630166002403f8765153623940ea909d0336032c0618677024e14d431780b90c3e1bd435784ad197a315c6758c7503663f842138c2118e60e541d2848523220f6a256c62f0196030c03185d90a8e12b40db8ca11fc2109c64f8395074a0f741fb8c9a895b032c06180631b163f842138d7d072a0e94256462fa0c210ec3174cbd8b9232f2093d09d0336323463190a5036602e40938c308cef17243318677191a06dc68c867b8bb22d8233bc335150118be21c81b714bd18367f08d8a83ab2a6c84e819b22b2325c6368d5b0366456c8398c3a824f03e430e87050c7a05ca03fc5cb00fe158a04fd0e51b0a10c46c9407f83aa071c0598009153642740cd80cb00c617242ae85110c1a09fc31782af0506049c0e18d9d013e2fac03f90d50c0a362c38191e90c13186c05c41278c1a18bc141827f0012049c13091af21322fba093c60d0c5e0a0c13f8009019617242ae851101662a6c84e819b00c6182403f8d81024e2fbc21890d51b1d1826306862f05060abc00480cb0b9215740e380b3153642740cd80630c0a182438186f50c3619dc05c91d7205e10c45ed90d51aa901fe05f80c300c601fc03b83fd006e028c5f0462f8012032c2e4855d0a22075454d80731a3234740e181c104c223946848c31205e18bc8a7460d8b96002406585c90aba14440ea80b3153642740cd80630b9a19ec15490d50c1a346468e8d111a26070c130843111ca40e2306c5cb0012173454d867b0552435406585c90aba14440ea81c7016642740cd8063055e421c0e1860d1a920ddc6398c75086242e2843c009019617242ae85110166) (ReplayFast.packedGroup 6 0x430405c47ff856e40fa306c0070c1a03bc3ff842f0abe45a48f590b08fff183400385c90ffe45fc6ad47ff8c1a03bc00381a90ffe157c6b091eb1aa601c47f090f39aaa033404990f30ff147ae6b08ce70b0215e41ea85050a3a1fbc3f980cc8fff1834673808900c610f421f84431aaa354c4d68d61073a141405c861f0dea1abc1ee83fd1abd183600385c90ffe10bc260860ca1b310bc888809e8c1b10bc2af91bb1b3e10e421a860d23b91ffe8c587fe990b0b6413c47ff800e172486c855f190a33e468085d901de1ffc8f3c801019932160d3808900c643642af89ad0172188437486c30b92479c7f091eb23e20cd45408c85150947c6038800723da069c89d51e7800e16042bc85c90a3a47748f385050fde29fc5ae833523df17648f6d1d91a31479e30e87050c7a069c04491e6a1b3110c4d690d9087e332286cc5810af217241ea851d21b233e468085d9210e2d7286cc1a70112018c05c861f0dea195c06285c923d6141453f8b5d066a0d642ec8d1921b209028f5c1a70112018c05c861d0e0a18f48f3c27519ad479638286b6a3c7024c0664c37986e05da8eec5c91afa36142ec8a850ffe0cd48ec8d10a3b7018c05c861b0e06181403d800506bd4766049827923af0b6c0664cc98b9235f46778d850bb22a1419a8d11152633241288932a3ab337c8af8bcca3a734042808da2a3a32f6c8af8d08a39f00c421251cda39a140467c8485185947366ce8485189d472e2e4800706de17347db91490725471e05c90c3025947162e491c39f6e325a8e0c16f0b9206748a08c97237f0c5c1b951bd812a109a8dbd031019946ce15a82bf19c146c68778c9ea35f0bf48d6c535141946ae03780cca35317247db8c8e978b17247db8c8d22be2f128d3cd2122be2fca03fc5810af2172403f5191866a0f542188737013d432603184fb21920d7a211c095088e108a8c7c007219d0756049861b0e061814031827d03fa0754659518b800e45d62e4917ea2e3018c282825106bd335e30d87030c0a3484049908d1a023f0466b505585fa4152059d14f016634428a7c3d5086202cc689510385660af467050a58b92001c317c44f0981188e6cf862f057610e4044806303f2188c28290a506bd41ce04a9072a14b09546964a9789fa2a5a6a4ccf91b3e16042bc8d7d0a3a196e2828a968c5f33e431787648c47001c2e48d4906dd0b3e044800700c61724049908d209633e413e837306de09fc15f81f303fa0be41ba8cd304a208e432d86530d8a1c0c311867501720b3c0ce8d2d20da32a2843c4fd19f941ce21e842296eb2dd46724a75812a10f40778a75084d35862fc8d6092d718cc00385c906e60be484a8c31229a341a3d2c327028a0c7a3aac0d701b21d5465047a19a26172419a85d90f4a1e8406680ef12d52a6621f8d750b9230046c784fd153141662249110a067036421885fc980b0954602903e9a930e046a24bd381b203445e94009801202e2686c25506bd1d568368d288e6f001c221855f049a34a44b58d8f04c21d5439b80cc8eab34a42e685cb0ea90936049827d004a09323aac08f17ca0aa4141875492d734a468983490b9a172c07680e319420e3c5f282a9050625aa126c5cd0b96024c13c827d019a07f41264c37800601e253ac02701990f9e140811c87bf44446aa424d81c60ab2093c09304fa00cc22484268167110c2c085790b92024c846807f8a321572004c61f224601ea003c0b3000e0364068800918ca2f0486a855f20e5002600380d90012032c03f81b5036e049c88889b307ce09346ad8d8b0c32367a126c3e70196444403f81b50b920f7c5408a8514ea17641264a7587be032c004800701b2049c4d9807f0366314c53a84811b36131c53d43df87ce032c004800701b2049c4d9911100fe06d40d98335187635846aa853507be440c6ac43df80fe06d4065812707ce0cd41ef8d5287cf032c004800701b2049c4d9807f036e06d40d98a9b018e17246848d111862346469085d91672120468b840b15fe0f9c1d18d0d080634724d9c4ad0abe349a1efc0bf081608be263845e824f01fc0db81b50366001c06880091536172411784b10bda0cd45408a75150a19a429a85d907be049c62546699b3e121462945ed9ab630ec6b08bdb090a435485244b18b9234246188d191a4212142ec8b38824f12c409390d517d5049e2e48126896343545f943df9b26362c2ec9086845f01fc0db81b3036a001c06c8009153617b42af8ad11a5a05c62428a7480ff001c06c80d70012323c03f9059192501fe00380d701a22f1486a80091536323403f8669195d01fe00380d7234d001e00480b3019608bc0038c731fc212b48394007845e01fc0598009153642740cd80cb00c6001c0d981b5036e453c25880b90c3a1c1431e8173206626ca003c22f0166002454d909d0336032c03185c9000e070c0e0914f186e0f7c7f08d49206618f4382861d017219dc8b48335150a2a040b8854b195d40ce0b9817501f20cd461d4d498196002411781c3229e02cc54d909d0336018c8708d49017130de0658009000e12b41ef400780122a6c0038c37019608bc8a785f9057601fc82c8d06800f30dc004807f045e12c40598a9b213a066c03180b922e241642fc918b22ea3f840598009153642740cd80630172187438286b70c361c0c30280072066))))) (q (q (q (ReplayFast.packedGroup 6 0x108c8c847f984d217342e58d8b21aa0aa45f5828312dd199613a8175000e199469390bf086647ca135ca7304d519960ba8275086210dc69484231a590b560ba8275000e0b548dd85f10bea10e421a91c114bd18f61bb826a8beb17342e48d611a42367c049908d1f6e34041c78caf04aa0ddc47f45f1a18a34c216ac17504ea001c13782d50bea10cc8528d1885ab10dc8a784231a3109be217824c83ab0934681417584ea05d413782d50bf21d9440081d516ea0b3e03180730b0215e42e488f3126624bc2a3826d0a6a3f7c49641d584ea09bc16a8765100217e40ba808902de001c03185810af217240ea824d19be0954499892f0a8e24b428e83d50bea43b485185f101710756137827505aa1d9440085f90112018c22081d5017206a416741d5800e1724137837305f20dbc1ba8175087e110413a82d50eca200430f86f512d6075403182550ff10b56137817504ea001c03985cd0b920dbc1b9844305aa01bc184839321761d0407680cc85ab17241378275000e05d416a82af0c7a0dbc1ba808900c6472c67e8cf904c206a48da463d82ea0b5415780070b9209bc2fec37305f20dbc1ba835780c6301216ac0070b9209bc1b982f904ea018c2219059049a347416a84ad062e433c68883fd21290b560ba800704ea09bc221824d1a3a09842e4855d09f64164689837305f202240b780630b0215e466f91cb0a32429c85890ed216909be1ab8cb90112018c0ba827505aa2a6c47280b90c3a1c14332863d0b9226cc13784430aba12b427d8d530bfa357a137c06f0112001c2e483350f2a05dc008826f0506110c82c855d019a1cdc27d80e317de12b48198be093672a6c2e484430aba12b427d8d110bfa347216ac2d506af09d488242d5997205d413a808900c626cc16a8c190172186c381860506ae354c673825503f243247dd8d5122c6357a1abc08900c60d5a3d2c0630172187c37a86570c361c0c33a825522d90b562218275000e0b541268d0885ab32e4221817504ea022403185850af20acc05c861b0e0619d48f58cdf04aa0b548178a730f4a323265cc1a7033a47143f949b387aa110c03f417584ea001c2e48175136634c43b28ce115a2349c85f843f049a340c29a8a8116c224bc19b825904a2348c8a589f116be0bc461bc59722152b463b28ce11a6217342c085790b960f54282851d16b229fc4968251197209a429a826d1a52266486a82a8936705d413a8089000e018c2e484431a5e09341b9855d1a060be427d8ad1136633848e58259056e34b40d490b095a3001c22185c90aba0dcc2c0857907aa14641848d2282eb09d488282751a4a069c2218175153626cc6818c3707fa34ba0bac275088634940d38089000e018c88180b90c3a1c1431e824d15a205d28fac33505fa28125bac25516e947ce8778d2ca3e309e468451eb800e09328f2c5d90a0a2d7261bc08900c609d460c80b90c3a1c1431e861b0e0618141348ad1186d46ce6968485186542561ea8d191a2630c41ce9095090a18e4845c6b507b5293669290451a6120064d691b31fa11fe6062827d04f207cc13f908a8c1b429c15b8ce084eb001c2e482c30c1a01bc54d8275085e29344d991e51ac203bc06688010a961fe28f2d1bb000e15248e0d0ef21b129361ea8a750abe027a13ac60d000e09d40d391c120da45543f942758c1a2a6c037816f000e17342e4827523ca41b41b982f9062e293407780cd011e06543944a4d8112018c2a68623057602e430f86f50c6610fc52651e584ea183454d806f0586001c66b89b321e647d489d90a8a1e735840778a7521e542a62e48d211a12176407791e699af1104221854d0c462cdc8228548966f10fc6a94623888610fc6c2454d887e344213ac60d1536001c2e4827506e60be466b855f0bf22cdc2a684c10c45335e13a860d000e17241b982f91536110c2fc8b370a9a11043114b3784ea183400385c906e60c5c54d808900c630c453a82bb188a02e484891e50c39153604485c901f2121459b8b390a9a448213ac60d15360224003806304ea157c65680b90c3a1c1435b90a923e60224031860d153609d42af8cad017201bc0038cd722770cd43ca91ea84eb183454d808900c609d42218cad0172187438286b70886183454d844123e109d63068a9b0112001c0318443195a02e430e87050d6e09d4854cd091ac229d485442758112018c05c861d0e0a18f413a8cd78c421ba4361913b19ad47d654d80070b9213042a4cd7d1a32367c7f083350a92362a8f9c61d0e0a1adc3068a9b000e172426091f18112367c68c90732122362a526c9cb1881073e52681ce8c47188c68c4d3b8b9234ea860c485025940c616c80a29a772cdc1f0854716711fce0d381a91ab51836003860d0fe6157c2fc91bb086a29d404f90ef1b151fce30680070b920dbc1c0903121821fcc0778a750abe033467985f901261fe429a8cde8fe71834860855f0bf2001c2e4836f070240c43f98d3b1fc203bc69f80cd01261fe429a8d068fe7430430680070b920dbc1c090310b0215e41ea807f0bf2147428287f323d703bc06642cf859e3462649c0070b920dbc1c0906d1925430630680070b920dbc1c0906d2182067464950c1888618342fc80070b920dbc1c08ce5000e1724306836f07020dd4836808900c60afc05c861b0e06324c32281c8a163) (ReplayFast.packedGroup 6 0xbc078894907aa027c031881d0f261fbc694808b03f243ec686494984fa25aa40dc3d50af2160428e80b71902317c28280b718ca09542e4918b18f617644a447a5816e001c221881b0f4a01bc2568c730122419c0c080cd02022f123d2c35708861e945e9c091000e419c0c080230202001c5e280cc96b32d646204bc58b9a2f123d2d103016e001c2e48c7518be130405b8007049a318c0be808d18ca095406c80630b9206bc63d8bd70f4a40e41368a849037110c00385cd103602448338181004604040668bc581da038c0cc4b7599e631145acc25520a92bee05b80070b9213040d748e5800e035c06c90cb17a520761ce8431011a440c0488007030203c481e80630172186c30e861f0e061c1437a86050bde18cc32b881d11ca2b46616911b02592396048800703020404078903d00c607e400b803b18162fd412a82fd207d20760488007030204046818c092202337a40dc44306ae02dc2e48c6518ea0acc046855d09f631fc81981a1035e3edc62b4623983223946814357816e05f4003855f0c4631b46b08091030200c41ab8535084310846aa435786ae188e2af80070c46206c54d84512222293240dc623016e001c40d881d012a3f842138c730062060240ec81b0abe188c0038451103926ce0488007030203c481e80b702fa018c04684350a6a337c61882fd025618d437486210172035c0688c8d211e2f423f7c0b7035e0244003818101e240f40318d211b3e26cc04591bb0c6a1ba431087ef0171207605b800718e6293403891d89037188c00385c9098215e42af858107aa14744d68623016e001c03185c9035e206c20c8095084e00c41ca83a5203e31c46408c7b21ea0fdc21c85d907ba207435786f50c3e02e406890d51781206e2af8623000e114440d47ef81ae03443f7481b8af216041ea851d016e001c2e48c8118be31ec52680ef0bb21414049881b019911462e68450949b02dc8384623816e05f40038a4d15362bec568862295f703242af8a9b15f603140038181005e091c2c0857907aa144a59bcc3117f2323257dc0b702fa001c6408a7522a5293605b8441018a05f40038a4d0c46297c0c0802f04fa2b462a6853514ea10fc6ba4a5f887e31ca526c00714ea02dc0d7855f135a03140be80070b0a15e4526903d03020c9c01780f104fa25ac06b80d10f261fbc29a8ca1211e2f923c9c5790b020f5428e8d190f2a1e4a526c42f018a02dc0be8c8118be31d48a9808d1526457c13e8c5b178207cc068917092d710bc05b817d00c625ac04580b90c3e1bd431989b30a6a33cc3fc8c449367018c62987f91a0125ae21780c500c6075466f8c31011a0bf405c90c3226524b60d58c53188a211629a8c308ff30bf409547ef995e423c5f947959a42141466f47938b92348466f8c310bb20bf45284741857a337a39bc50118fd114604890670302008c08080cd01c203ac0cc43dfa0ea18121abc0b7000e31b468480912199075605b800718ea433468941af835606bc625903d18f505d66898a93199902de00380b7019e035c06c817503aa2f4c647808f21aa1d5416785f90eca2b446708d27087e09346818535216624ba167c443108a46da0eac175016e035c6494175816e036406b81d502ea0b3c8d48a4d1a590b3e0ba800703aa29d41ab8d611aaa14d44978089016e02c40ba81d506ae358400382cf00de43cc59b80d114ea355484886b90dea1abc06b91c50bda0e746ad8c9700c601d41ed814708fe35621abc175066a001c05b80cf059e1e548d588f3016e01d4532845114f50b3e0ba80b701a207541678bdb1ac2339c86a8d550a6a46e449742d599ce35842c085790a3a354c2828b58859f05d413480b703aa035c2e4833515020b3c1ea8fe105aa411429a85491f6e328216ac175066a075468088f303aa09646d142cf82ea0cd40ea85810af2147453f88f303aa2a042e48a850a8e340405b80d7195e16142bc82371a9a281413ac145064d05d605b80d903aa035c2e4827517a646a46928d311a06023c696908d0bb233840ba893284eb001c05b80d103aa035c8d38bc523a209d40378a9b191a346485485d919ae12c468c85c9028e2ce423f8d1684eb02dc06891d501ae2f140ea91a7000e033c2e48275059e477403891ed0bb2479a167c5810af217241ea85050a3a1fbc8f78b5c84eb07542c085790b9210fc28e8cc90a0a2d7413a85d907fa367213ac45315f5075605b80d9019e001c221855f03aa2f4c692808f066a1e4c0664175816e036485940b7800e09d40ba842f016e0b541ab85f90eca17c421c9127049a438412a82ce86af0b540ba842f04ea001c03985cd0b920dbc1b9837505f20f7c82c835700de0c241c980ed1f6e033439b90bb0e810d5e05b91cb0e6e0d5c8928cf88e6f34a42198d2c87bf001c13790591a2610cc8e58d1885ab05d413a85cd0b920b541ef91bb0be21cdc19a8a81150a152c6cf8fb7071e32bc1bb8a588e6f05d41ef91691fc243621efc2d502ea10bc1ef84ad20b21cdc6a984311aa91cde82c83350e6e106c54043df82ea10bc00385c907be456c332c4c11ab50f7e1ef866505aa09d400385cd0b920cd43fc8fb7071e29641bb91b08ff31fe416a83350cca33e412a88f28ff305d4332912504aa0b5419a88f287bf199416a8175085e10c41ef8175086e10c413a83350ff2)) (q (ReplayFast.packedGroup 6 0x89c5e4462d8dd218b2306c1d5016e05f489f8535228d17f601b8007207a17241b7837321fa0dd417c862f0be30244003818101e240f40ea85f117f206b465445f1984a068c625443d86ae075405680b5006e02dc00380630b92317c6328255087a024c825827d04fe0dbc1b981f3209910f605b81d5015a02d401b80070b9217f46314421889e01fa0eac03703aa10f421085f10beb41643b245f1806e075421e8421000e17241b9831705f20dbc1ba8a9b012a41b42f881810bea11440788449166e0aec2fc45f1800e075401b843d0f4a108221ec0070c1a29d4472442183aa02540038357084206040188427085e1124400843c884307541ab8fe1006e02dc03185810af2317c6398c6504aa0ac42f885f90a3a10e428291770e9641420eac037016e05f400385c908422a6c1b7837306ea0be418b81d50eaa1834048818111ca03c4836855f166e14d42fc41d5806e108400385c906e60c241b78a9b0b9a07543f790670ff220760f083928ff31fbc00380370b920dcc039906d22851fbe05b8a4d18c60abc2af8c6483ab00dc21080070b920dcc184836f00de018c2e687ef0122419c0c080f10bea0e4c0f280cd085e1fe405c808b011a07523fcc037000e17241b982f900c6187c37a8633025600dc00385c906e60c2405b917c8beb0244003818101e200bc01b85c906e60c5c17c836f06ea2a6c037806320da114459b80c1085e022c83580b90bea30923f7c03708421f8e00387a58b920dcc18480b718d1108601b85850af21084306903d11ca1c2638491a507020c8a306c0d901ae00dc05b919718ad108601b80070b0a15e42e4842106de0dcc1ba82f90f4a024481e818121fa0c8c01780f1070209f43068b368f4b00dc00385c906de02dc62f82b122e63192210c7a5085e2f4c21047a5884210f60488007030203c4017903d006e018c2e4836f06e643f413e837505f22cdc04580b90c36187c38186f50c8a18cc0e4812b184910861ab8037016e319463a8c5f084210cc8e58c7a8843095405b8c75011a00dc00380630b9202e4828861f18c61bd432b90f706e50d5e01b80b7000e16142bc85c906de0dcc1c0917b064500de05b8007006e31b404881810062108405b8037230631b40488007030203c4011802f06ae23940be85c9011a10f46738a9b1a12188c29a8d610e6e1e940d6819f2386356a3d2c0630bea02e239bc42f086212b46a9443d816e00dc8c1843d035a067c332d1c51ab510f61ab80371a4a02dc6368091000e06040808c1111ca440430287030c360ac404680630b9202e421784330cc900de1ab80b7000e172401b87371536188c82c87e31fc2025405b8007087a1e94639443d812a001c3f787a5016e001c03185c918ca308484e8c8101b210e405c861f0dea1abc21e91bd072a0e9463883f707b612142608c7a8fdf02dc031903d18ca427464080d9087202e430d87030c0a10f48de83a518e200fc1fb80788e6f00dc05b80070b921cdc3f1d077035d1cde1ab9103006e3f8420c80b70e6e42fc6398cef01b240f45ac473786ae00dc04a80070e6e1e968e781808e6f440c2f88419016e018c6408c6518be43d421c80d904aa10f48de83a518e20fdc8ed85fb001a08ea2f8cfe1016e001c0318449024e46f401883a5203e31c46328c7318be318c01f83f701b2095403d86050e06194c39b90d6806f02dc0be87a5006e2a6c526903d125a1e9401b8a9b149a0244003818101e200bc1ab88e5207a331403185c90be23114689808b0fc602e421791bb0982362a3f1c06f0beb018c30f86f50c6632f409545f18f4a00dc54d8a4d0122001c0c0810101e200bc1ab88e5207a02dc0be881b198a018c2e4808d0be202e42178433086a22ea2f8c0b702fa2a6c03780630c3e1bd431985f10a6a32f489945f18c361c0c3028063183a00ec03b82611b4500de3f187a506ae02dc00385c9135a00dc81e85f1035606bc4c98c408be30d5c3d287e3135a00dc472903d0be22dd485f45f18f4a26b41ab87e3006e024481e88e5000e060401780f112921fbc13487f90be210cc21a85f48ff3459c13f808d0122001c0c080f111ca40f403180b90c36187c38186f50c22181431987f9103a478404c8bcd00ee0a54894481d811a2f123fcc06318661fe467047ef9366463c3f74037816e001c6408a4d18ca31d46398c5f011a10d401b90ef035d00de06c80630172186c38186050cea095406c8093006e00bc13d827f05a100de0388093016e018c7e0807718b600dc01f81fd006a0e8c63847e38f4a0d5c05b817d0fc62a6c526903d11ca24b4662918b103925ae1bb81c8903b29340488007030203c481e83d5013e02dc0be8063103a023405c861f0dea18cc422896b0a6a19a4096496b80c6430468c4845908a314a40ec0631a2631146c5808b090a471a40dcd291a0614d469847e3816e1f8c0d7844115f51f8e1ab87a5135a206c0488007030203c4017903d11ca17244a484c10f4a26b41ab881b012240f44728007030200bc078894907aa027c03187e30172187c37a863315a21e941ab89ad103640f43f18091000e060407885850af20c9c47283d5013e20744b59167178b09fc5e247e38af20f542c0851d011a364c6228d8b21f612143f14bc584aa018c81c496b9a5241f461991b3011a448240ec81b012240f447280070302) (ReplayFast.packedGroup 6 0x17342c28579063e0e2c135407f816e030c03f8c750abe11448af827d1782007c0bac007170e10ac7dc8c7080ff02dc06180070b0215e403f81751742157c2a48d0904fa00cc2f8454982ea157c6b080b71aaa01fc29a80bf0e9510f600381d59742056c69a4175816e030c2c285790abe0754679843d064e311417e854902ea363a2a4cd930b0215e42e48335142228342a38515141507562af807f016e030c2e685850b0215e421e83270a9206dc0ea915f04fa065401985f1000e2e4c2fa8b8283ab02dc2a481b70b0a15e421e83270abe01fc05f80c703aa10342fe865a8ccb14d450e465b8b0a15e419385cd032a196c19a86650a6a21b2332cd0118a60bf4430465b99be30c42fac2fd10c915262c28579087a0c9c2af807f07aa02dc0618581038a152413e80330a9a17c628a8fb48a9b001c2e48b9317062eec5d982fd0be115262a48d2119be30c417e85f4887b157c03f80b7018606cc0e082d5081a43ac21e801f04fa108221ec0bf018e020a210c421084f0cd443444219a4233ac68c42d5800e17345dd8bb3208a2e5c8af819519d505d6689817504f2094c16c904311bd01fe04480b70336032c86d807f013e26b42108d5519ce35846a9886f073a14142138c3b01f20b5429a8d0923a22a4c6608043002e17bc382861d0d5a02e486880d314f10b56065807f05a9109e67380cb00fe35846a985050af2160428e85cd03660b5429a8d0922be065445144218af202dc065807f0b02147406185850b9210846798d9321f6196c065807f1b2643ec2bc85810a3a17240e090a11b15108605b80cb00fe26b42bc85810a3a027c86d80890336030c2c28427064e19940db8795087a09a4549915f04f209f413f81f30a9a1e946778c2d19124754659839d01f2010c0698017084202623d2c2fd188230946148bbf0a0a034c627825306bd153651d854d210e33ba2a6d117147510f62bc85810a3a10f42a68cef19be33f419a8535152d1e562bc85810a3a34046298d8505fa368c2808a3a8ccb16142bc8427064e02dc0e281d904d5109e2bc80b7019601fc2e68585036607042138149063e198e1c6826a8cb70c9c62282fd1416294419a834f1a26321450d454d85fa196c19a8c30887b153419a91ac83ab001c5cb83350cc502de00380b7012609f401281d5170e039c066843d07aa297a21ec1d50abe320462f8c6d0b0a16042bc851d18e6141421e832718420bf451d443d83aa001c5c3814918d1075605b809304fa009433480b704d210f48e88a931982010c67380670abe45a46b08d55011226b4049827d03e6354c1ce850503aa30ec07c81a5002e17bc382861d0d5a02e486880d30cc9075600381d5174110f605b809304fa009421e866981de10fc06641d5816e024c0ea827c887b02dc049827d004a1d5405b809304fa00942af879501ce15e421e8585064e007c2e486690106116453d835916a119a62bc85810a3a19a46808cef19fa13f451d4669947628c488b86691b091e563aa8426887b02dc049827d004a10f43aac0ef0c1b1104066443d8abe02dc049827d03aa109e2bc85810a3a001c2e48b9317762e9c8f28bb28843439430a41d5805e00942c2857902920c7c09c40b7816e075422881a70fe635546848d6121de10f20eac42118da07540d744218fe607568778420816f001c05b855f08a218340ea8427174235546b080e70a6a1d2e0038ba100e2103404190e71149109e2c28579064e172419a842719e631146c982fd142217644c98d8a884f0cd42c28579064e109c54088450a6a1d0617e8d008a931524135904507123532213c33514090756306855f03aa109c6aa41d58af2157c2c0851d0c1a11442c280b7064e0cd40ea8cf3188a364c87d82fd14150756306855f08a245d40ea465b85fa310462988450cb5198e0038b93170646bc5dd460d8abe16142bc80b7064e17246848cdf1862348417e854d132617d22fec04b010517d62e48d190be31764520454d8b0215e4688851d0f2a28ea0bec5850af20c9c0038b93170647d45d040b7816e157c228817d0a9a35546b0853521d622922a6c451066a43ac43441d5866a17240ea8535153a17646a441d58af2160428e8d8503aa367a228d0610cc510f629a82d4806f00dc6b085351699109e16a85351ac1075619a904523a629fa0bec00717422eac30c8bba816f001c5cb81431a26157c690843519be019c0038b9701ce02dc84e85cd191a05f40ea80b901a62f44047804b06af43a405041d58b92130431086e90d86348421a90991a1105f669085810af21534220843f0f2a346428e9114816f02dc15c82b719cd02de3a08d08806f0cd453d40078b92001c01b81d5016e0dbc1b9837505f20c5c0be835720da45042f8844708a10d5e0be80b70bea00da0bec037016e001c2e4837306120dbc54d85cd02fa0d5c1c9908f20fe109c08e90651791109e05b803706ae1d94003817d012201bc83385c906de17341b9830907260794066844f062e075461981ad1a590d5e0be8037016e001c2e48373062e0be41b78375153641b4228860d0be2113c2fc417d806e1f8c05bc037000e172405b8095087a40f40c08031084e111c1b7837321fa0dd417c85f0816f001c21e8091030200bc13e843d0122001c0c0801d005e40f41ab8037016e05f42fe85f910361834847907f023a))) (q (q (ReplayFast.packedGroup 6 0x28c05587ee8147028c19a80ab006e01fc54d80070b9a172c5cc826f02fa23cc52c82c912de2e7415281fb02e105f603f85cd07162a6c0038b990b9a172c0b881fb171e0a94140896e82e3001c05b8ba700de09141869155170605c45d940ab806e01fc2c285790abe028c213814302b60c846a680ab02fa34fa055c07f006e157c54d84270b9a02ac2e584210556012c075808f03c20282210c0eb08420b7a213ca9b04df001c2e48bbb1f6e09ba055c15b015510861c480eb00de16142bc814306420764122824b005630048d5436183660332139c03307a102ae03785850af2406c0a18320814701fc01b800715362e5c0ad8d06806f01fc54d909d006e028c6aa91051a4a325c06d819d000e2e8454d86230b9202dc39b8d5300d20e7405c861f0dea1abc221855d09f6357c1ee83f520463542051c5cd006e0e3c03f8a9b014634a46508aab1a25028e03f80370b9a0e3c055827306c2109c04780ab066a10840748a9b0b9a15c42c085cb1f7213c405184ad83f608aa21ec135021d109e54d842686c303a42e6838f1536188c0378d031a4232341bb8361081a17f42e6819510ed0d8654d8d03191a0ddc06d8435034e4274688806920d10b5605f80c1098109ce03f80370b9a0e3c05581a71536188c84e806f0b9202dc22180e90aba13ec1398361066a0b54210d0e710d10b5607485c905a90d866818c8d0166344468e80db00d20e7405c861b0c3e1c0c37a86750d5e40bc1ee825d07e2153465b4273888603a42e6838f153601bc213808f019a071409b826a81572a6c2f8403780fe2a6c03780070ae216042bc85cb0abe00dc5d08d551a12358429a82731aa6144c6af824709fa007c0fd8fb9198213cc6a884e516dd00de2af807f153601bc00385710b0215e42e580371756344c6c9833504e635d42898d8f048e13f400f81fb1f7233342798d6709ca2a4201bc55f006e01fc03785810af2172405580e704e6144c123801f05ab17d4041427589fa120c4938b430a5a2d12139c0e7081a020c0108fb281572a6c0038bbb0c322e5a01bc07f1536427403780070fe600dc5d08d551a12325c6ad80e70866157c6b08cad0a6a1fd43a58d5321221ae435b86f50e0a1abc30e80b901a62f6c2f6804b0106052c1f88d5908fe34ea01bc07f1536001c01b8bab1b16344c19a855f1b26176454c87a106c234fa01bc7f300fe2a6c84e855f198a0b54073827505be09fc21e84ad006e02ac2108d9f1a3214d419a817d04e60be4186866719ee312a210ca9b095a01bc135830d038a108489d833508aa29ea256cd451a0e41146a6443d886610d46cf4037953633143f9909d006e367c68c8535066a1e6c8378272806f01bc135830d038a108489d8455006d108654d806f0962335c8544275953617341c68275032a108213ac0e700de16042bc804b01060ca42068513049502de22684ac80ff01fc05b823f98d2001c0ad8b8680ff02dc62f806718ea023403f8c6d220631942e6838f18ae068406d8549047e320421a843c847f036c636837718be019c329843118e618f413a82f9047e43ba329c08d01b60684033843c8a9301fc05b8c6d18be440c6328c5701b631d404681a100ce31ec5eb843d8172186c3818675205e09d612b8c7e816f02dc21e827485a3001c0ad8ba084eb02dc03f8d55220a34d46928c9701b6339c1588067000e2e842e48275089e03a433285490d3233040fa90cf0186157427d823b0ca61c0c33a82d104fe0a048f8469980d61532332c5c90beb115c25b454d809e020a2a4c007174201ac1278083009e330213acc97033a001c5d080891ab610cc2218275049a0d860a481c484eb001c5d080e91a4a036c03382b10172187c37a865700d634246af825721ae1aac280804f0a92354a05bc5c90bea3edc05b417d866a199205bc17d0bea01fc2c28579016e09d4135426f800e2e5c8228bb282fb17d403f80070b9a0e2c0be815b175505f603f85cd071617d4137800702fa44743ca87f906ea019c1b0815b000e2ecc2ec85c9126645148974361886a1fe488181a70112056c0038bb32262176405c86210dd21a641b082f9028a15323fcc00702b62e623cac007208d17d63ca807f0bea070432dc5850af20c9c2e6838f04d517d62e6807f071e001c32d85f48fc714d46cf479580fe1e548ba865b8b9a01fc1c7826f0cb6001c2e48bbb17162b1c5d947958b9a0e3c00385f58bea2e6213cc0930b9a172c83d827884df1e540be809304fa09bc01980250b0a16042bc85c9019606cc2ae83270ff206cc0038b930fc62e0a3cac5cb0b9a01fc0be809304f209f40fe82ad04de037c012915084df01fc0be809304fa07f40f98025003e16042bc85c904de02fc065855d10021e540038b931716443c897806706ee3f72400c033004a001c2c0857917321fe67d9851884df172c2e6809304f209f40fe82ad004a09fc1379103034e02243fc865b000e2e4c5c5910f225e019c1bb903a8ff3001c5cc80dd22a11f8e17e8a7321a51e5628c8549881a020a0bec07f0f2a1f8c2a4817c8fdf17340ad838a82fb01fc0be8145016d1f8e05b800702b62e5a051c2a501451e9631080b88f2b173403f838f0bea17c232dc5cd071e17d62c28579016e09ac0a48326884f17340ca84271a0632341bb88768be3001c5cb8b9915562e2a2a4c15b016f) (ReplayFast.packedGroup 6 0x441c5c78253176d02ae2e68195114901fe03f80370b920e041b780c320da467c8a080a3011a17340558a9322be412c13e819504fe007c0948155203a18cc37a863f030205d45e04181811a420a094c007170e2e2c5c78b7b01f2010c069809902e6184405cc7030c7502ae01b85c907020dbc83680ab038617340b081550992064c44f40ab800e09ba03fc0370b920e041b781c3017e467c05182c3011a0d246168c210252312c21982df04fe02ac618807f056e2b0c1388b611502199c335833706f21bd4362869f0cae1aec3838241083e1bcc2cf839f074215b2055c037233e457c2168bbe80ff157c4224037806e01fc05585850af240f419085cd071609ac69a40b7810e03541438043013102ae03f8037000e02ac0ad8bab174202340d890670306423c81e80070b922e645c1913116f62dfc15980650356010405b80990c261c1430e80b908663edc5d940b7800e09fc1419167172d02ae03f803702de001c1ae8a9b0c4602ac8c18ba11aaa325c6928065033e055404680db182203cc0b08d59016e06f46ad8549084d02de01b816f2306325c03f8d2501b635540468007174206bc0cf80651536188c03780910b9a419c0cc80dd01063ee420683f1045a35446a980b90732120c845862481570d7403785cd00fe0e3c01b903d000e02ac5d58d29194231140aa80db06ee05846c480b7037a362c2648481157502de6c4903d188a304c0798007175601940d78ca1228e173483381990392037432480830dea18cc0968481115a362a055c07f06ba2a6c311806f0b9a0e3c01b8421035e05540b080b700ca06ac05580bf037a020c1f8854903022ff46528ca901e612042584181899206ac0c080db06ee11422a4c43323d11146032808d20d106062e48d2b1a5a120455d8a77069e2d02055c03700fe173454d8623084202dc0d58065035e01bc04890670302066407880dd01060fc411680ab08a212c609686350dd21ac47dc840d1936327c1cc83da88a3329424088ad195108b6037842f019902ae01b807f1536188c21080b70356019404680ab00de00dc0d785cd20ce066406e8083012201fc54d8d2b045a206c8c688ad1a5908b60379150816f023403f8a9b0c4617341c78037207a3094619837708a208b42188677016e3102228ca9b00d21ed462080b710891086046903d000e2e648878b83171601940d58377084206f45d9843320d11086003903d1706019404685c90392192c3748621017210bc21984c117650d7603f8037207a05bc00380a306ba460c5d08d5519ce325c692819f035e055404680db0562304407981611ab2108483381bd1ab6456c213c481238d10862b8858308ee35646738007174201ac2e685810af2066406e8083081a357c6a985190a02120c58c435d806e01fc81e865a845b40f46128c33034202aa0b8c0f3025501fe03f806f006e02440b881b1030200bc33f824482e301fc01b81711aaa34d40038ba100de2a6c684816f230605846ac855f047e35846ad8535231905c601b903d0b9a16142bc822d071a05c2116c07f00de00dc0b785810af208b42ff8245049600cc1ae8fb30abe144a1aec07f1536001c5d5826f972e157c29a8bba845b01fc54d806f006e40f417c826f01ce06bc0418155045a451c6898c4518260ae403280f3025618d437486e70abe08fc2068d931b16027c6ba8d8f09fa1df2116c07f04de039c01b81af00de05540b08083153640f42b885810af2172c2af8fb9047e103422b84f10a2608b4210835d084e367c6be8d9d19a636546b684fd090613945a14427a31a17246cd8d790bb212145a3435d86ba15c42e5858109e2109c29a8cdb1b46366c6b9848109ca2cea213c5710b0611dc2e48d210bb22cb2210c5710b0611dc2e48c53108a312c2ec8b3086bb1f8c68c42d180620f42137c2f900fe2a6c0378037207a001c5d58b8b17062e5c04681a100ca0ae42af8bbb086a14d411f8bb30bb20ca48d1827f0aa61b9437686f50d3618cc336887c847f02440de875483ab00c400e8413079d01fe01b807f207a16142bc8327000e07540d8906703c209aa0bec007173901fe01b807f1aaa001c5d080910b9a05f48af827d005e05fc0cc81551a6905f60b7903d0b0a15e419385ff1a1214d42af8d6080ff00dc81e85850af20c9c03f80910b9a05f48af823e82fb00dc81e85850af20c9c2af89ad0b9a05f433141af809a06ba0bec07f01ce15c42c285810af2172c0aa816104de08340d78fb909e216fc198837505b205f20d7c0910b9a2b5a0bec06b02de17fc81e80910b0217242c180831f72103422b83b3096e00d40d780f105a20d746798c4505fa05f21aec2d1108a14d43a0817c85a31e4c688426f80fe05542b885810b96013c7dc84f1045b02442e6822b045a00bc14c8a3c847f09f4017817f03322804135417d8b0215e428c80a3025618cc37a869706ba09b44b489651162259c8e685231b01028e0328067185901fe0b785ff207a024400385c917262eac5c182fd0abe2eec29a8b9704fa00bc80f81bd148217645d9403780fe2a6c01b8c7508a202dc6398431014608fc54d909d18da315c0d080b718e601a463182b918ca02ae06d80b90c361c0c322896a814700dc03f8a9b0abe114201bc0a31a6a028c1688036814700dc05180ab02b6050c2c2857902e30c8413540ab806e)) (q (ReplayFast.packedGroup 6 0x1d7c37b4afb9f5a16e256bc2830132464c3304ad1834a03e40bb4ac7898a117a561c047022918a63148114955715048844a9d80ca471a54cc05d00692a5e26d8a918b66163253cc43909fa0f7253bc0c1048e007c0414a758372041c09c46a19fda1a82539c3591f423e9c2ef4a698e0e0e4a52fc4cd09d12946080817a949b161c27846638cc61b7251ec53f0ba928ee2c78a31868a0f4e2a085d487930f2401083d2943b16042ea4a1b80ae28361d283ca94173fbc2bd8424940b071c2644a01869e0cf24ecc3c108f9272e171835306010e9e2c3842509e201741d383ca936707a41c649ad876a11d24c9c3c11fcd25a62cb85ba92cf1be42dd496589b2135c01a495f8ab622524a4c59b0b76079e8ca837a83af079c0eb80cc925f047c23b492d82b2064a472c2e5067d22ee0fe827a91630234045887c915b110444ac45d019921f6267853c801b019c35990df2092438c006823a90ef023421a860890df023c06f80cc90db00741134861874610247eb484580ae413a40dc059045501ee1ee83df00f519c60db80ed0c1904c603284850ce23f54098461180820194069809902e2426c30848018b2208aa3ffc03f07ee0f741ef80788ff306e4083817a8ddf026437781ca8d570adc0fc86aa8feb015c88447f384a217f23f7c29b0ba9186e2d885e284730ebc1d6858c82eb0bf40ba9057047112be30d84ae8fc70ea41e547b5853a44223d0c55b0bc51e6e0fa8fc1204208e23cac26b05111e4e03681bf01991df61c385d48e97014c884436180da0d823a0c5610ba91cde0e1836a8e17014c827470581c201543824709868a1504155470783861d52382c29922111c0e0e18fca8dfb0e5c1ed46f581fe04e2379c05d07951bc60df806d22a11bbe87c86468ddb112c1f646eb8746112c7eb46e98c560452373c2550dc700e403b46df85ca0ce233cc05b0cf11b6621f8fd68daf0bc4806869f06f10a8621f845e853f0a8414f85d48dab17842ae46d387463f5a366c58f0ba91b2e096909b0c4d1b1e08a86c58c5a005a361c025044d1b0602a904e8d7b15b433e42a78096413a151c2a70ba60a8a35dc5e106e11ae602a80e3209d1ade04c8615224601da357c3a3079d1aae04c919304e11aa60c785d487530ea41d3858c8d4b01dc351d05301651a6e02a82a122111a5e343867c8d2b03b422f43258bfa19647e980b2863b0c742bf83248d1b43741ee468b88761df20d4c1a9215d0d7e033835e8d0b016c7e2467f891246322fdc0690bf519de0cf90ac8ceb022c4af42cf836a0b3a339c069226d19c621990d08cdf021c4ec4171833e05c2334c0710cd119b60cf90408cd7016411345c78b1e171a03dc06300f501de031807680fb018c03e407980c601e211cc067047109c6045827082e702240b94177811205da1eec06907b90266043809887b701a41ed43e380d20f8a1f0c06907c108f6033823c8483019c120423b80ce08ea098c065026104b6032812c825f0194097412b80ca04aa333c6fd0da5199637e868a8cc71bf4365465b8e0e19ba2f9c6f50be518ae37a862a8c131c0c30445eb8e0617aa32bc7030dc5194e35286a28c9f1a9434a464b8d4a1a1231ec6a50ce518ee37786de8c6b1bbc36a46338dde1b322b6c70b0ad9189638586d88c471a6c37646218d361b5a30fc69b0d8d187636286ea88cf1ba4233461b8dd21b0a309c6e90d81180e374864a8bdf1c142f745ff8e0a1aa22fbc7050c9d15b6378856c88cf1af423340178bee005a2f9c5f3002d17be2f780168bd717ac00b426f81ae018c13745fd80ce1ffa059c0f900ca424a04fc0b3013d17a62e486028b8b163c2e244f380e23eca053c08f014d10962c884f2848b01bc1224095812a1092124c06f0491091e0378246849701bc125427d812609f213bc09304ed09ee049827a8bcf17242f445e58b9217922f1c5c90bc5170e2e485e688ef164c23b43e980e20fa209cc06d0271029604780a489e3164427844f98b2213e227ac59109e913de2c884f688fb164c23e44798b2611e223ac59308e911ee2c9847a810701ac04145c18b1e170220cc58f0b8505ee048817a82ff02440bf43eb80e20faa1f6c07107d901fe20c807e8be3001c88f45ed8b563fba2dfc3ab1f9915c60278fbe8aa7001c5dd454d800e2eca2a4c007175d12c60038baa88a3001c5d34427800e2e62210c007172d107e0038b9287df001c5c743a1800e2e2a1cfc00717050dde0038b7a86bb001c5c34357800e2e8219bc007176d09be534807684d71a0c116c6ef0ce1073e06c9100835f0d041524181834e073c0bac1a700ce0bf44e54129898a3f22055c07107dd02860db84c080ff00dc2c2857900fe40f4384407f806e172403f836d233601fc05080370d1a04a40be40a1814202ac01b40a1806e01fc346817d014204a602580370b920dcc061836d205a40c2050c07f0b9a00dc83681950d1a17241b68d0705b221a4136884280ff00dc2c285790b9201fc19181bf06de466c050803700fe05d409480aba0da02aa0bac5790b0a0c8c01b80e7011e012c83685cd06ad04a601b807f1a0e14d42af8fd0814305f403fc2f900fe00dc2e4838106de02fc061906d0b9a04a40ba804b02aa064c0504175806e41b42e685710b0606540b0815508ee2252094c2f900fe00dc1c0906d000e2e4c0558007125e) (q (ReplayFast.packedGroup 6 0x36ba3adc06b19660f4c6db400b80de01ac7068ca500e201ac54e8e45198a0fc46598c710baa021c262806d00d601846ec8def0906067c069875b0abe394c15f84390a0a002a3adc06b00da37642418e25197a334c70b82830eb5334e012827a997b01ac0368dd909060d143924a9d80e201ac72283f31c79002e54e800b00260f8a652c0c9198a01ac0138bad07a636d46528e39237a10ac7244ca580d633141f88bad07a636d40138019079a39346628cd30ba601ac0378e0b175a01c47208501194a3f641a2872d185217b42d98330994b01ac6628cd30ba613146f58bad017a329465e82df19813296037806b1c1601c472080d3010e01b46ea819f004a0ac412b8ca5050609ec70a4ca580c2329481c4cd380d62eb40388e4107e217547268c7107ea38e21e9c0bd00322d841e99080999b01c40358bad174a0fcc5d14cc9849e3062660c07100d63302662c0c9018e433a65ec07100d632f42ea83871983389470f83f91c4532f60358ca9084d32e68858bba996f0a147074cb3804e00642c98591079d32be0358e2d195b05442644ca19926146c0358ca10986056471643e787ce1082654c0c900de01ac01391bd00ff01fc2584ca587ae1d6a3eac3b70fa93286649851b19420fdc03884c319493286649851b09863282652c1591edd32861f88497194205647b44ca1804e00641e54c9b9c5e0fd4713451b993601ac0388dc11d1e03240638e91080a3a3426182fb101a149428d880699370fc406480bd19360ff41fd8e931d2a130c22f4c9f804e006424b83ca993701ac6e2806d1b7236f464d8dbb02be370c24184c50fb9326e0358dc500da071c64bc1650986324e1f88c1c80171ac486f8fd321c6002c0964c8f89aa1092625cc4b1c19323643b860485ef403417b451b986212fa28bc51b0af6145a644cc89080a0fec7b84c899eda0ff47bb4c85990a100c1fb8f70990b3d9c1fe8f6a98ff01c40378f2304b23dc251ec591147931ee2cb85da98e3009c00c853f079930c62d78c3098db0d3c8084c698192009c8de4c65818e0dfc1b84c5ba1fe1be203dc015000a01ea62bc53f09e117fe2ff860698a70d0416c8392865716b419585c0989f08ac616c5430ba91b5e17186d6977f16ac61447ff872e1ffa3d6c07100de01ac70386bd9de6096c78c44198d7a0bc217dc2fb185a10623c1c24f04a2388a3b7cbbf05e1106620c8fee8e6b01c40358e4f0a0a390220cc0c9018e314a17dc419065e30b43c1806f1e7601b475e82fb0ede1064063832d189e1cd417e87ad1efd313e12c8f988f0730b417d878300da01c475c806f1d421dbc760850104b217b43a447e78f0a201c11b87428f071064197806f00e20bec2418f37185a1dbc20c80c7065a1e0c39a82fd1ef61eb660283708f0701bc0388f3704b23e523b7c07100da01ac7258dd70906390a17dc419018e315c62d82fb065e0cb41b88c4f0f050bee616841918ae316c17d832b0e7e1e0c11b85ed0fc10bee0368c570fce106406387ad05f60cb41b8878306a63aca17dc7ad0832315c62d832d0e7e1e0c3b7825504a20bf417d86d698b71f9c063806f065e0cb43d683710f060d4c7984c57985a301220ccc2d083201b4038806f1eea3dbc7578f2909063fbc2d585ad0fc21e0c11b873e88330324063841918a716a425f4c4f80da01ac6eb82fd1c6130b661680c718a60cbc196874306e21e14407806b0f621dcc1a98c4e98a7031c61680c9097e314c2e085ab0fba315c1ec880698af127425287ba98a701c47b74c4f85c6168c800870d0e1e403433282f105fe09441298e329897093c7124c4584ae37ca620c3491fe530ee6f082571bc530ce12c82611dad30b62d485c1094a16a4038806f065a1d0c6198c2d100e1f743e0807100de14a41ec8f3898671d0c6188807046e1e12618c07100de30b62ab851a985301c40378c2589aa1462610c07100d638a412a8f50983b032405e845e972f17445cb4c1985620d7a2fdc5fb0475304e1cb83f307b52b5e0fa82bf04751b560108027005a00cc7cf84788c873b8412a8edc8c83030436a46178b62179219ac2050489000e19a82830c2e05dc001801115ad185e32186412342185c33a800501312b5e1578ad684830adc1204c11821604e2605c0dd010530261a28ad595aa0652312c6250cf930162d48fee97fb155c2d785e297f316642db4bf588d20f325f9c4cf09cd2fbe2d883650b852fae1db852b09cd1d2e3a58192941b135427843c5884a13c402e8a0c877b0ef41e2803485a300741684be59c063c841fb8f2297c308dc7954bdb869217a62d785e897af085c2764bd38b5217025e8c5ab0b812f3625184189793023c00d8093005608ac1554bc5892611d25e0c4e9177f18cc3414b938682023c04982d917252eee17182f2976f023c048811f032d2e861a1808f01222e825d9c3591f552ebe37c8baba01a45aa5d3c4cf09d12e765ce8728974307a40ca4b9d8686023c04881e103292e6600d802b044d2e5e40082aa97271504154433f84da0cfc29c8b8f8c761a4a5c5c2ab170f006c015822a970707841c64b7f8406091a5bdc40304be13944874b758412082c2c64b6f83f6091a5b0d081068a413a5acc06703ea17aa1f0c50507c12d1e04684330c112d161308f2a968703841489108966f167c2ee4b3181d62c660da80cc8ebf) (ReplayFast.packedGroup 6 0x73c3028ac7192e3e5264dc0d9019202f4038806f00c23cd47c582b1039e18145638f8f192f06b45a34c1980e201b475b84051d751fbe14380988e37057c14e4629853a003c03883f10a361c6a1e9c7ef07a618a23f7c3f10a360fc40388c710e3518a6038806b08a204441f880270032057c38d874107960f3423b8587084a0a5c36143d387e201c46598d7f0806358a14ec00f001601c41e98ee318323b7c3148c97053a01c464e806b08a21fba64bc0bd00324422314c07100da3a5c079806f1db600ec72c80d1192e185404c827f0d863b543148fc0992f01c472c80d100de3b6c01d912300ee09647754c1980160f4c007807100da3a5c079806f1db630640e74c7f81e6067c374c1cb0dd2192260cc03b0c511d6e005811100da01ac0b143d387a6067c036807103463ae4005806b0222325a1e9c3f1019202f41e9845e8e7f094477f43d3801e1cfc324875b224601c4035845100de306467683d29833035c038806b08a23f041e987ad80e200640128801198d1d6e005811100da01ac3ad819902ca125c390475b801e002c06b803b0c92448c03b864721f201c403584510ba6174460c809904fe31fc64286c30eb61eb47e08efe8d8700643614c85817a1df416f4c1980e201bc73182591ced1cfe007869b81ae072a007c07100d61144005806d174a38a46e980f3001e1a6c6f3819f025a431c3248c1901a61cfa60cc06b00e201b46e9879b833e072a39fc3d31b611b2e04581f90bdd1a6e038806b0d36057c720469b80d601c403684890222031c01186cb1b621a6c6ef817b030a059234dc06b00e21b2c6d880bd0032413c035807100da374c07981a5025a18c481a86cb1b6212240888115008a37dc0b280bd0d3601ac0388ba508a21aa2365c06b00e201b46e980f30d76377c0d286cb0082045231fc62b0c7d003e649806b00e22e94228800b02220fc406480270032003c24b83cb07a638d46d891bd085638fa007c00f002b01ac0368164801f01ac038806d1ba613142638e4309023902006c50104ae0ac406d800d07c6003c00a8c1880171e6c39f807100d6002c64d8e2880171e6c005807100d632140ac8dc099430ac46504cad8a7e1f52642c73f0f3632140054ca580da01ac1cf84850fb1328615b8e0e991301b40358dd107ea3762642cc8900d60fd46424c8980d605646e34c8582b236fa610d1c900ed1e6e6448403184232143cd80711d21321639f807119093226610873f001601c47b381591d11187e29f8a0c895712ac30f863898430ff41fb873f001601c464281591d153076036806b034606b46e447ef817a1df43f782de8fc30614827479b82b2002a3a6c26d1f391cfe005873587e2327c64946bb818e008c80f451b898e3072005c00b095201b435d879b19261d341fd851b195a39ea28dc00b0e9a121428d86bb0f36324c1fd87e10e6a1cfc74247e1895201bc6568e808e9b002c3cd8c93095201c4037874d195a39fa3a6c00b0f36324c254807100da1d346568e788e9b002c28d879b192612a4038874d195a3a0a3a6c6bb04aa002c3cd8c9309521d343f04a9d8b72403c17947e180e232b4746479b8d7601c428d800b00de01b43cd8f6d1d5a3c9c7a984850e7f095439f479b80e2002c037806d07f63aac7918c210e9b120439f46bb80e201ac3a68c9300161aec39ac4a919591aee038806b0e69146e038806b0a361aec39acdc11b860fe46e346bb8a361aec1fe83fb1d251aee0388e8d080a3a4228dc00b00e2146c35d8c888a3712a4038806d00d61e6c0a884c90abe146c03780710a2e01b40358a9d1baa382c39a84850fc12a7623f87dc8f3701c4035874d9c5238ac1fc8e2e8e371c6c7c184051f091c6e20084031f211aee25483f102a2132460e451b9c82374c24087dc8017146c6498ca100161aec38d83f107ee0fec3a683fd000e3e1c63885d5153a01bc012879b1e223bb479e803d04a2035c03b86052112157c7cd850515ad31960fc835e8e37146c6498ca100161aec1fd871b153a0ff4063807100de01b46448eed1e7a3afc7ae80d7033e19b412a82b120aa0be47c0837f06d52a7626281511ee91c6e1f883f707f61c6c3a6ccb31ad11c6e1fd83fd07ee001c1f885d518e23e1a35dc51b19263284005874d000e0fc4063807100de01b4262871b1eda3adc79a8ee91aee035c0cf8f91080609647c18c710baa2a747ac82b10cda415417c8f7906fe1aec2b14a9d80e200943cd8f0d007a01c40378f3504b201dc30290890abe3e4c27f8ad68f370a5c335471b9926146c650874d098a01b4035816b001610142008c930a3632843a684c5000e0fc4038802700323bac7c28d7f0f3631c42ea83cb023e1c6c54e8f7c8e3701b40388ebb00de3ce417e871a953b0dfc6328c0506611e6e03680711d76035c0378f3905f219b47ad82f900e235fc0378f39000e02f419482df0abe1d0414b8f971e1e0afc3afc2510f351d6e16182550f591d360388cad1edd1cb63af869c8017146c6498ca1195e01b403584c502d6324c28d8ca1195e0fc4038806f00d6009c00c8ca500160fe41ff8e071c6a0f2c1e68c710e9a157c28b8e4709fe047c396474d998a01ac0388ba50baa01bc7038cc104ae1d34012866b068a1c623a6c42514161d3426a85250e91002e65283f1198a01c4035800b0eb633341e98db107e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x87410c88be9a5316cc26e858c8a3b161c2be851c91f714ac47d4d278b2e349a45ec21d1179349e2cd8b388a3b090c28e4d259f5a16da691c3b715f52cee2458b3a9a43085449a49e78916279a68ec49b08ed005606d80149a2f017402c847a8c0318042dc46d786a61b5a57dcafb17e522d610e82191169344e30e86b29a2307840cc45db8a8e167c2ed496785c644644b34d0d842e3eba684c52d1255341e2d590169a0713342cc915c98b70b8c2d2856c92c7316c7d0495d92ba258a680c5a90bc533f61618562893f127c7f74cd78b32335a053c055014d33e617182f099ef083c6474cf381de0b7a677c1ed099133ae16182a499cf0a9435c82a899c3093c1bc4cdfa01e16da66dc34906f1335e28f85b8966f16c42e148d991ae236c46c8547166d316e1718c5a927f14c4292893e85ef0bdc2dd49ad891226b259fc48b167d079e1a581e699a7002c3e64ccd80161f2a3d3c00b0f4d33261a981e68f93002c3e44cc581d2020a660c11105e50bd617182f4997b168c1a985dc996716742dc4caf83a60332656c4d30b32446464b4207840e1b7a654c34f0d3a32967f886de986f30dc8b743b187620e94278420b841607f42124c6398c61c3a64fcff90bb9326e62d85bc992f1be42dc4c938b56144a644c67d05e10bde17b86f8990b0174115437d97761a841be4c818ade175263ac5fb02d531ce16b82ac91cb2394103916a83cf079c7d04c69844a13da631d1850d391dae005876a98bf165c7d7471d80161c723ddc00b0f7530ce2d485c2984306c40f84a899512151c5474c1998f217724dac5970b3a26d2605c3311a812f8606b8c2080070acc0014a738b4629ca3f7c0db0fdd2e5e2e78b968c8730cc3214b618a4e2f82098c1ad026105d615e81748d8703ac3614629811e18a2555c0e315550f8621c83e0958f010404c4675857219d2167c0ed059d19ce15d86728cdf00e433743d7837a0f5a0bdc1bd02f529460df91be930b0d4c80047b581c62d82392c0e30f6905c6032817081c303844c241278112023463a8fe118e6022c6318a9b18be049c64085810af21c923eac17f0062419c06591bd037600da3adc0c700d601c422880c90b923294260854c8e7f06f408647358096302a03dc50500f51cbe044808b11c91c96282851d0fe11c8622588608e37047c23d471586ca185a37ac523042e297a377c6c90cbd1b2e017801d04551b0e1c481f08d7b162428c45fb8dea05b2052c0e3014901ee03d85fa848307e412046bb80b2049235bc5b309aa144a28dc0390a3518a603580dd1f950a9e06e82a68c3706f4528456189ba00d228dc0d10d6d0436086901e897b1af412a873e89570dbc30d836a87af111c25e435f86be0f5c41e8219108d0f5e10a821710b50d7e4118833043a209218dc54105bd08be28b8513063604e2007c1fb049100360108fd68017002c006800f00da08bc1fd83fd1d7d08be036806b1baa0fe46ec400b99260034117800f00160fc41af83f707fa12ac2e983d6895712ac036806b073e17546388eb4895701b46598c3c87af0ff426184c700da0f5c25581a31d8112ae0368e9887af0ff4263806d1d320fdc1f883d7017a01b400c8b61193e39521ebc0d70ba200ec036806b073e01bc0e586ef0c9209fc8918077190a1b0c1eb825504b63a6a1ebc3f707e201b464f8ea286bf01b4035800d073e003c5c083d70baa146c2b08da500da01ac00684c70986375c60e8dc9001601040698dd906be09fc377435f80d60034036806f1b9a003c28084370d86372c12981f5002a0d7c6e782bf0abe376a1ebc3f118e2322214dc5db1f4e16ea00ac1f51991003600a873518d2003c00a84ab0c520a6c117815f001603cc037806b00c200940068de91c1238dc710819f072e011c06d82b107ae43e42f786cb03ea384c6fc827b04fe0a5404c8db2801b08bc00a800b017a00640068b6102be0fc406480bd08be125c35d811103221c82006c00f045e0054255829b07e2032405e845f0e2a057c03584c3092e00340cf81ad1bd9003638d85d5086201bc0358cad1c0a379470e8e3b1c7a1214006471b80d616443ea8ba28e33164c2c784a68e2b031c8a480368c530fc406480bd08be125c38a45618112021c04580c700d6008c012851b1b4e36ac13d834502f5146e05e801916c10f5e31890bd07ae04b214dc4ab002a08bc007800b00d60fc4314856102be146c65480c9017a1d0414d84a308bd0a6e654806b0c521df4642806b04fe0d1414d833105f2184438c872f0a6236da314cbb507ea2e8a28dc06b1bca0fd46f744ab802a1cd4255800f07fa0fdc00a822f02be3b9a255c00f07fa0fdc005801507e2032405e845f01ae009c00c84c3092e0f2c0cf80f320be073c7c4401580160444036806b02ca002c64984c5001e0054079851b035a10dc24284ab039d146e00783fd07f63e6200ac00b0c52003c24180150a36324a00ac111002918a6005811100da01ac0b2800f07e2032405e845f00d6131472584850a37078c39243d38a921752117c75b07e2032405e822f00d6002c088829d80da05a20e7c1ad090a04b2007c00f053a0fc428d400f801601b4007806b022205a2007c29d001e002c03883d30e36073c7ac84051eb5073e38d8629053a002c0078c1901b20fc406480bd00e201bc0308fbd1936101479c8f8d0562) (ReplayFast.packedGroup 6 0xa0c21041f98686027c29f859103f2175433582d920fd19ae0f08343032a066471c866a83ff16240ff8da4870706440b281b9203d0e06017886c83f30d0c04f853f0b2217542c084f703c207363ad81950332024471c8101107e016c01b83a5006906a6540854714fd0386079812c81470b64156409f83f2164429f8343035217540e69073006e1cd404f838302f9027e0fc85910a7e0d0c2ea80370b0213dc02b809f18a60384884409f83f2164429f83430baa1cd4258808d006e160427b83bf07de323c1ba8381084e443c1f3827f054a268c1348b7f1c72453420f914101460fac158809f217107360fc85910a7e0d0c0d485d5143607a40e68e3f01c238f271fc1f90b2214fc1a185d50b0215e42c1838113fe047c29f847b077e35442b184550ab938f602a8c532211286e0fc85910a7e0d0c0d485d50e6a05f40e6838107063fec02a853f1c72089c04d8da2839b164429f83430baa41cc01b41a983f206a40e649a385b224ee13e82a486bb268c49d821513f1073629f834306ea1cd42c885d50b0205f427b8a1b006e0e041c184270742443c71e819306ba04fc0ce839f01f20734323908502e50f9e82583e69c7b286c01b8fe320b506a60fc83430e6a14fc2c885d5035216042784e3b8a6a09c20d4c1a91c4938e6019802f203e416c0658e37a37a00da71acf9f0e3538ce4f9899d1506081c5af4a11a2d62842340c68105e138b62a387c69c0b078c26449999336151c4cc4b778d3a1c0432983790dee3e9458a82811952236252ac31f029a0c9a4e5c32706611d9608b810e8cdb3bb47268f5d1d7e19b479e46a196ee26ba32ac5a31395154e54f834b14a907e6719805503f24202167c34f06f50a5658a86a122d507e6167861f0e6a14fc2c8827f068a38b42ea858109ee025414a82991c0a12c401b8421084e154c1b68765055e0fac29a82f9083e11440fc86730caa09c2719c2cf1ae538c65b783268d2f33e434b89ca9c5b14fc26b82cf09e137de46188b69be7149c2988aa8943f149c4c342cf80ae1cd4047853f0b2237cc6478a1f1c4a0d1404d8223053e06a43ad8c01077e00d406681d7023637da0d4ca1b00ae023c29f859101360a5414c829f07963f8c2b1875b096200dc210905b084e0e8c04686f10e060b3c1ae910f055e11441cf854d074210c40d4420784da081a50fce251be614fc647809b0446287c2ac845e9c5716cc709858c943f117c21f85170d6e0912507ca0f143d38a6298852714cd23b601d807891bf085447248dd91da237446f4e27842a45aa1b7c0bf06dd2dde5bb826d153d230e71385310a4a230a4c4c9891c4f26a429488c69c270bac7094dd780de375a702ce050ba937ce6f98e2580ae4202711c1c102d53876060855c9c330b946564df39f7a37ca709c2ed0069381e220845e9be737cc14c83450a7e16447034e0f9eae38cc12a8f329bb337642428e4491db0d4c1ac88ec9c13002c39d4e078baa158c702cff7006d368e22f84430ac529862cb8da28537165c14d4a1f94c20d6450f4df98a4e1f1a6fbc179032531e61e584d70849177e1a785df18f20cf2544ca89151537ce1a28a1d8a7e164450e84249bdb38bc7aa82551e55074e29288cc832f06640cb81d3203d37ae09b81649bd30d3c19c42ef85de0ea2507c353069e283a657c103020a16320efc1df195d379e63d8f1704b23862103d16b069e081a6f2c2e505c6281a508ccf91421378e3a18527100d37865d7869c9b6736cc65e4ddf901a1d0c3c28b61100d376e11b8fe496d324ec11b8b689baf01b4063836f063930260eb80cd0136302263dc25704c2380a631cc6318f50b5e1a2809b05ae0aa26eac019004e01ac03883d1082d10662ce8418955b2a842458aac96272c4c2458adc9ba329d40b24beb899e2faa69fc21d1a7d37362be892e9b97128c7f74dc9894617b231ec63d0519127e2d5849e9b8f0edc2978bd69b8b12cc2f34dc3894630126aac95f0bc534367f583928acf159c274456189b615824d6c3b51aa913ae2678d0c8833087420c8461043a167417182f10d06192c319870109d626b42dd4d0d8a5a34326e0c55717fa1c1c2b14dbf8a3e14b449b49678b3a259a6dec5b71f5a2e9a20cc2e3083136ae6198dab097122f610c88bc9b7705bc0c94db98b5640226dac9851b673fe467c4db1823e127423b46ef899e14e231ec63d0d9d099e37782669b5f08dc2844dab9fe6113c6194da7893a30126d2c4f100ba089a252c4a51809368e7d485ba9b3f032c22f4c418a8a31026ced0350d59366e2528d2e9b2b12a417d4d93884a13c46c7c05d204a0f2a6c5c59f15dd3626017803308d924b60af892c9b0307ec28c4d7d818212fa64dc215193535e629f8c8e9aeb05bc0c84d738a7e13e267bc53f19ed35b600f803307952a462c884d51521359e6b385250a4e24226b3cae30a6224726b0c59d0b3228aa595c2e30b3a0bfa58ac2c906f12b7e58a8b2b09162b7a6afcfd70a2d112622384491a01356e048808f032d356615e875e9a23047c24d847c9983047c688456b88c215ac66046cd8a7e1b326aac46108e9354e1218d518a3214542268fd69983330423d4d4d9f9e089a6a4c21519f1351626a84f49a7f1a743b7cfaf0df215a487f45678ace1dba69dc3490c0134d608f847c9a631274697c32f1f8534b6041816a9a57)) (q (ReplayFast.packedGroup 6 0xec07a80d702e60a5403c47b1835a120407047a5886e304a306c0e900d6070c306479788620e741ed4785880e1baa3b9c0f5033a05ca3b0c1a30d351d0e083817a8e57105407487178986381a284c11f1a39141e172833a8a070ba417f44af81ae07248958078885b0f0462b42fb9e460b362428f28846b4034172856b0ad901863a18061101a402c030880d00161f047fe82350f621e14030880d0fba0bec063807100de01b42d485ab101e0dc43f383531e5e121474f423580c220340058d9b0f810326377820f04d20a92030c97b100e16646f18c9712f6201c3ad8019004a1b6c03080c90a820b641a085db0a8a2024269853904d20a941548801053d032603086c912f6201c3ad87610dea200c2c8853f1fd21caa030c6db12f6378c40380bd00e201bc00c87b100c20b7c3b082c92212260478e8f5b1ce21514281842d101101864bd8de3100e16642dc87010ca61bfc31a87b10192175c806871700e201bc036806b00c215044cc85451012134c28485070fce08d42d887970ee60c9c1a485e106f20dec1668255038e394460e8dd9086e12bc3d247738b121dcc8b5820f0432109440149998a8225ec6f188070b3216d42dc87010ca61ec40378563058626641988dde9333336c30b45db8a820b642b140c992f6378c40385990b721bdc7d2880f019201c403687dd101215742a385db1d8612147cb497b801626643e0897b0fa52666038806f0a2e30c42a2880f1f560d244cc878517661e5a4ccc07100de01b44c4c5b3039a1624193498180e201bc7af8f5b0a0a3c724bdc52d100625c629f8961878228324aec511048d1fbe02087ee8cff071c33f494d8b9228f2314c1c30c5123660698ac68aa7150c2a9468b8b5a0cb45e645f99b0a17e47f080368cb30b04345423b833e0382002c6590c1601dc002823a918f14fc6e085e89187016c1e5483f81da45423e4c49708ed1e562ad80cc8e1f12cc3d046e986ce0332350c1ef071d199e24b8cee8cb7026c639462580ae016c0c840dd81ba442206ac4d7077e13c2001c0d50005143e63c84f8870741b401b42cf8b1215ec1904295a10a181a111c50f0b1907e61a181e9033107362d9851880570a5401581cd0c3d027e235901e8057027c0fc802b068a0a54312865b059e088c1128bb70706375c71a465b823e06640af847c870707e41c1802b013e0d1431282cf04460a545db82251c69189614a81cd80560d1404f853f0b220efc2ea81cd2302025401b455389b2088c212438399a633340058e091bf20e0a105c20b04f914de176901e87a7154c56c429580560d1404f853f0b220a540f185d50332065456a811720b6032c1aad111006d0a5604f802b068a0a54111853f0b22129c56f8355055215c41e9435595260d5214ac53f05560a5421243ef89b229fa1c1c00b107e38b43e4435584fa0aa2167c53f055613dc14ac4d904f90a3613e82aa8353047c0f184970992064439f8476805706a430f828d077e14fc647805d09aa00ac11381fb091237346a8428d9b3e06a2144c34f193e45aa0d4c1f903520a541aa41a9943e078c01581a9013e122469a84892046047c23b846b070506a6592853f03f200ac2448a1f051a0b3c0d4896108aa38141a784a920221c4c3298379058615742b1420784da0a220d4c69d0e02194c10381c7099212a43968c63069e06a2167c8c312de1a741a787010e5a194c2548a0506f50a364bd88ff138e08546f9869d0df22eac52c4207859e270c479402b83f20a3426a861f0a7e323c6c783bf00ba089c0fd80250056081c6a885b30b2a083c22a8d5f0a8a075c1f783550b761be44fa900d14210fbe1f78e3315890fbe14d84a905ef125c264428d851a07e417b835595b226bc4a68a03153e1a8416482150f2a389a17bc99f13ea2a141728b5d15fe24cc2928c9a851b07e41468295852a199a173c26d1c4e189429c4295958a2a0c1a78931052a27ca146c1f90a7e027c1f789690e02194c387853712d21c0432986f9201a196c2cb88f305922c544e18355137a085417b82f1051a0b9c06980410dd11c3e4b486f9201a296447f8e27138d0fbe4b487010ca61be434788c312f60fbc4b74377884e04741bb4537869e29848c4837887df0d3c1678a61038e0fbc4ae89f087df30dc17281111aea0fba216c42d0a6d0a5610a829486bb0a041bc420796a207e429f8207191e083c1ae8e3315990d764b486f90e0240343298abd06ba29ec1a7916b162a234a1aec9690df240344b8916b12b1081e0fc870f0cce2b341ae82068e1f07e44b487010ca61bdc7d286f90d1e403455e870f118e25841a78b1506f223644bbd16b05021b7a4b0ce2911e5231e4b487010ca61bdc7d286f9201a29ec1a78a89162a45ac46c470f92e20d3c4cc8a608ccf26244bb898112c2231c4d489ab069e167c26985470bba1c343878713201a199c329916b19c21422103ca8d13f2081c5b64da5869e2c525bbce5b1e020a0c77d4a7f8a7e109250fcda50a7e29fa461c8c3143e37da143c2871e8239bc1428f02850f2ddc14082871cd52dde72e82831df92a265308b7715110fbe1a7833a87cf109c01b83e707dd36960fc8cf29b3f14fc30f8d8f191d2c0e05f8d9e94ff368c70e856294370174278486d9606149c486483f99a61e9c666800b1f560d4c3bf466b81820b7a08ed04b023a) (ReplayFast.packedGroup 6 0xfdc2018d971afe2c6c17c8ce1029a05640af8cd3183632ac07981710c223f4c5f682910532346c66a8fe1011607dc3e08d8c99c3173c2018d4696e710fc09b8fd7005a19a22e7c3f10ae615bc2bb85d105b215045b98bb51636157c2e78735196e144c1558d7f16fe0fcc6cb816102960c8a5b9c58f05b20fd45b983311a7232dc5cd4b7387fe0fd41f885730ade15dc2e8854116e62e946bb855f02c2173c39a814b0a260c8c5bf82aa96e70fc465b855f16e62de42df842b17512dce5dc85910b1e0a4414c8b95171a13947f08ba90a6a25042988b729637163c58d4b97806600845cb46d381961b4a66dc5910b260f2461e4c999fa6182c20283f10b1e164c13f8ce119b60a6464d8cc31ad200f412f8077094e035c0ed8c9899c318c487c80d11421336e2c8859307922f72669cb810806313265bc3f105b6047264fc0210db1326e02b86ae992f16442c983c898f3004c1ed4c3b98763c2479582511c5d30ee61d825904a637d261dcef104be380a130c1db0991025e04b82611b5a095c6d4426184b2098472f40979ce2025c6db4c1d9bce37b2321c643187637ba5d5c1ff0451281e4a28521122921261a78353140d0976424825d183a2eaa63ac4e515c1232e46588b512050976424825d04be094c7004c738b42362a638c32d063931a602880829897101c2784bb38fa22ecc08f872897672ecc39481e30fd52ece047809117652f167d08ff11f3929361e08a4d1789124e24989d88e13023c0498708988b023c014801b012204940a88194986f091428a4c1d84b2098412f8eee9827157c7964c11852e175216fc0bb173a0b7a5e6c53f0ac52ede26a85ab0a321bec6474bb383221ca235ec57f0d792eae6228df096ef16ac2618fee939734945f946c38a5a253a1c4c543078e31a2075c5d10d8603ac6ad856f0aee163c59883892356272a11ec1f504a208f25b6c58f0b262b7a5acc59d221633e258dc3311a8d2b6646989f7042e256256bcd2b1a4226822b4c56905e12b5652c8ad70b22163c2c98b1b162e2b542b24ad78b26276a56ac5910b26245c58b821913b5173e2c8804f045607f411485d10b9e1cd42b882a8959b41d435f4ac78b22164c59389190432277a1efc3df0f2d2a7e0f484c89527163c2c98ae6951b076c0e184c88fa7164c3e980cc8d5f16442c986ae9457164c5154a898b22164c4484a598b1e164c52c8b1a950b103439a4a598b22164c58b852d122d287e24184811af528362d98326940b08646f049f98b4a36ba323c53f0c8e158a4e1cf2b1d620bf47b249af86963e741bc826919d50ab604d82ac9357164c7d8497b842e2e9a4b9c21d0ac9253e10c85649167150c2124503846e140a424c849189637f2424c84904aa094478248499dee096c78e481b80c6206a421c5cd0b960a941f3481b80ca01a46e9480f84ba093c70646e783f6206a326c5971a7d07ae3f383650c2e0e440f587948c8f34043838ff281bb012c06e44bd92e6253c10c88b2883b016c23a441b86b20ba419c43e39ec2140478f407b887201ea169c43f07d90ac67ce834b200507461db84e6830303b4264411d8db20084041409784aa3992021c03d00f100164d581c7101e408c04b8fbd13f228144bd84bd000a00dc213907f023900164d7897b0b2617547ec81c701a6408c40789ab06ea0744324864721f23ef44fc8a05141a11cc26486452246186c02184bd08e2193485b860314b21b9c1f1884903020b4c4e18a1f0562095400243e39086071c1c88473065e025c1438b7721be229443488a704da107420d848b07c63be252cc37f02d51b9e27d90f901a6071c1ba8391061e060416989c30dce287e70a8e1107f2385a4e1c9c31bfd06060c08f191e3a0ff4700430f8496091c1878204935f25ec2c98fd9209512f62398593135e152422883f9066d010e021809904fe0a1425e904b084226be3be816a897b010c04c827f016e021c50f84bd135e37747108e1f04ee03e41ce8b591c0112f6142827f041e025c25e8277050e0fec79f497b88ae071c4bd880e943f3a9c6e783fb1d4925ee23984c90ba6164c22085cb0e820e3c0e18c7100b614fc1e6802d12f61302508c03901312836407847308e224ba502c4572339280e07c812c93f3115c407811f110505ce07c81728303034c4fc803900ee09647078ea903023b324fcce1b1bba06046e749c3807201dc130809905063c5225ec043130201dc7e084bd07f63c6a4d5c1c7101e408c09f8473099226ac1c881c100da11045ce8fea935711cc5ce89aa935f010c05b8cb7013126ae26481c100da11040668c7506ca0b524d4c343032912be0cf84ae870f0e1c3a0499f89061232169c283055e0b4a4ccc40723390f761ce843107b9260601c807892f71d0422a845d0dd20e3a407c1c72046203624b816d0992059423b83290382304219dc2e90675202618b830d07211dbe04580891cad0bbe019803105dd1116027822b044e150c2784203840609121d5c445075602aa32ec0ef0c431034041453389fe2b5c32e86210a65159e6898550860701940338302835f15040d745658ede15942b3476f8ede16e2403c05d1aa2200e12182268fcf07641b183908e2318d4388421b843645aa064c4cf0c6618ec06484e88fbb0d0484f46978b461a5a3e0c3990092005a1c2c1b5070900260318008852b))) (q (q (ReplayFast.packedGroup 6 0x2b20d8c299052232d404781b0804f0a641488cb5011e02d416d80af0162157c2e78cd9004e02b40d8c071087e19a47f08b310362332c65f861918b102b6661855f19b233542b9856f198e144c1cb8a7909fa02b4359806f0c3a19c42aa85e319a217641c28cbe804f023c2c8859300ae413c1e483d108a6009c0ef40b585b202d406b80d11906441c5e1427380ba0f4212cc05b0249045e1d283d0816b01ec2e7855f0ae615bc16c827f016a1454289806f087e00a408b840b04b2330c883866f17b909660cd8063007e09641488299196a336415d8fe11996323403c425980e609640fd86fb100201646f5425984fe19bc5e34117887e16447eb85bf006600841158cc31996045c148842b178d045e66c8593196a3f84665853515c902d62e7855f00c616442c780b500de2dbc1238b7f19aa336401981f3196a09641f58cc709fa045a12cc55f19b20aec045827f08a602540148ccb033614d421a9138816b01ec2e7855f05b202b4883828f172e096405a80250032200212cc3eb03aa35bc58d8da119f6346c6bf82f9072e10e433985050d1907562c8858f0f82045e58889110a5a2c2205ac55f0b9e01ec056828f05b2441c5cb8453237a00a40cd80b51ade2fb42158d8c816b02d46b88bf10856364205ac117016a09646748bcb085633c208bc06309fe2f2c66e8cf113020aec64640b58b262472056c59319aa336465884ff04b2247203dc5cf0abe16442b9856f0b260f242038513015a091c6428cd519b2331c65882bf04b201ea056c5910b26007c13940298b22174416d854123ae478c0478b8a804716442c782db05b2007436581d5015a03fc08080230662054408b82f90052309c62c8c830166035c7e9860b0b9e26048278bc6805316442c982d103aa00f416c858f00460cc417c80ad022e054408080ff003a0b6c0ba80b50052097c6b7417581ae03448278bc2816b0b642c7802306620be4056810101fe07540ba80b50caf115c56345eb84be139448d40b58b222dec05a417585b2163c011833105f202b40ac810101fe075463b85cf188e1a8c02140b58802010c302909b005f31340598c7c805331bc3528c3c804702b407f81d505b20b6c01780230052475c0ba8073016a05aa0bac11701e311540f8402f819602b407f8c350202319c2c886cb197607540118029005e04cc0e18b311a86324406b81751a6e2754078860503ea426c67180b305f209120bac5910b260b42078c1d5004600a401780ad01fe16443658cbb0202319c0998b311922035c61a8089007a018c07889d50c0a426c2f581cf073234e47f08d3c826730d42b78577064234cc1228ce304a207d40ba40ad83aa01cc2c886cb01e215dc2c7857505b202b40cd8133021e06c40b1833105f2195c5ff8c27190600ec0958a1f81ae19667e9860b0b9e01e232bc02f015a15dc2ba8133021e06ec2b782d90b1e075403981b102c60cc4193824709f60be40de80f1007a157c2e786570c0a010c03e80d704be32aa32bc19b2136195c0958c511872196462440ad815a008c01480b523ad27562e78042816b163c2c9845308aa129a056c9d503aa01cc2c886cb01e20b64667803d140e0be409a8169188e02b40958fd30c16173c03e825f1b2d02b617c80b5015a06ac3af8d57061233d2503c58f1815275624481d500e6008c01482db124e03342bb85750266043c0d88164924f163c2c9845308aa2b7a1e7cac7184e120c66341d585b60f3c16c81d48f8b120c23f8c488d5f30fc6bb8a1f15a9075600e80830b221b2c0118029005e15cc2b785930abe10340ea845708a6105428980cd048e066c09986af1ade30f46b18cc31ad233a43e0848304a6249a357c5910d9603c43578cd5184e333c663848314b11abe2b9856f0a2601243578b1b1b4231346bf8cfb05f20194095839703ea14147e987f1002d1abe27286af0f831f0427f85011b051f0667f84fd19d91abe2c88b64879f00742c886cb0062164c5c68bb5079e115c1e88ba309ca16442c98b26879f03c416c82db003a252c09a8b8105f2173c3578b89033e04ac7e98bb50abe01942c886cb171a00c42b9856f0b1e164c1e78ba309ca2754585890f0f8a084429387c116122ea42df85128d5f2ed44a585910d962e3400e80310b261abc1e78c7517451abe09a8023005215bc2bb84531662077c19081510d5d252e2c7833117351abe2bb85750d5e06cc0d8810e8d5f115c0f846238ade15dc09b83268b9f0b642e786230d5e0fc42b9856f0aee17442a0855f0a26252c6b78d6307f20ff46b48ba302c21cd40a586d30645252e1f88c968da72dfc5b782aa8d5f163c1988b1b1a7234dc1fe90231735188e2e783f10ae615bc2c782d90abe188c1988d370d5e3eec00f8c368c47334c65b85cf07e216442c7855f0c460a4414c8c9b1a16330c5d18d710b7e097c6b28535128214ac4a54623996e173c1f88623233a2e8a311c43f05f2173c1f8919d0b7e3f5c5ee8d650da6188c5cb46d399a62ecc334843f0b9e0fc416d87930376336c64c86d3016631ba311c28f19a610142af85cf07e20b6c311919d1ae1188e2b785e501a2021c0318bb30cd2066c2c88593086a33848ac862307920a846b48cc31a9e130c12f8d6b0cb217645034ce1858246746a74cd38b9e0fc42c88593079235ba2e7c2d904fe173c03980630802) (ReplayFast.packedGroup 6 0x2e945bc8323033e18445be8159175a120c09786390d6a157c2e783e1177100be01380090ade15dc2e8858f0b260b6413f802f06620c9c02d8b8116f218445be8c4502b22eb403885730ade157c3348707176a14545dc8a8d176213fc2408b3c80b715bc2b982db0abe10fc2068515010600841f4404397ce311c3088c14805f00242b7857705b60b6413f832312962f5461a8611181a01343104027801215bc2bb82d90532009c017832312962c6c65d873504a6115c473402f8aee0a64148808f001215bc2c782d906620c9c017866903762a145c08b95176a2e141298324805f2a145c640278abe15cc2e7857705320a441068009004e15bc2b985190b1e2e345dc8ba5176a094c28281d50a66251c22b8dbe804f023c01185730aea01ac0258735204600d422991110765002601780d700ee0b642c7833100120c2c18482f900b60a44013803d004609fc2e780430c0a181c84d90890bee02cc3af823d057e094427d81f50bfa088468d850109ca347c6878d0b089a12ea059c593185605c40598c0318ba061c0d8402f80ee0b642c7833100120c2407e82f900b60a44013803d1916321c12885fd21121814075400981fa0b642c7807706620be4013803d005e05340ac8009192a2fec61181ab01e604ac7e9860b0b9e32ac12f807c801302d403b858f05b200bc0a680fb18720ae40d080d7004e07dc04585770ade0cc4193806f00b600f413f85cf189a010c12f86050c0e002489685f7085e19d41108029183e13940de8c3d189201ec2198c4281f7035c01380b503ee022c2bb856f05b2163c03b8331005e0534193806f02b20be401e827f033e04fc607815105722fdc2e78c1b0086097c30286070cee44b484d85f7085e1984095812f043e0884014833301f645bc27081bd0cfa305c243856c827f035c01382d90b1e01dc19882f9007a19640b840b585b2163c03b8331005e05340ac80fd05f2016c1488027007a30bc6038c8b143e05c2017c0fd05b2163c03b833105f2016c1488027007a01cc011859302a604fc0b281b1030e00bc05a825f1a3500be02d80730b1e0b6403b80fd004e0a441988153027e05942c980230362061c17c827f03ee05d406b802e82eb3254611813318a900be02d80730b1e0b6403b80fd004e0a441988153027e05942c980230362061c17c803d005e30e463586a504be3572099c133016500be0d0805b00e6163c16c807701fa05942c980230362061c19882f9004e00f434d8be10c92097c863802e827f0be409f830d17f6301c6078c0301ae0ae43af415381fa0b642c7807706620be402d8291004e01cc08881651bd601b41868029124e328c68a8cf501ae0adc3af40fd85b2163c03b833100b6023c013856f0aee0b6c0a280fd03b6054c19384552355054e2b7859306120e14139873d0e1e2cc20a8c1f705f202cc318863721e2412433a8c0f06121fcc60141338c6243c433a40fd958e009a078c62d0ca101de03b802701e2078c56340f180ee016c04782db05b203f41b081b301e103f62c9802300b601dc07e802700e60b6c16c8169098e07c461081b518ce04cc00f904e81fb06340d84077804e01dc12f8d4680ef324406b802700b60a4468281f7007a0b6c161827f00ee1814303912d017217dc110821f02a60544088818718ce19d40ce826f06f21a7c806916f05e603f40bb415180e605b40a885910b2610441e44153908a054669b84e51a8d03ae2e7807c816b31846178c8b01ae1a9202dc5cf0a821744013820f0556008c2c982db05b209fc05a80eb02a2049402d866f0b22164c5ee85eb17d9054601e85d1032a19bc5e1855f01ae2fb403c825f0c16180c0a88bd90342072a0a8cbf117da024c2b9856f037619a4255851317be08fc27e874881d7024c0a98151027605d40da80eb03c619bc5f389270fa503ae2c98125003203aa0bac56f0aee0c841018c3517aa34cc67180d105fa3562075c1b501e2478a05ac5cf04fe02d43378bbc816b173c2a085d1004e083c15580730b1e0b6413f80b506620be4075819b026e37ac0ba811719562fb43088c4c82eb17440cc819b05f2157c2e78027007a083c03985730ade0b6c2a084110816017c0ba851300f21b4c3028623213606ec017825f0f8220d20cdc55f0b9e15042e88027041e0aac04985730ade164c16d86690a261b4c0cd845323c61cf4139c25f04a233ea0cdc5730ade144c2c981d515c636846bf850519f503ae16c858f0662157c04985730ade17442a0815f028a066c33485130da603ac0ea8c4d1b2e35fc2418ad481d716442c9845708a63754075419b836a2a6c31140b58cde2f52013c02705a20a3c5cb85910b2609cc2c882d1170e009c05a85cf03360e942af8bf1087610e45f487ad0ce10e962e783a48337009c168828f172e02d40cd83d1012a2f8a1e8c55f17e20a3c2b98bed179e16445c3856f0a6a0f443348bdf0a2613f45b7881903aa114c01443d197e215bc0da81b70bca2f6433d8be88337034401382d1051e2e5c2c88b8700c60e945e78bdd0abe022c01f8bed17e2025415d8be3073201e430290750c1229e40cd866917bd0e9613f866e85a3009c13f8bc70b9e19ba0d8c0530249045e2c88593152602b6570852d121101ee02b85910b26045a013c02705320a4465a808f016a157c03d85cf19b20aec0d88cc70872)) (q (ReplayFast.packedGroup 6 0x121e0f6880c87d30d0c32d41a787d217a2001c1a7000511b612a8b4485b7126c16d41f38ae607ca10fc317043d0dde83f8376889b03444c041af85b206ba210c47f0f49103e19487e68147150405143a1810e1dba1cfc0e310890e0e2c085790a26172c20685150b923004888803714a2115c25b854d0ac60e0c1d083d50be217e454d84210a6a102c2a4867f073d0fd62a089a2851b150414643e998623702051c34101450f86295893e87a7101c15040df81be1f821e8c05920090f3e06981ca874b06945014397850628421cac1bb23c5010e1fa804283e715ec2c4858103e50e2e5fe87370bd10e1624d89d886c312747f743398a8226aa199c52f0b4e0f642668325846e142a191c5a50a050c861238b6f09b21092186c61f1af20c2e37d82fd9332145a179c5570e290bae1b2838a83a313340e8422f868608ba16dc12105a30f0c23c419b868629a40cd42bf892e24ba15bc1111b750aae2c88c2c8547110c58c42998bce157c1c742918a5208dc79c419586820652147d02302c909d613e82a284e7131c34a427182a60c8a132c65f04c909be174911884cf0874364900d0ad213a212fc135064d094e0e084be84a3027c0c842419fd6058211fc229045615048bc423d8b120bb417583bd18ad08e628f8599221908be1948b82844710dc23f83db159a1232058c6ad0c0e0f6c0588078843f06fc1b5420584be139403e85ff077107d629c8b8f067107ce11c83ea83e324542968b0c83ab18f427441ab9a4e166c2cc87d9166a1f6c0d588c7166506ae2cd81ab0d8627920d8c345032506ae2cd892083370d0c4d9419585b20e2a0c6c70f1129056e037815a81570adc05541779e7a0bf475f417584da106a0b8c5890af60c7a0b0c343071d057e84080210129056e0fd80b282a70814123415187fa29e20a4c1a3168d051622084c3097104fe286822282670bac28e8d288263035c03c412f857638ea095cb7504f9003606580bf081e00340414117881616fa085c1bf027103f603783150b1a0ea40858f9f08d903ee0d082b30c1103ae22185e1098612fa05ac23909e502ce1d48a988157022c632407b819a01de22087a080b7293c569834b152900a60148a1906b22972014c353069e2822013ca0f07a5008e50b835914b50026004802300522e2402d815f028a2eb45c08ad5090612045d28bb100e2009a02dc009173600a6011858f05b200a41988c9100b60574503405b85b2163c0148331004632440a18c3500d62b5424184811a72350c013c1b7004d00a603580230ade15dc014815b02c205246518c23016a2b542418481064e327465381c3004d00a60118c91005205746a04029804632440358ad50286008c648856f0aee30d41908483090206d469c8d43004f112c014402380120b6c16c802305f2252c013804d027a020c0ab8a070b1e0cc461a85910ae615bc2af840d1636352c69c851304e9009e16c800900460be44a5858f066209fc606802717aa236430a90df0abe408c2e78b1b1a9634dc08b840d1a72010e1cb8a78804f0b642c7802305f20cc4004894b05321cd432b8cba8047008c01380090ae615bc16c855f0086016c289824b02960c345cd405b881602cc5b9894a8087173c01180090086102c02d865d022e2ed202dc40b193d010e2e7855f0046009c03780090ae615bc2bb85d105b615042898b6f0da62dfc123824b011e007c0f9805b06421c1c021845701062ed45dc8b81174a2ec427e848515dd016e0b0815917022e9440d8b8d172a2df4022808b01e605c431885ef072e0e745d1807b1751010e1848719082a2e6a011c02700de071c01185730ade15dc2e885930a82010c03b855f00b6059c02681250156197438485130da6091c125818700660c8404a8707186a319c6a58d391a7a350c07c813109fa351a02dc55f00de15cc2b7805b01d62db4229840d0052144c09b824a81d7157c03780230ae60b645038137176600a43348453045e29da03bc1c700ee05aa021c027038e002401185910b1e0b64198830d0612010c5c08165173e1b9c5c680eb0b2609fc14881b1172a061c0fb8133170903ae2e8854115360aaa021c0270ae615bc2e885410086157c07586d30166144a075c15505321cd432b8bfe808705542c782d9004e0cc4184830d04fe02d462380431aae0194079817105220a643188d15199e43c404581f7057209c402285ef072a157c04a8d990a6a361a05ac2d90b1e0cc418685730ade17442a08ad50abe02cc2898b6f0da61cd422b83ce816713cc010865c805f113401740ab8b2212b2017c95d0a2200cc0554027801209fc0138b91005e33d467181550292300c6158ad50c22120c5e58a8519d900be0b08ce2804f0024013802f00ee05345cd407780da0b64004894b026e00a44938bac805f009c09e8149181a071c01382d9027a052c02d8149001200ba02dc06d099211540e08028805f071c2e882c304fe2b1c65d9107051e06645ea8d0501a6236402086ab1512185489a85fd0482148c1338ba6804f09fc013805b005e01dc0b08c350c22055c0b08c0c80ef05845ea402f80b6009c16c827f005e15bc2bb8a0700860554191402f80b6157c2b7802f00d615dc16c89270052030c03b83270c1a1abc3e28ad480ef15bc2b9851916361f04515405b805e009c004856f0aee0b6413f894b1702) (q (ReplayFast.packedGroup 6 0x14cc168813e85b7342445542d197661a8c8398137006e0b6c4c482430a1a0eec1ae82d10c590eee24d80810786105a16dc3e5005e28342c582db0c2104fe0508533093616cc5d9813f014214cc1dd824309362ecc1f28407096e11f209fc13f0a250eee2d98bb30a2a15bc2c3832705b604d42b042d187760eca15ec58705a20af2316c59306ba18b2351c45308b60332299c0a108ae24642968b26883b174c2b143cd920e14b45694315915614ac442413f89ba04fa050c0a10d4504fe2c384db096e11da050c0ad092e02b41e686ab0142155c0f840a1815a0f3429986ab0ab21a945d985d70142162c1838315083a138405f81b71a59028680382430b26108c26080a1006e070409f8469096e0a3c23e45338b66354429981cc8d5716cc28986d90a6711a429943cd8b0e136c20e83cd08e91a9622a818109922ecc0ed80cc8d472bdc346c5310a5624d2056c68d01591a8629588f483e307c4298852b1289107620e84768d1b14c4295891a87a30f4423d466193a614ac4fb45f18a562cea227c1c3019905fe080817e88372fbc227871486e31284330837085ff046c2f841e782222eec4f840ab86b20ba42cb85731f42079c37c86f70e0229cc0d1868f0d0e194c21d841b05fe425c06d80aa833707a45d0819b153d19c6338867f9b4e2b7233dc2171a0519de2a090128ceb03b42ff423985c608e2339c5931fd119c632e8afc8cc312d4130465d8cba19844e986c31219198656e81a9110519764438add03522c0232dc5271611106626784188cb30b9454e465784da21f2328d05b203e191e25a85c28c7b0ed42b5c56b12cd06a60d482bf023e125c0f1847d0992015c39f80bc85bb12d416e86a10c290b7616e837d0c2a37122fcc0c100f5002e00585f88be3002c2f845cf8016173a15ec00b057911e6005847887a3002c1e844b7801612da279c00b09e50a8e00582a2872b002c1ca419b8016066a11ec00b0479158600585608483002c120418d80160632059c00b016518de0058b1880f7002c03d462d801638aa311c00b12c907ae00581ea8c43002c463461d8016191a30cc00b0dd1185e005883e8c2b002c3ca41df8016077a308c00b1c2518360058c088bff002c68643bd80160ef22e3c00b23c5161600591d68aff002c43741d78016075a297c00b12bd138600588ac8957002c381445980161c1a1c3c00b0ea90df60058fea819b002c06643718016116201ac00b00690d760058f9e853b002c7d141a78a82069a037c00b0b62170c1b48d5480db086426682e318b63222035c365045d0186296851f1221009600585b10c2e1c1c2f1401985c6044454e400b8016018422b8e088017002c14e87ba8017018400585930eb601bc035806d00320e1c12e401980320094113800b06821d6c00c80251002313a036c49700d90c6e518910880db002c036806b03da05aa115c5431355031e1a5835d1f3902f60c987b5032101c61a282a480170a7403880bd065a002c666873b0ed6031c00582190f8608543ac8543041e14bc037806d00d612ac4598c8f0b1215ec3e383270a4e166469d40c780e202f43b5832d199a002c39d80c70f8e147437c900d22d61e3a063c00b0b6630a436187c2817b0a7400580c70f961dac39d80bd00de01ac00c822b04ba0c6c1b882190f8617f4287437180160a743bf80c70f9601bc035873b04560974161876b0a5e1b5c3e68c05093a1eea115c00b0efe1dac171873b0a5e0064012820f045633e45df867d0f8e1a1c2d282371bb60bfc3e683490b5230cc6e58d94853b115c03040c789c201c603084570f7614bc0388371018e071c036806f063a0d24666800b0f7a0df414e848912910df608f871c818f01b403580c702d50dc6036806b018e05ac005877f038e01b40358169022201c4666859d0a5e01bc035876b05c62a741be8c7b1c11031e3dd849700c101c6038868b00c101c62bf80c717a60dc42978bd300e201bc005877f0f9a0d4c2c285c10b560f8c3e3458580de01b44e1457f8b8e0182297c06108ae1e9a12dc25b1c15146628c857f16e214bc588457f8a52148c58545199226250c2908946866b16242bf85850b160cd428c429d80d60a72072c0e502ba31a423e44998afa12644c945fd8a7e127450545f98b2632bc23883d083f713640fd84248bef2b5c56c444583f6111412345f19f3e11ea240c5f1090a12047bc45f19ef6120c7bf4479896e11e21dcc047077117ae0f181b0888b408c0fd804f0456135422242bd8b0e0af22e8c105152208aa2e7c0931f95163e24083a48aeb2ebc2db45739f423e9c65e44f38a8613cc2a983bc83ab0b2410b81d48adf15fc2c485148ad30d1445341d18a420742176c2ed087915561a58fff057114e666f916e8a670e8c23a41d383a6275c29888d68a3b166429385b88a0b0d3c28245119112149c414450b8662059a0e9c52703a509d61cf82748a0b0dec8ca869c89e713cc27841258062008409245038a0614b42988aa68a0723ec48144f392ca089427c44bf897e1922270c5b5066112fe86383a484b33f8c12c44bb81a21b8a15ec10f0ac10ae61a5833a82571624138405b857a0ae478940298052016a085c57f0aee16142c5812a8213042408544b78232048401a43cf833a0f3a151c0ed05450a560ce829481d7070c07544ad8a5a2812255c25b101d) (ReplayFast.packedGroup 6 0xdc2558666838b009434681c5017a154c05684d507122ecc1ae8d7903a600342a2820f0a8203542a98531176612dc0fd41ff81c60aa20fdc477091207fc18b41d3801a0c320e2c68d015a00942a0861f0b6a02f4015859306820b642ed82a30ab20e7c34a8b0305521f7412681c4804b02b401281d30a7e0354006861f1af20c2c2ac85b517661884015836d068e38dc80941d383a600942da8bb30c4200ac29881fb091620b20fdcd79015a2ecc310861f001a0c2c2a2866709520a6c49941d3804a074c2458bb30c4216d4015889c83a72ecc01286210b6a35e4107802b03a614c400688e683a7258c42c41a783f6089a012c0ad004a074c0d485f0804b074c01281a90159009633081a70b3a16ec37c868f0a5614c4460894103b2009413681f117b61b7a0e9c52b0a6220ca0d3c52b014102b6056800d176618846bc820f034e097c0e98aa115d228844e6890904160b8c19f86d683a714c40e9425f801a0c5412f89690a621be4806820a867f095c33e86871fc90c5e475896311b50c564f18963145d097e467896311c507fe46e8a60834f07fc0d3420b944233e44e641ff815a187c2da8bb30c4200ac29f834105b20e7c10582a883a7122c48b41a79b3e02b20c6c48b162d03f61368bc4817b2ecc0d3401592d21bdc7d289850ae610ec1a987010ca61a1c37c900d11aa1d1c67c8655165633241bc819f0029028600688e90a622892012c65d0a6214ac0ec802511aa2504460835904da32944b44025801a238429588e8801b0284006853f07ca2ecc07e80a1017a003429f80d50c42074c2d885c90b2200942a982250672091c1ae84b70c220c542c6813504be043c1b49066817b16c40bf818c804b003407e85b10142074c29f838103fe00942ad80d5176618842e4831706ca0da482d84db067e0e0c1e384ef0016253405e8346867f00340ff8381014203f42d885c907a2164427783b2862f16c471885c3026e12e20e9c0a101fa16c42e4800d1766126c1e383c1077e0dfc30881d30a7e29fc01283170b0e132c26c8545048e04d408c8453064e043c1b4816f20ce0ce419f44dd868a0aaa1dec05500b2066211ec4d5184a0e8c6a840a181fa00345d983bd09ba02842d88bb3047a18842e18e3103821a8a012cbb3004a158a1dec0fd001a16c45d9862114fe13641238d7309ba0ef4050825f8b12097a26ec00d01fa2ecc3108d6689b72ecc2fc8694867f2d3453d82e5067e265224dcbb309ea161c26b84d9096e11ea1ddd02302d90dfe26a85b3176610946a285cb078e0efc6a9862c838b0dfc2ea40fd838a115c0e2800d0a7e2ecc07e80d5088a0eec2a9847986ba114e25b87c8888b00741e383d1062d0eee2da800d005603f41dd84530a210f4606a8591176613c42c385810af60f421ddc53f01aa16cc30f8d7909aa201a07ec5b5001a00ac0e2847901fa359a13ac55304ea13e207ec00d0a7e0e9c2a98591176616cc30f8d7909aa096402e83bb0746309435b827d088a156424d845d073e033415485cd01fa2a4418381db02c5126e006861f0746157c35b4479801a16d40158d9f10fe114e29885251069105e22e84550f250f0e08d847a838b105c0e2800d078610f61e08d1087870f0c1f04417838a003429f888f07cb0f0424d838287c32ca42938918863b0ca41b1813706390f0e0e2800d12e22c721ddc53f18ae1bcc21243b388de16321c9c6c105510e0e06a8bb309e2161c26c8478838b00340e285b5005608bc4424317976613e421283c70c450c562c88bb30c4602cc62b42a398a62ecc2ed82a30329090e26c84b6845f14c42928936838b16d4006802b0a7e187c6bc805d09aa16cc5d981c501aa354430882430c5a00d41ae84b70faa10f20e2c05d09aa16cc2c88bb31ada0f2c1d384a715be0e8c61284450a922a4434280fd060e05a20bfc5b106d2191a006c00d005e115c00680619b7e018449a41338686330205ac0cb0ab901862938b64805f0f8403083e10cb6243a006cbb30b6600bc19480b508ae117422a81ed019a0d8c09b840f045e0b3c1bb855f0a26125c00686d9024a058a05ac02f06522ecc09980b50886157c20786170bfe0d0c44740b5826600bc19485b5176607141b180b5062a145c18b817f03c2129c1bbc16702d601346624315976619a421f8563019a174c33a41d98d4223ba0e2c02f045e05fe4478133805e0ca45d9817f016a04cc2af82a307260d0c18a4133805e05fc1b18329176604cc066837d01da10741c94133805e2ecc0bf80b50b2616cc19480c1180210fc28b851302660c5c2c384db096e0c540f0837682ff00bc1c1832902fe117c34a80ef072105fe194822f05e62ecc24d86a30bea076409b81c502fe059a1c1c02f045e114c18a437782c6059c23d849b18d10c463a589a8857b2ecc06641cd917a23420dac0bf1af904fe2458924816b0d8c35140a186d21a8a040c07f06ed00be0508533027e02042ac849b1766116c15191110f2602d4121850d005e0c241dd816b02ce0d7481183b3096d02d609f8bb3014214cc04086a30376156422d8793093602d41dd81cd0d7a158408c82bc816b02842998457080e344416d408187060b4409b81b50936164c2d98bb307860c44184816b02ce02d404081190ac2144a1e1c49b1766145428b858709ba136c203847885a32ecc351413f8142))))) (q (q (q (ReplayFast.packedGroup 6 0x942dc86f9201a16d45dd8111062e006401284df0b6a02f41a2859d0b721be480680f7008a352447840fd9116224c1ec887e81ef01144b640498092277c078c0f1092e00942da83311eed03c6078885901e2005400c85b5087a00ac16582da81e300542ce80250b721be480685b51776044402480e589260cc40724049804a006400a84df14f601165ac859d0b721be48068bbb008a0b8c37b86870d1e03f41a582b9178a048c18080f903ee08840788114802f188c53f4015804a005400b804900c3276c24589cd08ae277a024c59d0b721be480685b501ee2eec593811100920c5c4484049831a2b8200bc0150092214c01280171121012600a806113c20184024801508ae167401285b90df21b240cc421392aa03f44dc419997d62732030c59d003200942dc86f916b2083c00b80150e02194c3478061068a15044d78a6e8093012400a8b268093005401289df002f16746de89cb009216e437c86db1162133c37b8687201a0b8c5dd821312ce0c0c00b846308ca1b1a00ac0150332093415881a9114109362ce80250b721be4806824d134224d46a489f6849b167426785f71f5d06662da8331004a0b7400a8019004a066412685f716b227da126c59d06be36f20ccc02503320186030895b01fa2702030c59d0b721bdc34386f9201a2d6403080fd0696048c4604061897a352447a40158b6a0cc42ce8019004a16e437c900d002a0184126825f04de0444185426f88ae039212fc4890b3a16e437c86c90dee03dc15f826f05d2122c22b89b6849b009400c801504be0186244859d0b721bdc34386f9201a047c0d482cb08fa0ed457d893513ee048c1a98b66802b009400a8497035222842ce85b90df21b2437b82bf049a0ba442640158032009400a88ab004a006400a859d0b721be480689cb053a216200ac59d0b721bdc34386f9201a0b2c0cc89f716ce0d4c030812300290ac62ce80250b721be436480f708ae274424582b084df16742dc86f90d921bdc07b82bf05d226ea12fc8ab01ee21620ccc59d0b721be426789cb049a0ed438d846104de26fa0b4c4d30649039624b847d02d203941dd4019803200940cc825f0b6a0cc41868872866b12847bb430d8a7e293443882dd091621d216ec4971eed097e12f801910e505a624b847702da05a423581db0271097e0cc801904bd0afe26784e7135a15b212fc0250b3a125c12f811108fa0ed457d887a84bf16742dc86f9201a2eec427419990f200660128abd0332167400c85b5035202f44e28aad068a295c4bc8575042a23f200cc59d0b6a10f418b8019138906660128abd061a16d418b819903522ab20ccc59d061a16d418b81990b6e1be4364900d05b906660cc8aad1a4a097a0ccc1e3068a066404e82bf092e2fd423e425f84be2ac218bc1e309420c562858a750326064426481c10f6a007409c430d8b3a044408f8cb91389097e5f58aa081ef16742dc86f9201a2eec5ac86f70d0e0b8c18180450b721be436d84cf11622bec109911901ee0e6c3628ac2818f33e401280c70246352412f40c7918a031c47b424f843233e2091c59d19f218041278b2a8237048c08d862285ff0d1405e824109e60f042a9822505fd0c2e5dd885a85bb0b74481897d1a92272216ecba7116a232c10b895085b726fc07e8958802f012445884cf0b3a0b8c5dd821312ce0c0c1cd80f708ce005a165c5c906710ac65f589e8853b258c1da84e30ad507ae19481ea805f00bc28c419781a20e5a084c31302110136873801d0faa1734025804d032d081603190aa807b00f4102429b86820fd207dc0db01f5097e1a58974849b16f437c900d0d92133c31e8bf2845f16341d48471118507ee0fd8d108363047c0d841fb823e408c24340618a8e15ca014c59b0b3a28ca012c029004a07ec2a083e5004a115c117806084830f046b9422f804a00a40fd822f068a19dc2c18508845f00a40fd8541004a258422b82da84370d042a08393035d082e1a0894c83b315dc19a41c58bc20b72055c599015500a601281d9005210f40e241f1885a0f0422285870786188a0e2c02508ae0712014c02508ae00a403041d9804a115c16d8025111e0f046b9842d09b214fc2228226838b0f84014c025001a00a40f8838a8053009422b802503f625c40e2800d0051071601281fb038a00345d981d90686344408f81e10fea06620ffc53f0b223fa20fdc02508ae2c72014c36d005200342da8229066217dc78341f1976617a40f2c3670d45076605f80c103ca0dcc1204029801a00a40f8852d079a07641a588ea83e3003446e852d0051076647c852d1529074e6c0829c838b00940e2897108ae223a0e2c1c5104614b442341c5804a07142968457115507160e28833106e209420c882a838b003441340ab8b36167451a40258156074c0d48024815b16740568a66804b0714012886c83a707140128510838b02ac0e281a9004a08ba0e2c5250a62009441a413f8c321572056cb0f130e02b455440bd929a00aa056c26d05c63e741a582b10d221a3c1658fed0cca1a7c8b7821b060231fc1bd40ab804a359a050c1ff1b45009601280a1176618842da802b1105028632e8025815a2ecc0128541038a02842a980d5088a11e2050c025038a02f427d81d30a5614c405081f103b2140c09f80aa83a702b42a085931766176c7ec845d20e6) (ReplayFast.packedGroup 6 0x1ec4d28973136a13ac4f8407b802e006c03d819302221a7437c86c917ae0ed43268dc713a6344442c4193802e006c08885f70aca2562088c93503ba1a7437c900d0bee27dc67c8a4280f7006c00b807b02561a7448d86f91172099c469407b802e01ec00dc01b002e064c095818d0d3a044437c83b50d9222841af84ec8327247c0b0c91b11721934467401b82c2077c0cd84970036078c0c9826710bd064e37c819283c7125c00d884a83bf058400b81dd93fa293c0f789a68337058400b8b2f132225cc4f141938b7225cc4da416182c206340c9869d0df21b2400b88a117ae0ed4088c597092e11f408881e68327063400b80ab108e063624b801a82c3005c34e86f90d9205840c6864d08ae371c4e6418d8d3a1be48068a291a9227820b0c98f02ab1b0c4aa41378c9a234a095c8c9128a25cc46d411b8d8627aa055c6c31079006e08f819b0036121a04ec1e102c101ee59386c313bd018610c8238803703740aa81f8802f005c120818c802f02ac09580170b920ce41f783450a7e0a3404e850e802f14fc030812b031a005c27b87eb0235005e0c683c700c204ac00b80ab2096006c2c88137091224bc2c3858b0fd601ea09bc061004a16f437c900d14f627ac4ca8e27125501ee08f85b10b92064c2c6846f026e01ec59b87a1043e0c240ef8166831b018458e40ab815604aa030c45700c206a409540619ae604ac0f180610a7e005c0bf8fe3203e189428741718fa2188a030c12b0b6a01820b2c347129904de05f80cb026e0da463481651f8e2cda0b7cb3f160904ae4468a7f113e135c26c85870e52114a090c3430652207208dc587023611ea02fc5870b0204aa00dc01700be006c1b182d080bf35e400b832914fe0fbc12381708037005c0b7806b002e05bc1b285c90b2214fc6bc801b14fe0c843be81708037005c00d805f02de04840f5405f802e05bc1b28d79065207b402f416f8b6a00ac44f8d790036005c24481ed07de091c18e84c908aa130209ac18d160d04860b7871e8037005c00d806b003602ae2da802a814b07a41a18310803735e400d405f871a174c53f832102e1006e00b801b111a227c2af87150a7e0294190831c803735e42da801b0156017a07bc1b70afd017e00b80f706ca07dc02f40f78036005c207889f014b45fc333401b8b6a005c00d812106860bac015401b8036150c1a082a507de09f200dc5b507de09ec00d84a7014a0a1c420405f881e2fbc20d84b88037083429f81dd0b2213dc2c08fd90b22005c0ee84f70b1215ec2c08587024209c409a81dd09ee16042bd85910b0e005c2c4812104e2136413d84d703da07dc40480a508ba006c02f814101ed006e00d808280bf017c391803483bb0774106c3431439077629f8d6d03ba0d0449d41f783da0ca41c841dd84b2005c22e8c6920e60f9c194859103da0e440b1831306321f8c00dc01b082d06362458b4082430ca400b40ab868602aa00bc017143a0d0c00a40ab848202f200bc01710c635e400b83ef049214fc00a85910156028c153882b11263f6411b841e815704846bc80171ac2009441580ab1081048600b8852822b115408a4119854e097200bc017113d039e6a4900f0a3902ae8858d48802f090400a80170682150c15585810849005e055801701ce31a404184970319005e00a8b9d090e048408c8016815735e424b845d015631a4041818d824211f2055c015090e044424b80a5004a02ac0ee8857031a1964433848b14c9063629c818d12dd0776468865911e5031e0ee80c683cf16e437c900d03cd07be10a8b5883cf21945dd885683a7076c13081c1051d064e2c6820d06b901ee7ed84b9018a01ea07bc0f7050e22e2024c5410091063607b8203050d05de1ec829082df122c3ef402382de2124011416f951e2b3c1a58a4a82d344bc20f41239f0205dc33641158c320a6207ec0fd09fe14047b940fd9e4613f479640f781ee1e0c6fd82551e0503de78d825b1de9031e0f78614812f3bc473082851e2501162c3857d03a500163218005012d00560228015144d0116022801503522192022ca37002b005402289f10b3a00942dc86f9201a1c0432986f70d0e1a3c063897f1a922412022c015114a011400a80f70b3a00942dc86f9201a079c2f581a90b3a00942dc86f90d1e05bc15c801514e1011600a80f70b3a00942dc85410e02194c37c868f068a27c40228015151503de00a80f703522ad207bc015159501160228b5881e31cd470140e589a6151c4fc40ad8a822f22030c457005501263848585055a033200cc0190325011610789ae803303746e840158032011400a804900c206a422b885509162142024c9df13ce274c21e8858803301240228019113e115c43f848b1115012601280150032227c2ce85b90df240345dd81110b6a039200cc59d003200942dc86f9201a2eec0888b59041e011424480150b6a012405681e3062902b60128b59041e35e42ce85b90df240345dd81110d1e02b44c6874d14d902b61718489004a24bc4ec8461195a02b42458b3c809304442da83450e120bfc1f78049062e02f2024cd790b6a0cc448c824716c22ca2022c0f1008a214c0128045009203c400a8b59041e35e42da8331066a16742dc86ff0c6a224c41580fd02d1011602480f1002a006402285b508ae02f41a28212808b012407880150b3a)) (q (ReplayFast.packedGroup 6 0x12c403f836d205a444c13e905b011a109c1ba8ca11086409c13f9105095618dc3c9854d216a443c21990b882eb172404180c120560d52073c4d50b561bec6a84071939e01c455181e701ce288c38a854506ca05d45778af109a6242c0d3819513060b9c53141a780e22a8c07383291445039e48581eb15e6069c4c1817501ce2bba0f5c1e700e240645514019841e00620d3c1e700e22a8c0d3820b15d9079e44080711546069c576802b03ce0cbc15141e7834e2bb40388aa300560cac51182e315ea05d4577898315e2134c2a38a6304da0d640fa4071834e2bb40388af50b92079c4c18adb045622020f3caf114c6242c0f1c2c903cd01c6531817518e6069c57682e5069e078c14485dd041e1c34389868f0ca637a484b888104d20b0c14089830a8601c20f1c17515de151c57841a7834e086448541a794c605d457784cd22d61a0c319890b0a4613a20bac1eb02ea19c457a8aed034e151457881ed15e6165c01281e31f5616e410786f90db61bbc13481af15460d3c53141eb82ea19c457a8aed034e15144c189cf043a07ac5118db31546006c6838af283d707ac48541ef801a19320f5c9cf03e605d60d38557139e135457a81ef130622cc10781750b6607dc0f58af283ef05d40068de114c507be0ba827f033105d6511861f1af2083c0ba8553139e091411e85ab15e600945ac41759446069c2ab8af50b462bc42a2898314c605d41ac8c18834f069c48541e395e2137c267867103de2bd20d3c1a7139e078c0f9caed15e2133c10c867115ea07bc6dc8af283df009462f41e3834e16cc26a861f1332144a0d3c9cf0f7e078c310861f0a7e35e457a805d041e07bc2ed81a705f907be5118aa319fa1b5a0f1caed03c62bcc0f6c5ab03d7372c57541e7842a081c1358e26803f15ec2c4801f059d025629f83b101290796034808d0862438a07bc1a901ed078e00d801483c32d6c51f82371261077e1b6803683bb426c83a8485086e31e40e741cd9e4610dc79441c5801a3eaa0d8c49708f20d741df84748337417433584c081ab14fc216838501aa090a0ccc5b30c3e35e411e805d1005064e0f9902909e106360e688bd042e255a0b4c57f05510586806868f0265006e012801a82ab15e46404133a2de0adc283401b8232137c00d80c7803204845c382d9018e02740f2854105b2368c83c82d68037046426f8133003204843658b8705b2027400d911320b618dc0d84133823204dc16c8019013a083c1a48133165a165c34e8fab0e5a1be437b843b0d9240343438ba7127227c451682e316560bd46818faf09da0c0c18082330462011c07984d10aa21b943eb85f28267006410784df08ae197409981550df232cc51741558d9240345d38a5319f227c2099c69d0df21b24806813322d606644f8413789be0482099c5971a4629c2090c2290031032606485b88233009442b80ab041e1592055c0ab0231046e63f83008157046c42b888d10d200340d588a50b722bec26780aa8237006400a41158b9219ca081c499202901ee08185d080d7150c13a403d85b2086a014c4030079007e18783268037026c09940198036009400f806b0036009400f80190a820b645c983e9013a0d9c30a85da803301ec07b8017004a007c03d8029003103de08d892a80332c9c4f68a8700322b5c2ba407b8036009400f807b17420d0c0e280f680f72e8403d836709c203de5d081e90686117408a401f8242006c051801f06ca2fbc20d80f70fb9007e00d8121018e20c400f8120818f2e4c2ed855b018e1f7422e86188243048408c81370242216209bc6c31061048600b8b9d02320d7c00d801706e20484333812b896a1382090c67107920edc785407b8bce12cc25a837d083a01ea08cc0171141044622b867080f707b41c7401f85b206bc05182030231006e012807b002e007c00d8b670d8624f2064cafb01571be437b83b50469006e055801b03d20d0416c8c530fba04848b28373125a2a32055c01f1076006c0558899003f006c00f82d90a8207843ee8349230e3eaa00fc01f0192046c41840c9803e005c455401f8036028c22e904f003e0a6a03dc07b13f6032403d81a913c5032603d885e81570d042a082d9035e028c8098a9b054e05a4213407b804a006c03d869d0dfe0d042a082d913e2461c064407b802e27dc00b807b0352216a03dc01713c1006e00d807b0156044400689730d862322088c0ab13f602ac00d807b02220634055885e8223278c0068973132102ae03d801b01560444006864d117e0034326869d0df21b242568219174e25d2088c00d0c9a1a7437c86c90d86115c45b8beb118902ae095801b00f602ac09b811111a504de03d801b0256003434e86f90d92055422b8137119905560558111801a0442055c959001a1a7437c86c9015607ec09b8952815702ac457413797d627c2095c01b001a01ec00b812b0c9a22e4006864d02a904ae4aa800d02c2044634e86f90d9225ec4f8407b80f6005c00d89a713fa251410a800d06523c2203dc01b001a005c34e86f9201a265c08889ed00f604ac49a407b802e0634006869d0df2403403d41118222265a095ce27150d0446006869d0df24034419885b1c4e21aa03dc91b14de389c4f0401b804a006a00cc3430912047c09981e10031006e00d8017022201ec0958137117d01ee00b801b0222) (q (ReplayFast.packedGroup 6 0x35c81b803e80cf02e40e3803302da019c7908f2920e63c9404b8f2d0c52072204cc0f51d89025e0338f290386002c22085c701723c4c15d90731e4a14d40198f271e423cac1ff80971e46103423e8ae4812f010c27e856680cf034405c8f2700ce0fec08b406781ae00cc73e803b1e52070c00584410b8e04c430390f900ce398404c809701fe3caa033c00b011e019a05ccf290172002c38b40b988220fc48398f25024a3c8c218808d00163c8422084151c063cac5d980cd038202e474e41258016112c2619160820f073c24286390d6a1bf2082c1291e5104060198e7d036606e40838ed881ff0344226866f0c0a41d407f8f170abe3cb47de8f2502023c8c20383a3087e357c7dd4101873a054207fc27f00ba0a0c89e8f1281f73a7407781c702923a74019899902ce3c8c39582cc81f3002c1508e0705f503be0cf80331cfa034c07740cf81b625aa05bc4211b3a2b0a029c47f090a033c7934039838206dc74e879b1db100ce05b8f23087e03e47eb80b71e46014c01c8033075a11d409240f988ae069a01fc03f026102de0298f2100723c9c01983f301f211d408280fb1d3a120c4cf86bf213607741d280b71e5103ee02980391e423c9c1f98033001604ec3fc8ed91d8a04f4701803f01ae01e43058603079e07aa07cc00b00661c2c73083d500723c9c0d380fb1d3a120c07c81cd098a3b6407f861b1d8903fe25f83ce81f700e479380531e420fcc019813d1c061134302907508423ca43a181ec81f300cc01c8f2700a63c841f984830dfa1ac47e98613074a124476280ab02021aea029c9991e4600e479390231c060fec8118e0300660e7c73089991e46113430586030c2600e47938033133e123474e847f01fe04ec794817b1d8a0f3c76c40398072014c07c86791e4103e607c8e61028a00e402985be81f3002c019870a8073014c01980391e4211cc12c4039834e131c76c84c31e52055c70180d71e460fdc01f807900721812029c4a1034d00ce6728ce3006639840058053063503468118e02806703e4762818900663b640a78e0301d63c8467280d11e4e11cc20881f681a30244068800b13323c8c1fd844d0c0e182c87c860303961d840d08f291e3e11041ca84591e26065c78b40f980663b640a78e0301d63c841e786492246431c22683f101f202cc79340f9834e11cc26188c31e5205041d18e9d1e4603e40e74033834e060c76280fb034a13142638f291e4e163c0198630829f03ac790800b02ae104c09e814f03cd07de51e83c883eb448c0f9d1df1e5507b67628401089a182c30183cf02763b62075c42b20e63c9205cc441007e3c8c5d980650016035c0cf84af23be1ffc30280fd017218240758f1f019a0d340de8ad11d8904b6701807d089a307461d91991cc1004e83a909b07b6004c09641a7834e2c720f5c70b1cc1079e634816a834f069c79090731e4a002c08f870b039310ac73041a780160f4c0e4841308e63cac0128fc3034e157c60e811f1071072600583d308e6117c22181a79e563f0c28b80fd004a2d6a0cec3fb02e506561fd848302e70f7c226411793323c8a083c2951d8903ee09d8e9c81df417c11d40cf82963a72005c0ef01c603a478b8e611c06002c23684ba801703a4701800b01f6266406740fb9c063c8c076c3fd1e55033e79080c188063caa059c4051e55002e059800a816f05ec76240b381824442005c0e31cc23c940058f23016e101c0a4400b81663c9c302907500163cb40748e0300c6038c730808701da3b640778f1708621e5c1ee80fb08fe13ec78f86411e5102de0748e0301de3c5c236845d121902ce0058f2d01d2380c0768ed901c639840778f17016e041c73e80b3022e3c940678f290e4205262158f20822f03bc78b80e31cc203b476c80e91c06002c79680b7020e39f408b80b2819f03b476c800b1e5a02dc06780e91c06182c301860500c605240e480ef1e2e03a470180e31cc20b1c162851a820f181c87c87ef11b2065c0838ef0816f068c0d08f2901d63c7a059cf230c16180c0058f2d01d2380c03180ed1db2038c73080ef1e2e033c05981cd01d625ac78f40b38c0a021c07d8f1f01d63ca401cc1dd02823a72005c0e91c06038c7308039019e002c0598be500f202cc791843901de3c5c15a80e91c06018c0718e61010e03b476c80cf0c0a02dc304819d1d8902ce0598f2700163c840718e61081616fc0a2c42b1e4902ce06780ef01d2038c73080ed1db2002c7908e030072100409880b30c0e43e478b81970132041e789827f117502de30280ef1e2e0ad40748e0300c6038c730808701da3b6406780b70c12067c81e8e9c816f10e421a8f231fc23c92059c60721f202cc78b400b81de3c5c15a80e91c06018c0718e610072021c0768ed9019e338c67289991e4610e40a28f2707f604c4302860701f6182487c8f1f033a067c7628e9d001602ce05b8ef0801703a4076816d020e03a407680bf017617ec084831901660ea41008fcf001636220a2c9991e4610e40778f17056a03a470180e31cc200e404380cf028a11b4102414581da3b6405f81a3028a3ca2085c69f1b49020601b808113fe05f2051c3550ba901fe54d810b08362fbc13e904b064e07040fe87dd0afe028a033c441089d00ce8428172800f0084018802d006617240038175048a107c0339073006e) (ReplayFast.packedGroup 6 0x15c401d853f0b220e1c261877d1c4500fe2a28bcc8077131c26281db08aa060415e403987d63eec1d784f68067005c3fe40039eca3b447a38f55000639ca018c02515f500be26a84f110c22eda014c34f0389009e16c854106820d9420d8bef0b621f740db807f02d100860a9825c80270cc45ad802700230f8c7b2400b801600e4790400b80260fc40198e7d005e380c01d80111db241cc7928ce319ca0e6479580291de2002c303844d00fa04b47308c1d00aa00c2005c0331cfa00bc70190731e4a0e6479580291de2004476c800b206a10ac73086c1030a02645614013802600fc7eb802100723c848398f2519c6339421580431cc100fe21f801280732664009402fa0463c848398f250026103439a81c88027004476c80130286004476c8e03005e3c8c1fd80391e4d00be0198e7d007600fc01790731e4a3c8c1ce806900223b640468ce319ca05cc3cb80b11cc21ad481a81850c1e3b1403e88ed01ea03642f781131e2e08443548ef100aa1c9201fc02f00223b6400990731e4a3c8c00581431c06051c793819d07f639843cb86b10c26123c36080aa8073051c009402f80223b6400981471e463c9c23f8f29002204a476c4013806639f474e80f320e63c94791843100223b640178f21085639840098be5020e0412009c0331cfa03cc8398f250862004476c804b01be05747628f27034a0fcc2418ac30026189a017ce9d1e46004476c800b005e398401c8e030826010479481ad007d01062628e06807f004476c80391c0605747938483006639f48398f2501c218e435a80ff0f2d00e68398f25007206547934039a0e63c940088ed90822131c07c80ed02e500be74e90731e4a3c8c21880111db200cc73e8ce319ca0e7c7128185031e3b140d280391e2e408c701803b01b200fc793841104e6110c51d85171e5602f4017403f87f6120c03c80130c0900e61cf805700631c9435440118022068c8398f25006639f40188f21008e010401c803f07e210542058e031e46035c03c912303c9010e55587b50ba900fe02080311e4241cc79280110866068c04680431cc2014c01f8e0300c607d4871405381ae03c2021c03101d63c8201fc03920e63c9439a8e61029603ea01ccf2700623c840198e7d0022014c762803f0086016c01c8070807f41cc792808d00623c8400884330346010401f8e0307320fc420682231e45016e0dc8ce319ca11fc53a8f23087e1b641f683ad0a6e2a5a029c0f5158618fc3b940418022002c02d80411c06019c029811d1e45014e029801080cf103420a8f2308fe3c9a020c0af006639f40188f21008e41cc79280110866010403983f100f2181404780671e45023e1f880331cfa002c205843f1e4e1ec45d98e9d02020332039c0311e420304018807300663c8400881c70016023c791843f0db200b4066810102c5023e0198e7d008e02bc03c860520e63c9421983d500cf1ffc0ee8e9d00ce3c5c2af80fd1e55016e05780311e42016c701808f018201c2047c0331cfa00c4790804720e63c94008843307e201e4302860b20ea184c37e8f2308161234793405ba0e63c940188f210732004402d83f1081a105479182231e4d016e02d8e9d00ce3c5c0188f21006639f404980f51d8a02440dc86691e4601c41f9808e8127016c74e80671e2e024c78982bb1825024e02d8e9d00ce3c5c0188f21002200cc73e80930abe3cb41608f1f037e19a479180b7011f052c793406780160acc15782b51e3e3c4c79680930de1016e0188f21006639f4008823b0082380c0778e610e6a00cc73e80f320e63c9421983f1081a041c79140419fa6182c057803103e63c82018c0312046380c79583fd022d00c600881a3006639f4068803b026244ac34d4011a0e63c94794801108623c8c01887851e4100c679480b920e63c9400884311e4601040198e7d0062380c217800b0856398414a808f1d8a06f406640319e5202e48398f25002210c4791804100661034375804303821bb436c85c500621b547958ae7001a04e2021c033038e059a020cf2707e21bac01c8f20802302e479380110166380c02090231e41010605c8f27002200e61ff8f2a8023004479680671e3e068479490731e4a02340198e7d00160104701803b01ae04c406e860b00b6180c01c85ce8083004479680671e3e02e479481c70066002c02080970086016c2e781c102cd025e05c8f2900d23c8c0198785012d010606d80408087004479680671e3e06848398f25011a182432280cf0083157c78b401180ce3c7c0d090731e4a02340198e7d0582004479080431cc20104069812501a2037603180dc824b004479080b91e4e3ca43c28f2301ff0fe479540dda06e04c2021c0111e42338c6728e2514620e7a008c0671e3e0b040d080b91e4e41cc792808d00660ed401f8e03002201a4791842b1cc2010c04bc47d081a1ee2008d0731e4a023405c8f2700ce3c7c0d082c1007e380c00881c900870fc439a4011a0e63c9404680b91e4e019c78f81a1058200fc7018033076a004406980db1cc23c5c02587251e56025c353907500863c8c20685711de213e423e8c74812f41cc7928399006639f41dc84e50e0a3bc2008d0731e4a02340d082c1007e380c0198e7d21c642f443b862b21e219142158e610096037413f80cf15863c5c0088b43025e3c4a01fc0630802)))) (q (q (ReplayFast.packedGroup 6 0x36c458e404f810e022c1968e66809b1e34397876880930124025ca3b024e38e413e83508093010c22b84a300921da43b68751010e000c3ba85ed0fe2133429081d50e650126054800101121a2c0d487910e5e0b943488fed0cca1e043d587cf0b4e0d2c2aa811b1775010e3f48043008f128c6974043903e1ddc020881511621b84327872f0f3d010600187e8805b00b46974031809a05d2017c041006206a401740418062115c589402f80820094021859b0b721be4364802f1149010e02088550d8620b2020c89b09161ca444188a101aa2232018c89f163a164c2448025008605bc020892f023e1724230857d0b0e162c234846b08fa27ac1da87eb035600c4023801702b6354453d8e191695011e59d8af880872c7421e8d11169a06ac1da80311691010644f8b1d091205bc09a811f08fa165c1da8031004a2d2400b820f13d6378453d403f93e200945d3403b804a16e201cc4cd049e08642918bc0805f00bc5d3401d8aa614fc001801c806b0d140244023801a1a7200cc0191bc100462a180350022187c6bc8bb70746039a008c023007227ac008833105a600fc01d8a45167a2b2458e849d0bfa369c107836d16d6120434b403b80720b4c01f8553049200ec58e89eb1bca29ec011803900220cc424e85fd1b4e3fbc107836d0b2a45ac33e86870082291c52585470511010618083230902248a01fc03913d60044198803f036a381a011c03913d600441988023007f369c58e403b9202285c5528177157500462a982490a86002c00a803b1f862f4c2e0857b14fe13c4107803f06da008c0058f650022291449b8b6b1592095c36b403f8812064a01dcb69149100e601c82a3065e2d3a01cc0390c3e00941a09023066e0aaa01cc2d9007200fc04e803a807f176c2218b93027d00ee16c806b06821ae401e8279055500e62a9854308b6007613e801c806f0ca4151403582062c72019c53f03e200aa017c20f0155007e2f6853f0c3e2edc20483a3003d00b624e8b1c803f039c647401d86820b640504013a01a093a003c54701ca1c4465e400388ae007c0018579092e14fc2bd84f11ada00bc2128591044e28c444640058a7e15ec6c9400388ae14fc00f84970076007421284f1005e35b41e58003000a314c813400580720ca40034003803e115c29f801d09e21094001800513fe08f424b802f07960e8c1d384a3002600b419b8451083e00942808b5a805b16442c683050661001600f849708ae14fc00e83c5006e00142e183a70b22163400f84a30a7e109424b845709e235b401782270056083c51e856905c2122401285bd0df240341788856800714fc00e84f1003e125c22b802f1fc635b41e284250946004c002803b0b2200b401b85c300561aec0b187f9044e28f414f82970526000c0128568805b14fc00e84f1003e125c22b802f079610941d384a308ae3f8c009803b0b2200b435d817d02c604242c6402d805a115c0028591005601bc2e482ee803b007c24b84570a7e160426c801d0a1e00cc26e82268067135426c824708ae007c2c0801d002600cc01d80350ff2058c01c858909460cc452a81bb20cd00e624b853f0a1e16447ec82268067007c24b853f08ae007428784d900760564019801f02b205042c884d50072017c00a4039803e125c2518b22806b007c24b853f08ae007426c84d7074e128c01d80390fa200d41768015112d00e62c4853f0a1e13641d38171021e0534019cc53044d007600f84a3003a00cc29f84f900b2015401c8497111900e622b803b007100ce00e84d7003e125c25184570076230c02b8033007300ac32881908067007c251805d002e229a017ca1b0849007e00286a48027115c002803b0a7e164400984251ae616042c4857b00a20bdc3f1401388ae013c22e8082800b00145d9853f002645fc25985850a5e158a009c02f0846070c01b803b000a1f7400f8bb308ae0104009402f8b22001421181c3006e28c401d87dd096a070405f8553003e2ecc29f84570ac602d4261806b0c3e089434c816b0662074c0d8807b0d75007e002803b007245fc00f81c30fb9007e0028bb3084614fc8bf80cb038600dc00f80b500a6158a00fc53f0b2235e430f85ed0b56127c5e8802f044a08f424a83070fc500160028b77003e14fc0028dc3033645fc05a8562800b007c0028ac5126226744f98b5f03c62a0a00fc03308ae007c5d98423007614fc2c8856322fe11640e084c3006e011a019c01f0c5e06f416a80b5014a001426185ed114d007e5d9812a800b005c5d9801f095214fc019812b05aa45fc06581bd0386070405280a708ae130c34c8005016a01042b1400588ae005c81380250076187c0cc805d0df60f2c6af855f024600146318915091624a2019cbb3025614fc2da8bb30b220b540cd84570ac600ac22a84ab068e028a00fc01f0186031426080330073130c6024033803e00fc16f801f018a030c260803f0b9214fc2c885d5052e00ca00fc545007e0104021804b00a6115c22c84e1002716443a0853f038212d482e82971166154c6bc80390b0e007c123801280a714fc2c8861d09861d048bf8a0b052e4172025c03f0b2214fc021845700760e1c26181c1008f1df41bb40438846116401b404188ae108c00b80410e0a15c40404041802e14fc2c88c11008216d42c88741025600ac1a34041802e) (ReplayFast.packedGroup 6 0x150c279845b0bb6110c01081af007a00ec37883730aba05e426a8c4b03b201143b2403b88860d042a18591014500862a9827c80170b2c0054013963a23f40018ab1002608644e2401380262adc0108a1300921be436480031562013c559851f14bd00860098ab700062ac40278ab300c22712009c01308ae2a82009c003156223f402780510d162acc5098237138a08642d2852304fe13343d480210076004c55c80750cbe1a2436882631fea27e415a835b0a9e0132028c003156225e44e28051156e013c55988fd0dea1b3c3258d490d16284a028cab112f2013c559867b11f9013e0288ab7163a000c55889c5156a005401280490df21b240278ba680a3372458e404f843223f2010c4cd0a52169400986890da23fd462089f8801f000c58e800b801609045cc80d50017014c29f80031b4603a42b18557001e002c2e48591009e29fc00b8587004224c2027c53f00a6000c6d180e3017e002c03b869500a217242c88bab00ae0f1c277822f009e09440b240578a7e014c1c080031b4602ec27885871a2e188a029c00b000601dc2af85e50bc6070c25c400f86c2002e02885b1002a15ec29f84250b5e16a42d88331001e07840054051800614fc08a889e809f17246a64049801a0122000c00120c5013600090b8805f175c01383f1005e370c581402f9b8636ac5e9900b065e0daa013c023004e00bc33884a508ae2d3a017c02f0cfe2bf2017c003005e000c7fe8b4e805f16a45a74027804e01342e481ff005e227a026c02f018e227a017c003022100ae00188a0804f00ac013802f009727b4021c00313d500be013802f0083015453e402f88ae009c017820f002e2d22017d16b0c961c040254027804a009c4de89730aca25bc10780ab059629aa013c041004a00bc4b98565041e02ac01382cb16390106012802f12e606ac2dc86f9201a45ac10780ab002a009c2d8817f0e121c3c306402f93ba03dc42b402b8ce2000c57b40279336133c4c581ab0191008e5a8802308ae2bfa011c93300462d8c298802716ae253c4fa402780460fc401588a88047008c24e8b24804717b401380231481009e499802716ae2d744fa80130da200ba01dc2370a52004c10c8264805f0ccc59c402796ba24cc1f8853f2016092c5208b39032605da011c68b16a100063fb80230002009401388b08047008c40980031015008e00080250046009e36e91850091008e000802706ea0054017803b0fe202240458041102e008c37c868f14021e62020cd7900020094046808b20f202547a7403b811a022c01d402f811a022c02786f90d1e1b6c01787f100a200ee269853c805f013c37c868f010a188402b40278002014c0208025004e00bc6598788804f0004012802700a6013400d804300460164410402780820004026802700361e242ce80530075009e029804d0002008c01780270ef201661798058805f00040298023001a0104026802f102d009e10c821d0002014c011804d0e9e009c398405999ae1fc2017c2f3005e2fe43f8405380a61be43f686db0d1e22c402840578eea1cbc3cc405380a601560018a7a80a7000c37c868f0e5e27aa028c9f10e5e1e72026c04f0df21a3c026404f8002012e0128049805e16f2021cba70cc622c2000c7270ff6010c02480010b5a013c028804b011a022c0298349065a3d0c13b831f041209ea029c089011a014c1968ece80a72174046832d1ec5000653d8051009e1ecc1b681df0112023404380010f160d2c19d8ed31cea1a4c0c5863b147a205c45888208003014402787b306da02240468087069e3b4c73a8187030a3a1c77287870112022c50086910cca0d3c2d182e90152000408d404f80a2013c254804b00ae014c02a405780961d5c3c680890116018a029c0530112022c53d8a010d1e042c3a240538096014c13b8051009e111c3db87670f46016402b834904a631c202bc0890116015c19e40598f461d9c3db80890f160d2c19d80578d1e1a7c58a874e80a70144025805d0096022404580530eae018c3c6405380a2013c1eb80890116015c029836d0ef60d4c76440538112022c02940578112022c1a790071d91013e045805b009e015c0438e6d1a32014402580590116016c027805100be1e34033836d0ef60d4c7a54067865a3d1202fc04b00a2013c04580550112017c2d085df00c71da447282150e71017e3d7804f0116022450085df0d26167c31d805f0fe10156044808b0eae1d4c3b385df0b421d72027c04b0ec629ec02a804f0fe20224043808b067a1a4c116863b101622c41458cf71009017e2d5808d01161f9429e853b09962c742a28c93202a16fa02ac0510096015402e40598316016202ac5d900a901763b387a30112022c3bc88df0e9d013e028804f00a90166044808b00bd013e27d83ab00b6015c028804b0112022c027818b06a2016402e85d900bf1d9c3d1877911ca0874366881680bb022c7a484fd1e99016602d805700a2013c0c3804b06de06ec3fa810d08f62c72027c0870116013c42e8e68809f013c02c405b8096412a02cc5d90f6e1e8c1a5878a80af012c82583a10096057a02ac089011a022c3d9881114f6202c5008b8f0a75014e1968ec680a30144224911080a3014402981bb163a027c6d8405380960224046808b00a501460258089011a022c0288053a0963b2a028cc330e7e)) (q (ReplayFast.packedGroup 4 0x5c02486f90d9200345f986db0852195a001c5d70042006c0018b1d0fd600ca00dc011002e0104136802b001a003c55f8ca913d900660d48b1e802300840088a6b035229ea008c021001e004455781a915790046015802100320d1400b80490e02194c37b8fa50df21a3c806800d0a0a425c0148c6d0022068c15a80db0a961dc40004019805626540018019132d005e00b8b55164200ac07b8020802f00ac02486f90006005c10789eb201a45ac540400f803e00ac00780370035007e0158137001d006602486f90d92003426f818d174e007c01f400f806a00ac0078023004a00e400c80428073015401ac02b001e008c0108343169207a401a80250d3a1be43ee8a7d069205844f64035824200ae0108b2303522d3a010c89f0006228442b882f0042229c44f84a30bda228c44f868b00722192010c1190056227a00fc99b03de2d5200ec2f90029004628281c7069e04ca004cb1d111a004402486f9003e05fc00e870f000617241a28035146202b400481d7019a0ef404d823e803f003400189dd163e099c4c5401d8b522c8c2d88011802a003e008801d001e004606381210682150416c80ab20f2339a002c01f1a6200446cd832f000a170200fc01119e6402c00f8011001e14fc8ab85628023000c8058010803b00dc00e820b1726) (q (ReplayFast.packedGroup 3 0x27aa003c523000d00264688001801e00340018009005e008c0c6800b1b661b5c6da869701b6068c21d82b500ca0002007c003005e008c006835305f20dd401083450a8228ec0aa836d1ffa00c41ab400d8006402c0108a370352289a005c2e306a61a02004c003000a008400c8b4880070084015800300460024005800d03522d22006c003004e00ac00685250b3216e437c86c903a100360108003004600ac00480f7001a0084001802300560024165800b001e27b455f8a39132e2d4c02485e90df21c041a4900d0d1e194c1bc897714f90036015800f0039000e007802b002a00ac008800303de26f401580110006) (ReplayFast.packedGroup 2 0x600140048001157e000400488ff0026001c0008009142a000c010849d1b62271c2f6846100da2b02004c009005a000a004c0470005001e80580028003001c000804a800f001c001800113621a2c00540078012000c0178023001a001c00089f0801b003400089ee801b000c6e4800b8002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34046 : (runProg 6 (evenMask 217) (s34046,get4 s34046 0) p34046).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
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
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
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
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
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
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h46 h64 h76 h84 h87 h90 h93 h102 h104 h107 h109 h116 h117 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u110 := (R u46 Z2348 46)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u38 Z2356 38) 46) 62)
  have u48 := (R u62 (R u46 (R u38 Z2362 38) 46) 62)
  have u42 := (R u62 (R u46 (R u38 Z2365 38) 46) 62)
  have u14 := (R u62 (R u46 (R u38 Z2368 38) 46) 62)
  have good : Claims4 f s34046 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4648 u45 45) u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),(R (R Z5414 u90 90) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1833,Z6116,Z1833,Z1833⟩,⟨Z3333,Z6807,Z3333,Z3333⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4993 u14 14) u107 107),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1077,(R (R (R (R Z5562 u45 45) u93 93) u109 109) u117 117),Z1077,Z1077⟩,⟨Z2196,Z6292,Z2196,Z2196⟩,⟨Z3566,Z7103,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5120 u48 48) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1364 u28 28),(R Z5687 u48 48),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2623,Z6448,Z2623,Z2623⟩,⟨Z3864,Z7516,Z3864,Z3864⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z5245,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1637,Z5962,Z1637,Z1637⟩,⟨(R u121 Z2958 121),(R Z6648 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4331 u42 42),(R Z7792 u116 116),(R Z4331 u42 42),(R Z4331 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4719 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z887,(R Z5444 u42 42),Z887,Z887⟩,⟨(R (R Z1919 u102 102) u109 109),Z6172,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨Z3386,Z6833,Z3386,Z3386⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z5030 u14 14) u45 45) u109 109),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1121,(R Z5588 u42 42),Z1121,Z1121⟩,⟨(R u76 Z2286 76),Z6328,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3616,Z7224,Z3616,Z3616⟩⟩,⟨⟨(R u76 Z481 76),(R (R (R (R Z5157 u45 45) u84 84) u107 107) u109 109),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1390,(R (R (R (R Z5764 u42 42) u45 45) u109 109) u117 117),Z1390,Z1390⟩,⟨Z2669,Z6492,Z2669,Z2669⟩,⟨(R (R Z4082 u14 14) u42 42),(R Z7589 u28 28),(R (R Z4082 u14 14) u42 42),(R (R Z4082 u14 14) u42 42)⟩⟩,⟨⟨(R u7 Z713 7),(R Z5292 u48 48),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1678 1),Z5996,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z3030 57),(R Z6710 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4418 u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4927 u14 14) u42 42),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z943,(R (R Z5487 u45 45) u109 109),Z943,Z943⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6208,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3446,Z6865,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z322 71),(R Z5067 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),(R (R Z5627 u45 45) u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2453 u107 107) u109 109),Z6368,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3729,(R Z7290 u116 116),Z3729,Z3729⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5179 u84 84) u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u126 Z1541 126),(R (R Z5801 u48 48) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6554 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨(R (R (R Z4160 u45 45) u84 84) u109 109),Z7639,(R (R (R Z4160 u45 45) u84 84) u109 109),(R (R (R Z4160 u45 45) u84 84) u109 109)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5334 u90 90) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1752,Z6040,Z1752,Z1752⟩,⟨(R (R Z3119 u116 116) u128 128),Z6741,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R Z4486 u48 48)⟩⟩,⟨⟨⟨Z88,(R (R Z4952 u14 14) u93 93),Z88,Z88⟩,⟨Z989,(R Z5519 u93 93),Z989,Z989⟩,⟨Z2083,Z6246,Z2083,Z2083⟩,⟨Z3512,(R Z6961 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z363 71),(R Z5090 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,(R Z5666 u42 42),Z1235,Z1235⟩,⟨Z2564,Z6408,Z2564,Z2564⟩,⟨Z3809,(R Z7442 u116 116),Z3809,Z3809⟩⟩,⟨⟨(R u76 Z592 76),(R Z5206 u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1578,(R (R (R Z5834 u45 45) u109 109) u117 117),Z1578,Z1578⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6600,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,⟨(R Z4226 u48 48),(R Z7734 u28 28),(R Z4226 u48 48),(R Z4226 u48 48)⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z5376 u42 42) u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1790,Z6076,Z1790,Z1790⟩,⟨Z3257,Z6780,Z3257,Z3257⟩,(R Z4602 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4658 u48 48) u117 117),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z854 65),(R Z5425 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1846,Z6124,Z1846,Z1846⟩,⟨Z3353,Z6812,Z3353,Z3353⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4997 u14 14),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5567 u48 48) u93 93),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2242,Z6300,Z2242,Z2242⟩,⟨Z3574,Z7145,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5128 u42 42) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1372,Z5693,Z1372,Z1372⟩,⟨Z2635,Z6460,Z2635,Z2635⟩,⟨Z3880,(R (R Z7529 u28 28) u116 116),Z3880,Z3880⟩⟩,⟨⟨Z684,Z5256,Z684,Z684⟩,⟨Z1649,Z5970,Z1649,Z1649⟩,⟨(R u121 Z2962 121),Z6660,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4347,(R Z7815 u116 116),Z4347,Z4347⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4909 u14 14) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5467 u42 42),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u46 (R u38 Z1929 38) 46),Z6180,(R u46 (R u38 Z1929 38) 46),(R u46 (R u38 Z1929 38) 46)⟩,⟨Z3413,(R Z6841 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z5035 u14 14) u45 45) u109 109),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1126,Z5593,Z1126,Z1126⟩,⟨Z2401,Z6340,Z2401,Z2401⟩,⟨Z3633,(R Z7246 u116 116),Z3633,Z3633⟩⟩,⟨⟨Z509,(R (R Z5164 u84 84) u107 107),Z509,Z509⟩,⟨(R u76 Z1426 76),(R (R Z5769 u42 42) u48 48),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2676,Z6512,Z2676,Z2676⟩,⟨(R (R (R Z4092 u14 14) u45 45) u109 109),(R Z7594 u28 28),(R (R (R Z4092 u14 14) u45 45) u109 109),(R (R (R Z4092 u14 14) u45 45) u109 109)⟩⟩,⟨⟨(R u7 Z720 7),Z5305,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),Z6006,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z3045 121),Z6718,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4429 u42 42)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4935 u14 14),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z967 u84 84),(R Z5492 u48 48),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2019 71),Z6222,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3471,Z6870,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z329 71),(R Z5072 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1193,(R Z5633 u48 48),Z1193,Z1193⟩,⟨(R (R Z2503 u110 110) u128 128),Z6376,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3776,Z7334,Z3776,Z3776⟩⟩,⟨⟨(R u76 Z580 76),(R Z5186 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1553,(R (R (R Z5817 u45 45) u48 48) u109 109),Z1553,Z1553⟩,⟨Z2837,(R (R Z6564 u28 28) u116 116),Z2837,Z2837⟩,⟨(R Z4170 u84 84),Z7653,(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R Z5346 u90 90),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨(R Z1759 u102 102),Z6048,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6749,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R Z4498 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R Z4971 u14 14) u45 45) u93 93) u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R (R Z5528 u93 93) u117 117),Z1023,Z1023⟩,⟨(R u121 Z2117 121),(R Z6256 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3522,Z6973,Z3522,Z3522⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5096 u84 84),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u57 Z1248 57),(R Z5671 u42 42),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6418,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3823,Z7470,Z3823,Z3823⟩⟩,⟨⟨(R u76 Z596 76),Z5217,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1598,(R Z5845 u48 48),Z1598,Z1598⟩,⟨(R u57 Z2946 57),Z6614,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4263 u90 90),(R Z7745 u28 28),(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩,⟨⟨Z800,(R (R Z5384 u90 90) u107 107),Z800,Z800⟩,⟨Z1814,Z6090,Z1814,Z1814⟩,⟨(R Z3261 u128 128),Z6787,(R Z3261 u128 128),(R Z3261 u128 128)⟩,(R (R (R Z4623 u45 45) u48 48) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4671 u48 48),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z866,(R Z5430 u93 93),Z866,Z866⟩,⟨(R u104 Z1855 104),Z6136,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z3372,Z6822,Z3372,Z3372⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5015 u14 14) u42 42),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,(R Z5572 u93 93),Z1105,Z1105⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z6310 u28 28),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3593,(R Z7156 u116 116),Z3593,Z3593⟩⟩,⟨⟨Z440,(R Z5133 u84 84),Z440,Z440⟩,⟨Z1378,Z5700,Z1378,Z1378⟩,⟨Z2658,Z6468,Z2658,Z2658⟩,⟨Z3884,(R Z7562 u116 116),Z3884,Z3884⟩⟩,⟨⟨(R Z700 u110 110),(R Z5276 u42 42),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1657 u128 128),Z5978,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6670,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R Z4383 u42 42) u93 93),(R Z7828 u116 116),(R (R Z4383 u42 42) u93 93),(R (R Z4383 u42 42) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4914 u14 14) u48 48) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z919,(R (R (R Z5473 u45 45) u107 107) u109 109),Z919,Z919⟩,⟨(R u7 Z1990 7),Z6188,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3424,Z6853,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z306 7),(R Z5058 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),(R Z5611 u42 42),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2427 u45 45),Z6350,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3647,(R (R Z7255 u28 28) u116 116),Z3647,Z3647⟩⟩,⟨⟨Z519,(R (R (R Z5170 u45 45) u84 84) u109 109),Z519,Z519⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5785 u42 42) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2686,Z6532,Z2686,Z2686⟩,⟨(R Z4123 u84 84),Z7602,(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5319 u45 45) u90 90) u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1704 65),Z6018,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z3057 121),Z6724,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4442 u48 48)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4940 u14 14) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z973,Z5502,Z973,Z973⟩,⟨(R u104 Z2061 104),Z6230,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3493,(R Z6881 u116 116),Z3493,Z3493⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R (R Z5080 u45 45) u84 84) u90 90) u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1205 u56 56),(R Z5639 u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 Z2515 57),Z6390,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3786,(R (R Z7360 u28 28) u116 116),Z3786,Z3786⟩⟩,⟨⟨(R u76 Z584 76),(R Z5195 u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1558,(R (R (R Z5822 u45 45) u48 48) u109 109),Z1558,Z1558⟩,⟨(R Z2848 u56 56),Z6572,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R Z4191 u90 90),(R Z7690 u28 28),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩,⟨⟨(R (R (R Z784 u12 12) u14 14) u48 48),(R (R (R Z5355 u45 45) u90 90) u109 109),(R (R (R Z784 u12 12) u14 14) u48 48),(R (R (R Z784 u12 12) u14 14) u48 48)⟩,⟨(R Z1763 u102 102),Z6056,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u126 Z3206 126),Z6756,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R (R (R Z4560 u42 42) u45 45) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4979 u14 14),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,(R (R (R Z5547 u42 42) u93 93) u117 117),Z1046,Z1046⟩,⟨Z2171,Z6264,Z2171,Z2171⟩,⟨Z3531,(R Z6990 u116 116),Z3531,Z3531⟩⟩,⟨⟨Z387,(R (R (R Z5105 u42 42) u84 84) u93 93),Z387,Z387⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5676 u107 107) u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2607 u116 116),Z6426,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3833,(R Z7491 u28 28),Z3833,Z3833⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z5228 u48 48) u93 93),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1604 u87 87),Z5855,(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨(R u121 Z2950 121),Z6626,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R (R Z4281 u45 45) u90 90) u109 109),(R (R Z7752 u28 28) u116 116),(R (R (R Z4281 u45 45) u90 90) u109 109),(R (R (R Z4281 u45 45) u90 90) u109 109)⟩⟩,⟨⟨Z808,(R (R (R (R Z5393 u45 45) u90 90) u109 109) u117 117),Z808,Z808⟩,⟨Z1818,Z6098,Z1818,Z1818⟩,⟨Z3320,Z6793,Z3320,Z3320⟩,(R (R Z4631 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4694 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z879,Z5437,Z879,Z879⟩,⟨Z1871,Z6160,Z1871,Z1871⟩,⟨Z3378,(R Z6829 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z5020 u14 14) u42 42),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1114,(R Z5580 u93 93),Z1114,Z1114⟩,⟨Z2282,Z6318,Z2282,Z2282⟩,⟨Z3610,(R Z7200 u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5150 u42 42) u48 48) u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1386,(R (R Z5756 u42 42) u107 107),Z1386,Z1386⟩,⟨(R Z2663 u116 116),Z6484,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨(R (R Z4050 u14 14) u84 84),Z7581,(R (R Z4050 u14 14) u84 84),(R (R Z4050 u14 14) u84 84)⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z5287 u45 45) u109 109),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u1 Z1666 1),Z5988,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z3020 57),Z6698,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4399 u93 93),(R Z7849 u116 116),(R Z4399 u93 93),(R Z4399 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4919 u14 14) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z938,(R (R Z5482 u45 45) u109 109),Z938,Z938⟩,⟨(R u7 Z1996 7),Z6198,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3430,Z6859,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z5063 u42 42) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R Z5616 u42 42),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2449 u107 107) u109 109),Z6360,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3665,Z7275,Z3665,Z3665⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5174 u48 48) u84 84) u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5795 u45 45) u107 107) u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6542 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4139 u84 84),(R Z7616 u116 116),(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5330 u42 42) u90 90) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1736 u42 42),Z6026,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6731,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4473 u42 42)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4945 u14 14) u48 48) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z980,(R (R (R Z5513 u45 45) u93 93) u109 109),Z980,Z980⟩,⟨(R u104 Z2074 104),Z6238,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3503,Z6939,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u120 Z1223 120),Z5652,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2542 121),Z6398,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3801,(R Z7413 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5201 u48 48) u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1566,(R (R (R Z5828 u45 45) u109 109) u117 117),Z1566,Z1566⟩,⟨(R u120 Z2857 120),Z6588,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z4206,Z7714,Z4206,Z4206⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z5359 u90 90) u117 117),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1773,Z6066,Z1773,Z1773⟩,⟨Z3231,(R Z6762 u116 116),Z3231,Z3231⟩,(R (R (R Z4590 u45 45) u107 107) u109 109)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4984 u14 14) u48 48),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z5558 u93 93) u107 107),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2186,Z6280,Z2186,Z2186⟩,⟨Z3548,Z7046,Z3548,Z3548⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5114 u84 84) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,(R (R Z5681 u45 45) u109 109),Z1341,Z1341⟩,⟨(R Z2612 u116 116),Z6440,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3859,Z7505,Z3859,Z3859⟩⟩,⟨⟨Z626,(R Z5237 u42 42),Z626,Z626⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5954,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2954 121),Z6640,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4311 u90 90),Z7778,(R Z4311 u90 90),(R Z4311 u90 90)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5401 u48 48) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1826,Z6108,Z1826,Z1826⟩,⟨Z3324,Z6800,Z3324,Z3324⟩,(R (R (R Z4636 u45 45) u109 109) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4650 u48 48),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R Z5417 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1834,Z6118,Z1834,Z1834⟩,⟨Z3341,(R Z6808 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R Z4994 u14 14) u45 45) u109 109),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1079,(R (R (R Z5564 u45 45) u93 93) u109 109),Z1079,Z1079⟩,⟨Z2198,Z6294,Z2198,Z2198⟩,⟨Z3568,Z7121,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z421 65),(R Z5121 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1365 u28 28),(R Z5688 u48 48),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2629,Z6452,Z2629,Z2629⟩,⟨Z3866,Z7518,Z3866,Z3866⟩⟩,⟨⟨Z679,(R Z5249 u107 107),Z679,Z679⟩,⟨Z1638,Z5964,Z1638,Z1638⟩,⟨(R u121 Z2959 121),Z6650,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4334 u107 107),Z7799,(R Z4334 u107 107),(R Z4334 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4904 u14 14) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z897,(R Z5445 u107 107),Z897,Z897⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z6174,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨Z3388,Z6835,Z3388,Z3388⟩⟩,⟨⟨(R Z296 u102 102),(R (R (R Z5031 u14 14) u45 45) u109 109),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1123,(R Z5589 u107 107),Z1123,Z1123⟩,⟨(R u76 Z2287 76),Z6334,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3619,Z7240,Z3619,Z3619⟩⟩,⟨⟨Z484,(R (R (R Z5158 u48 48) u84 84) u107 107),Z484,Z484⟩,⟨Z1391,(R (R (R Z5766 u42 42) u45 45) u109 109),Z1391,Z1391⟩,⟨Z2670,(R Z6496 u28 28),Z2670,Z2670⟩,⟨(R (R Z4084 u14 14) u42 42),(R Z7590 u28 28),(R (R Z4084 u14 14) u42 42),(R (R Z4084 u14 14) u42 42)⟩⟩,⟨⟨(R u7 Z714 7),(R Z5296 u48 48),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1689 65),Z5998,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z3031 57),(R Z6712 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4419 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4929 u14 14) u45 45) u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z958,(R Z5488 u48 48),Z958,Z958⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6210,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3447,Z6866,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z324 71),(R Z5068 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1182,(R (R (R Z5628 u45 45) u109 109) u117 117),Z1182,Z1182⟩,⟨(R u104 Z2485 104),Z6370,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3754,(R Z7292 u116 116),Z3754,Z3754⟩⟩,⟨⟨(R u76 Z577 76),(R Z5181 u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u126 Z1542 126),(R Z5802 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2816 126),(R Z6558 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R Z4162 u48 48) u84 84),(R Z7646 u28 28),(R (R Z4162 u48 48) u84 84),(R (R Z4162 u48 48) u84 84)⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1753,Z6042,Z1753,Z1753⟩,⟨(R Z3120 u128 128),Z6744,(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4490⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4956 u14 14) u42 42),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z992 u28 28),(R (R Z5523 u93 93) u107 107),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u57 Z2097 57),Z6248,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3517,Z6964,Z3517,Z3517⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5092 u42 42) u84 84),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u57 Z1239 57),(R Z5667 u42 42),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2570,(R Z6410 u28 28),Z2570,Z2570⟩,⟨Z3818,(R Z7446 u28 28),Z3818,Z3818⟩⟩,⟨⟨(R u76 Z593 76),(R Z5207 u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1585,(R (R Z5837 u45 45) u109 109),Z1585,Z1585⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6602,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨(R Z4227 u48 48),(R Z7735 u28 28),(R Z4227 u48 48),(R Z4227 u48 48)⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5381 u42 42) u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1791,Z6078,Z1791,Z1791⟩,⟨(R Z3258 u128 128),Z6782,(R Z3258 u128 128),(R Z3258 u128 128)⟩,(R Z4603 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4659 u48 48) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R Z5426 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1849 104),Z6128,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z3355,Z6814,Z3355,Z3355⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5012 u14 14) u42 42) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5568 u48 48) u93 93) u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2250,Z6302,Z2250,Z2250⟩,⟨Z3575,(R Z7150 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5129 u84 84) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1373,Z5696,Z1373,Z1373⟩,⟨Z2637,Z6462,Z2637,Z2637⟩,⟨Z3881,(R Z7544 u116 116),Z3881,Z3881⟩⟩,⟨⟨Z686,(R (R (R Z5269 u42 42) u45 45) u109 109),Z686,Z686⟩,⟨(R Z1654 u128 128),Z5972,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2963 121),Z6664,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4367,Z7819,Z4367,Z4367⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4911 u14 14) u42 42) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5468 u42 42),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u38 Z1931 38),Z6182,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3415,(R Z6844 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z5036 u14 14) u48 48),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1127,(R Z5594 u117 117),Z1127,Z1127⟩,⟨(R (R Z2423 u45 45) u48 48),(R Z6342 u116 116),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3642,(R Z7250 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R (R Z5165 u45 45) u48 48) u84 84) u109 109),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1427,(R (R Z5772 u42 42) u48 48),Z1427,Z1427⟩,⟨Z2680,Z6520,Z2680,Z2680⟩,⟨(R (R Z4094 u14 14) u48 48),(R (R Z7595 u28 28) u116 116),(R (R Z4094 u14 14) u48 48),(R (R Z4094 u14 14) u48 48)⟩⟩,⟨⟨(R u7 Z722 7),(R Z5308 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),Z6008,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z3046 121),Z6719,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4431 u42 42)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4936 u14 14),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5493 u48 48),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u71 Z2021 71),Z6224,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3472,Z6878,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5075 u84 84) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1196,(R (R Z5634 u48 48) u117 117),Z1196,Z1196⟩,⟨Z2507,Z6378,Z2507,Z2507⟩,⟨Z3778,Z7337,Z3778,Z3778⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5188 u84 84) u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1554,(R (R (R Z5818 u45 45) u48 48) u109 109),Z1554,Z1554⟩,⟨Z2839,(R Z6566 u28 28),Z2839,Z2839⟩,⟨(R Z4171 u84 84),Z7657,(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩,⟨⟨(R (R (R Z780 u12 12) u14 14) u48 48),(R (R Z5348 u90 90) u117 117),(R (R (R Z780 u12 12) u14 14) u48 48),(R (R (R Z780 u12 12) u14 14) u48 48)⟩,⟨(R Z1760 u102 102),Z6050,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u126 Z3197 126),Z6750,(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4506⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4973 u14 14) u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1027,(R (R (R (R Z5543 u42 42) u45 45) u93 93) u109 109),Z1027,Z1027⟩,⟨(R u121 Z2119 121),Z6258,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3524,Z6978,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z368 71),(R Z5101 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1276 121),(R (R Z5673 u48 48) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6420,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3824,(R Z7472 u116 116),Z3824,Z3824⟩⟩,⟨⟨(R u76 Z597 76),(R Z5222 u93 93),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5846 u48 48),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u57 Z2947 57),Z6618,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4266 u90 90),(R (R Z7746 u28 28) u116 116),(R Z4266 u90 90),(R Z4266 u90 90)⟩⟩,⟨⟨(R u76 Z801 76),(R (R (R (R Z5390 u45 45) u48 48) u90 90) u109 109),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1815 u107 107),Z6092,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z3317,Z6789,Z3317,Z3317⟩,(R (R (R Z4624 u45 45) u48 48) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4679 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z873,(R Z5433 u42 42),Z873,Z873⟩,⟨(R u104 Z1857 104),Z6148,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z3373,Z6823,Z3373,Z3373⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5016 u14 14) u42 42),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1107,(R (R Z5573 u93 93) u117 117),Z1107,Z1107⟩,⟨Z2279,(R Z6312 u28 28),Z2279,Z2279⟩,⟨Z3594,(R Z7168 u116 116),Z3594,Z3594⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R Z5136 u84 84),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨Z1379,(R (R (R (R Z5753 u42 42) u45 45) u107 107) u109 109),Z1379,Z1379⟩,⟨(R Z2660 u116 116),Z6472,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3886,(R Z7568 u28 28),Z3886,Z3886⟩⟩,⟨⟨(R Z701 u110 110),(R Z5280 u107 107),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1658 u128 128),Z5980,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6672,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R (R Z4390 u45 45) u93 93) u109 109),Z7829,(R (R (R Z4390 u45 45) u93 93) u109 109),(R (R (R Z4390 u45 45) u93 93) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4915 u14 14) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z922,(R Z5475 u107 107),Z922,Z922⟩,⟨(R u7 Z1992 7),Z6192,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3425,(R Z6854 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z5059 u84 84) u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1137 7),(R Z5612 u42 42),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2435,Z6352,Z2435,Z2435⟩,⟨Z3649,Z7262,Z3649,Z3649⟩⟩,⟨⟨(R u76 Z520 76),(R (R (R Z5171 u45 45) u84 84) u109 109),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1458,(R (R (R Z5790 u45 45) u107 107) u109 109),Z1458,Z1458⟩,⟨(R Z2689 u56 56),(R Z6534 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨(R (R Z4127 u84 84) u90 90),(R Z7603 u116 116),(R (R Z4127 u84 84) u90 90),(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5323 u90 90) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1706,Z6020,Z1706,Z1706⟩,⟨(R u121 Z3059 121),Z6725,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4443 u48 48)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4942 u14 14) u42 42) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z974,(R Z5505 u117 117),Z974,Z974⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6232,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨Z3498,(R Z6883 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5081 u48 48) u84 84) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1206 u56 56),Z5642,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2518 57),Z6392,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3787,Z7364,Z3787,Z3787⟩⟩,⟨⟨(R u76 Z585 76),(R Z5196 u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1560,(R (R Z5823 u45 45) u109 109),Z1560,Z1560⟩,⟨(R Z2849 u56 56),Z6576,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨(R Z4199 u93 93),(R Z7693 u28 28),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z5356 u48 48) u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1764 u102 102),Z6060,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u126 Z3208 126),Z6757,(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R (R Z4562 u42 42) u48 48)⟩⟩,⟨⟨⟨Z141,(R (R Z4981 u14 14) u42 42),Z141,Z141⟩,⟨Z1047,(R (R Z5550 u42 42) u93 93),Z1047,Z1047⟩,⟨Z2177,Z6268,Z2177,Z2177⟩,⟨Z3534,(R (R Z6999 u28 28) u116 116),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z5107 u45 45) u84 84) u93 93) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5678 u107 107),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2608 u116 116),Z6428,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3835,Z7494,Z3835,Z3835⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R Z5229 u93 93),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R (R Z1605 u87 87) u93 93),(R Z5858 u117 117),(R (R Z1605 u87 87) u93 93),(R (R Z1605 u87 87) u93 93)⟩,⟨(R u121 Z2951 121),Z6628,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4286 u48 48) u90 90),(R Z7753 u28 28),(R (R Z4286 u48 48) u90 90),(R (R Z4286 u48 48) u90 90)⟩⟩,⟨⟨Z811,(R (R (R Z5395 u45 45) u90 90) u109 109),Z811,Z811⟩,⟨Z1820,Z6100,Z1820,Z1820⟩,⟨Z3321,Z6795,Z3321,Z3321⟩,(R (R Z4632 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4706,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z881,Z5438,Z881,Z881⟩,⟨(R u38 Z1874 38),(R Z6162 u116 116),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z3382,Z6830,Z3382,Z3382⟩⟩,⟨⟨Z287,(R (R (R (R Z5021 u14 14) u45 45) u107 107) u109 109),Z287,Z287⟩,⟨Z1116,(R (R Z5582 u93 93) u117 117),Z1116,Z1116⟩,⟨(R u76 Z2283 76),Z6320,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3613,Z7202,Z3613,Z3613⟩⟩,⟨⟨Z473,(R (R Z5151 u42 42) u84 84),Z473,Z473⟩,⟨Z1387,(R (R Z5759 u42 42) u107 107),Z1387,Z1387⟩,⟨(R Z2664 u116 116),(R Z6486 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R Z4062 u14 14),Z7584,(R Z4062 u14 14),(R Z4062 u14 14)⟩⟩,⟨⟨Z705,(R (R (R Z5288 u45 45) u109 109) u117 117),Z705,Z705⟩,⟨(R u1 Z1668 1),(R Z5990 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z3021 57),Z6700,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R Z4405 u93 93) u117 117),(R Z7851 u116 116),(R (R Z4405 u93 93) u117 117),(R (R Z4405 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4920 u14 14) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z940,(R (R Z5483 u45 45) u109 109),Z940,Z940⟩,⟨(R u7 Z1997 7),Z6200,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3441,Z6860,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5064 u84 84) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R (R Z5618 u48 48) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2450 u107 107) u109 109),(R Z6362 u28 28),(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,⟨Z3668,(R Z7276 u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5176 u48 48) u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5796 u48 48) u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6544 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z4142 u84 84),Z7627,(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5331 u90 90) u93 93) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1740,Z6028,Z1740,Z1740⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6733,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4474 u42 42)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4946 u14 14) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z982,(R (R Z5514 u48 48) u93 93),Z982,Z982⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6240,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z3505,Z6953,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5087 u84 84) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 Z1224 120),(R (R Z5663 u42 42) u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2547 121),Z6400,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3803,Z7416,Z3803,Z3803⟩⟩,⟨⟨(R u76 Z589 76),(R Z5202 u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1572,(R (R Z5830 u45 45) u109 109),Z1572,Z1572⟩,⟨(R u120 Z2859 120),Z6592,(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨(R Z4218 u107 107),(R Z7716 u116 116),(R Z4218 u107 107),(R Z4218 u107 107)⟩⟩,⟨⟨(R u76 Z791 76),(R (R (R Z5373 u42 42) u90 90) u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1787,Z6068,Z1787,Z1787⟩,⟨(R (R Z3232 u61 61) u64 64),Z6763,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R (R (R Z4592 u45 45) u107 107) u109 109)⟩⟩,⟨⟨⟨Z164,(R Z4985 u14 14),Z164,Z164⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R (R Z5559 u45 45) u48 48) u93 93) u109 109),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2187 u110 110),Z6284,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3550,Z7049,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z402 1),(R Z5115 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1355,(R (R Z5682 u45 45) u109 109),Z1355,Z1355⟩,⟨Z2613,(R Z6442 u116 116),Z2613,Z2613⟩,⟨Z3860,Z7506,Z3860,Z3860⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z5239 u45 45) u109 109),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5956,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2955 121),Z6642,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4315 u93 93),Z7779,(R Z4315 u93 93),(R Z4315 u93 93)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5402 u48 48) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1827,Z6110,Z1827,Z1827⟩,⟨Z3326,Z6802,Z3326,Z3326⟩,(R (R Z4643 u45 45) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4651 u48 48),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R (R (R Z5423 u45 45) u93 93) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1838,Z6120,Z1838,Z1838⟩,⟨Z3351,Z6810,Z3351,Z3351⟩⟩,⟨⟨Z194,(R (R Z4995 u14 14) u48 48),Z194,Z194⟩,⟨Z1082,(R (R (R Z5565 u45 45) u93 93) u109 109),Z1082,Z1082⟩,⟨Z2207,Z6296,Z2207,Z2207⟩,⟨Z3570,Z7124,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5123 u84 84) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1368,(R (R Z5689 u48 48) u117 117),Z1368,Z1368⟩,⟨Z2632,(R Z6454 u28 28),Z2632,Z2632⟩,⟨Z3868,(R Z7520 u116 116),Z3868,Z3868⟩⟩,⟨⟨Z680,(R (R Z5250 u45 45) u109 109),Z680,Z680⟩,⟨Z1640,Z5966,Z1640,Z1640⟩,⟨(R u121 Z2960 121),Z6652,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4342 u48 48),(R Z7801 u116 116),(R Z4342 u48 48),(R Z4342 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4905 u14 14) u84 84) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,Z5448,Z909,Z909⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),Z6176,(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨Z3390,(R Z6837 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R Z297 u102 102),(R (R (R (R Z5032 u14 14) u45 45) u109 109) u117 117),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1124,(R Z5591 u48 48),Z1124,Z1124⟩,⟨(R u76 Z2288 76),Z6336,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3620,Z7241,Z3620,Z3620⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z5159 u84 84) u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1392,(R (R (R Z5767 u42 42) u45 45) u109 109),Z1392,Z1392⟩,⟨Z2674,Z6500,Z2674,Z2674⟩,⟨(R (R Z4086 u14 14) u107 107),(R Z7591 u28 28),(R (R Z4086 u14 14) u107 107),(R (R Z4086 u14 14) u107 107)⟩⟩,⟨⟨(R u7 Z716 7),(R Z5297 u48 48),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),Z6002,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z3033 57),Z6714,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4420 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4930 u14 14) u48 48),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5489 u48 48),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u71 Z2016 71),Z6212,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3469,(R Z6867 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5069 u84 84) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1184,(R (R Z5630 u45 45) u109 109),Z1184,Z1184⟩,⟨(R u104 Z2489 104),Z6372,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3756,(R Z7322 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u76 Z578 76),(R Z5182 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u126 Z1546 126),(R Z5809 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2825,(R Z6560 u28 28),Z2825,Z2825⟩,⟨(R (R Z4163 u48 48) u84 84),(R Z7649 u28 28),(R (R Z4163 u48 48) u84 84),(R (R Z4163 u48 48) u84 84)⟩⟩,⟨⟨Z754,(R (R Z5342 u42 42) u90 90),Z754,Z754⟩,⟨Z1754,Z6044,Z1754,Z1754⟩,⟨(R Z3121 u116 116),Z6745,(R Z3121 u116 116),(R Z3121 u116 116)⟩,Z4491⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4958 u14 14) u45 45) u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z994 u28 28),(R (R (R Z5524 u45 45) u93 93) u109 109),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u57 Z2099 57),Z6252,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3519,(R Z6969 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5094 u45 45) u84 84) u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1242 57),(R (R Z5668 u42 42) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2576,(R Z6412 u28 28),Z2576,Z2576⟩,⟨Z3821,Z7455,Z3821,Z3821⟩⟩,⟨⟨(R u76 Z594 76),(R Z5213 u107 107),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1586,(R Z5838 u48 48),Z1586,Z1586⟩,⟨(R u57 Z2939 57),Z6606,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4240 u117 117),(R (R Z7739 u28 28) u116 116),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩,⟨⟨Z798,(R (R (R (R Z5382 u45 45) u90 90) u107 107) u109 109),Z798,Z798⟩,⟨Z1794,Z6080,Z1794,Z1794⟩,⟨(R Z3259 u128 128),Z6785,(R Z3259 u128 128),(R Z3259 u128 128)⟩,(R (R Z4607 u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4666 u48 48),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z859,(R (R Z5427 u93 93) u117 117),Z859,Z859⟩,⟨(R u104 Z1851 104),(R Z6130 u28 28),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z3357,(R Z6816 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R (R Z5013 u14 14) u42 42) u45 45) u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5570 u48 48) u93 93),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R (R Z2264 u12 12) u42 42) u48 48),Z6304,(R (R (R Z2264 u12 12) u42 42) u48 48),(R (R (R Z2264 u12 12) u42 42) u48 48)⟩,⟨Z3589,Z7154,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5131 u48 48) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1375,Z5697,Z1375,Z1375⟩,⟨Z2652,Z6464,Z2652,Z2652⟩,⟨Z3882,Z7548,Z3882,Z3882⟩⟩,⟨⟨Z689,(R (R Z5270 u42 42) u48 48),Z689,Z689⟩,⟨(R Z1655 u128 128),Z5974,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2964 121),(R Z6666 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4371 u93 93),(R Z7821 u116 116),(R Z4371 u93 93),(R Z4371 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4912 u14 14) u84 84) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5469 u42 42) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u46 (R u38 Z1933 38) 46),Z6184,(R u46 (R u38 Z1933 38) 46),(R u46 (R u38 Z1933 38) 46)⟩,⟨Z3417,(R Z6845 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z5053 u14 14) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1128,(R (R Z5608 u42 42) u107 107),Z1128,Z1128⟩,⟨(R (R Z2425 u45 45) u48 48),(R Z6344 u116 116),(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨Z3644,(R Z7253 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5167 u45 45) u84 84) u109 109),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u76 Z1430 76),(R (R Z5773 u42 42) u48 48),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2681,Z6524,Z2681,Z2681⟩,⟨(R Z4102 u14 14),(R Z7596 u28 28),(R Z4102 u14 14),(R Z4102 u14 14)⟩⟩,⟨⟨(R u7 Z723 7),(R Z5309 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),Z6014,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z3048 121),Z6720,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4938 u14 14) u90 90) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z969 u87 87),(R Z5495 u117 117),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u71 Z2022 71),(R Z6226 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3473,(R Z6879 u116 116),Z3473,Z3473⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z5076 u84 84) u90 90),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1199,(R Z5636 u48 48),Z1199,Z1199⟩,⟨(R u57 Z2509 57),Z6380,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3780,(R Z7351 u116 116),Z3780,Z3780⟩⟩,⟨⟨(R u76 Z582 76),(R Z5192 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1555,(R (R (R (R Z5819 u45 45) u48 48) u109 109) u117 117),Z1555,Z1555⟩,⟨Z2840,(R Z6568 u28 28),Z2840,Z2840⟩,⟨(R Z4182 u84 84),(R Z7658 u116 116),(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R (R Z5353 u42 42) u90 90),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R Z1761 u102 102),Z6052,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u126 Z3199 126),Z6751,(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4510⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4975 u14 14) u93 93) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,(R (R (R Z5544 u42 42) u48 48) u93 93),Z1032,Z1032⟩,⟨(R (R Z2131 u107 107) u109 109),Z6260,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3525,Z6979,Z3525,Z3525⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z5102 u84 84) u93 93),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u121 Z1277 121),(R Z5674 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6422,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3825,(R Z7484 u116 116),Z3825,Z3825⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z5225 u42 42) u93 93),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R Z1601 u87 87) u93 93),(R (R Z5848 u48 48) u117 117),(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6620,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4267 u90 90),(R Z7750 u28 28),(R Z4267 u90 90),(R Z4267 u90 90)⟩⟩,⟨⟨(R u76 Z803 76),(R (R (R Z5391 u45 45) u90 90) u109 109),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1816 u107 107),(R Z6094 u116 116),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z3318,Z6790,Z3318,Z3318⟩,(R (R Z4627 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4687,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z875,(R (R Z5435 u45 45) u109 109),Z875,Z875⟩,⟨(R u104 Z1862 104),Z6154,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z3375,Z6825,Z3375,Z3375⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5017 u14 14) u42 42) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,(R Z5576 u93 93),Z1108,Z1108⟩,⟨Z2280,Z6314,Z2280,Z2280⟩,⟨Z3596,(R Z7170 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R (R (R Z462 u12 12) u14 14) u42 42),(R Z5137 u84 84),(R (R (R Z462 u12 12) u14 14) u42 42),(R (R (R Z462 u12 12) u14 14) u42 42)⟩,⟨Z1381,(R (R (R Z5754 u42 42) u48 48) u107 107),Z1381,Z1381⟩,⟨(R Z2661 u116 116),Z6478,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨(R Z3935 u42 42),(R Z7576 u116 116),(R Z3935 u42 42),(R Z3935 u42 42)⟩⟩,⟨⟨(R Z702 u110 110),(R (R (R Z5285 u45 45) u48 48) u109 109),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1659,Z5982,Z1659,Z1659⟩,⟨Z3018,Z6692,Z3018,Z3018⟩,⟨(R (R (R Z4392 u45 45) u93 93) u109 109),(R Z7830 u116 116),(R (R (R Z4392 u45 45) u93 93) u109 109),(R (R (R Z4392 u45 45) u93 93) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4916 u14 14) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z924,(R Z5476 u107 107),Z924,Z924⟩,⟨(R u7 Z1993 7),(R Z6194 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3427,Z6856,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z314 7),(R Z5060 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),(R (R Z5613 u42 42) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2437,Z6354,Z2437,Z2437⟩,⟨Z3651,(R Z7270 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5172 u48 48) u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1461,(R (R (R Z5791 u45 45) u107 107) u109 109),Z1461,Z1461⟩,⟨Z2735,(R Z6536 u28 28),Z2735,Z2735⟩,⟨(R Z4130 u84 84),Z7614,(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩,⟨⟨(R u71 Z739 71),(R Z5326 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1712,(R Z6022 u116 116),Z1712,Z1712⟩,⟨Z3071,Z6727,Z3071,Z3071⟩,(R Z4453 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4943 u14 14) u90 90) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z976,Z5508,Z976,Z976⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6234,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z3500,Z6909,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5082 u84 84) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1207 u56 56),(R Z5648 u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 Z2535 121),(R Z6394 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3789,Z7404,Z3789,Z3789⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5198 u42 42) u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1563,(R (R (R Z5824 u45 45) u109 109) u117 117),Z1563,Z1563⟩,⟨(R Z2850 u56 56),Z6580,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨(R Z4200 u93 93),(R (R Z7695 u28 28) u116 116),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩,⟨⟨Z787,(R Z5357 u90 90),Z787,Z787⟩,⟨Z1765,(R Z6062 u28 28),Z1765,Z1765⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),Z6760,(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩,(R Z4566 u42 42)⟩⟩,⟨⟨⟨Z160,(R (R Z4982 u14 14) u107 107),Z160,Z160⟩,⟨Z1049,(R (R (R (R Z5551 u45 45) u93 93) u107 107) u109 109),Z1049,Z1049⟩,⟨(R Z2183 u110 110),Z6272,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3545,Z7003,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5109 u84 84) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5679 u107 107),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2610 u116 116),Z6434,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3854,Z7497,Z3854,Z3854⟩⟩,⟨⟨(R (R Z623 u14 14) u45 45),(R (R Z5231 u93 93) u117 117),(R (R Z623 u14 14) u45 45),(R (R Z623 u14 14) u45 45)⟩,⟨Z1606,(R Z5859 u117 117),Z1606,Z1606⟩,⟨(R u121 Z2952 121),Z6632,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4291 u90 90),(R Z7763 u28 28),(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5396 u45 45) u90 90) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1821,Z6104,Z1821,Z1821⟩,⟨Z3322,(R Z6796 u28 28),Z3322,Z3322⟩,(R (R (R Z4633 u45 45) u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4707,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,(R Z5439 u117 117),Z882,Z882⟩,⟨(R u38 Z1877 38),Z6168,(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨Z3384,Z6831,Z3384,Z3384⟩⟩,⟨⟨Z290,(R (R (R Z5022 u14 14) u48 48) u107 107),Z290,Z290⟩,⟨Z1118,(R (R Z5583 u93 93) u117 117),Z1118,Z1118⟩,⟨(R u76 Z2284 76),Z6322,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3614,(R Z7217 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z5152 u42 42) u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1388,(R (R (R (R Z5761 u42 42) u45 45) u48 48) u109 109),Z1388,Z1388⟩,⟨Z2665,(R Z6488 u116 116),Z2665,Z2665⟩,⟨(R Z4074 u14 14),(R Z7586 u116 116),(R Z4074 u14 14),(R Z4074 u14 14)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5290 u45 45) u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),(R Z5992 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z3022 57),(R Z6704 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4407 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4921 u14 14) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z941,(R (R (R Z5484 u45 45) u109 109) u117 117),Z941,Z941⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6202,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3443,(R Z6861 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5065 u45 45) u84 84) u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5625 u45 45) u48 48) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2451 u109 109),(R Z6364 u28 28),(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3703,Z7287,Z3703,Z3703⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5177 u48 48) u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5797 u48 48) u107 107),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6546 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R (R Z4150 u42 42) u84 84),(R Z7628 u116 116),(R (R Z4150 u42 42) u84 84),(R (R Z4150 u42 42) u84 84)⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z5332 u45 45) u90 90) u93 93) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1741,Z6030,Z1741,Z1741⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6738 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4948 u14 14) u90 90) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z983,(R Z5515 u93 93),Z983,Z983⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6242,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3506,Z6955,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5088 u84 84) u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 Z1228 120),(R (R (R Z5664 u42 42) u45 45) u109 109),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 Z2548 121),Z6402,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3805,(R Z7421 u116 116),Z3805,Z3805⟩⟩,⟨⟨(R u76 Z590 76),(R Z5203 u90 90),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1574,(R (R Z5831 u45 45) u109 109),Z1574,Z1574⟩,⟨(R (R Z2877 u87 87) u117 117),(R Z6594 u116 116),(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩,⟨(R Z4219 u107 107),(R Z7728 u116 116),(R Z4219 u107 107),(R Z4219 u107 107)⟩⟩,⟨⟨Z794,(R (R (R (R Z5374 u42 42) u45 45) u90 90) u109 109),Z794,Z794⟩,⟨Z1788,Z6070,Z1788,Z1788⟩,⟨(R (R Z3233 u61 61) u64 64),Z6768,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R (R Z4594 u48 48) u107 107)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4987 u14 14) u117 117),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z5560 u45 45) u93 93) u109 109),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R Z2188 u110 110),(R Z6286 u116 116),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3563,(R Z7097 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z5117 u42 42) u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1358,(R (R Z5685 u45 45) u109 109),Z1358,Z1358⟩,⟨Z2619,(R Z6444 u116 116),Z2619,Z2619⟩,⟨Z3861,Z7508,Z3861,Z3861⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z5241,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5958,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2956 121),Z6644,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4319,(R Z7780 u116 116),Z4319,Z4319⟩⟩,⟨⟨(R u65 Z843 65),(R Z5407 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1828,Z6112,Z1828,Z1828⟩,⟨Z3328,(R Z6804 u116 116),Z3328,Z3328⟩,(R (R Z4644 u45 45) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4654 u48 48),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R (R Z5424 u48 48) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z1845 104),Z6122,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z3352,Z6811,Z3352,Z3352⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4996 u14 14),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,(R (R Z5566 u48 48) u93 93),Z1088,Z1088⟩,⟨Z2208,Z6298,Z2208,Z2208⟩,⟨Z3572,Z7139,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z424 65),(R Z5126 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1369,(R Z5692 u48 48),Z1369,Z1369⟩,⟨Z2634,(R Z6456 u28 28),Z2634,Z2634⟩,⟨Z3875,(R Z7522 u28 28),Z3875,Z3875⟩⟩,⟨⟨Z683,Z5253,Z683,Z683⟩,⟨Z1643,Z5968,Z1643,Z1643⟩,⟨(R u121 Z2961 121),Z6658,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4343 u48 48),(R Z7813 u116 116),(R Z4343 u48 48),(R Z4343 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4906 u14 14) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5465 u42 42) u45 45) u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6178,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z3412,(R Z6840 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R Z298 u102 102),(R (R (R Z5034 u14 14) u45 45) u109 109),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1125,Z5592,Z1125,Z1125⟩,⟨(R Z2289 u107 107),Z6338,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3632,Z7244,Z3632,Z3632⟩⟩,⟨⟨Z493,(R (R Z5160 u84 84) u107 107),Z493,Z493⟩,⟨Z1393,(R (R Z5768 u42 42) u48 48),Z1393,Z1393⟩,⟨Z2675,Z6508,Z2675,Z2675⟩,⟨(R (R (R Z4091 u14 14) u45 45) u109 109),(R Z7593 u28 28),(R (R (R Z4091 u14 14) u45 45) u109 109),(R (R (R Z4091 u14 14) u45 45) u109 109)⟩⟩,⟨⟨(R u7 Z719 7),Z5302,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),Z6004,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z3034 57),Z6715,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4422⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4931 u14 14),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5490 u48 48) u117 117),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u71 Z2018 71),Z6218,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3470,Z6868,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z327 71),(R Z5071 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1187,(R (R Z5631 u45 45) u109 109),Z1187,Z1187⟩,⟨(R u104 Z2498 104),Z6374,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3757,(R Z7333 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R u76 Z579 76),(R Z5185 u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5813 u107 107) u117 117),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2836,(R (R Z6562 u28 28) u116 116),Z2836,Z2836⟩,⟨(R Z4167 u84 84),(R (R Z7650 u28 28) u116 116),(R Z4167 u84 84),(R Z4167 u84 84)⟩⟩,⟨⟨Z758,(R (R (R Z5344 u45 45) u90 90) u109 109),Z758,Z758⟩,⟨Z1758,Z6046,Z1758,Z1758⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6746 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,Z4494⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4970 u14 14) u93 93) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z996 u28 28),(R Z5527 u93 93),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R (R Z2105 u42 42) u45 45),(R Z6254 u28 28),(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,⟨Z3521,(R Z6972 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5095 u48 48) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1245 57),(R Z5670 u42 42),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6416,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3822,(R Z7466 u116 116),Z3822,Z3822⟩⟩,⟨⟨(R u76 Z595 76),Z5216,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1589,(R Z5842 u48 48),Z1589,Z1589⟩,⟨(R u57 Z2941 57),Z6608,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4251,(R Z7741 u28 28),Z4251,Z4251⟩⟩,⟨⟨Z799,(R (R (R Z5383 u48 48) u90 90) u107 107),Z799,Z799⟩,⟨(R Z1813 u107 107),Z6086,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z3260 u128 128),Z6786,(R Z3260 u128 128),(R Z3260 u128 128)⟩,(R Z4618 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4670 u48 48),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,(R Z5429 u93 93),Z864,Z864⟩,⟨Z1853,Z6134,Z1853,Z1853⟩,⟨Z3359,Z6818,Z3359,Z3359⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5014 u14 14) u42 42) u48 48),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,(R (R Z5571 u48 48) u93 93),Z1103,Z1103⟩,⟨(R (R Z2266 u12 12) u42 42),Z6308,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3591,Z7155,Z3591,Z3591⟩⟩,⟨⟨Z436,(R Z5132 u84 84),Z436,Z436⟩,⟨Z1376,(R Z5698 u117 117),Z1376,Z1376⟩,⟨Z2657,Z6466,Z2657,Z2657⟩,⟨Z3883,(R Z7550 u116 116),Z3883,Z3883⟩⟩,⟨⟨Z692,(R Z5271 u42 42),Z692,Z692⟩,⟨(R Z1656 u128 128),Z5976,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6668 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4374 u93 93),Z7827,(R Z4374 u93 93),(R Z4374 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z4913 u14 14) u45 45) u84 84) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,(R Z5472 u42 42),Z917,Z917⟩,⟨Z1977,Z6186,Z1977,Z1977⟩,⟨Z3422,(R (R Z6846 u28 28) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z5057 u84 84) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5609 u42 42) u45 45) u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2426 u48 48),Z6348,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3645,(R Z7254 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R (R Z5168 u45 45) u84 84) u109 109) u117 117),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u76 Z1439 76),(R Z5778 u42 42),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2682,(R Z6528 u116 116),Z2682,Z2682⟩,⟨(R Z4114 u14 14),Z7598,(R Z4114 u14 14),(R Z4114 u14 14)⟩⟩,⟨⟨(R u7 Z725 7),Z5312,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),Z6016,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z3055 121),Z6723,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4435 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4939 u14 14) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z971,Z5498,Z971,Z971⟩,⟨(R u71 Z2023 71),(R Z6228 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3489,Z6880,Z3489,Z3489⟩⟩,⟨⟨Z334,(R (R (R Z5078 u42 42) u84 84) u90 90),Z334,Z334⟩,⟨Z1203,(R Z5637 u48 48),Z1203,Z1203⟩,⟨(R u57 Z2512 57),Z6386,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3783,(R Z7356 u28 28),Z3783,Z3783⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z5194 u90 90) u93 93),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1557,(R (R (R Z5821 u45 45) u48 48) u109 109),Z1557,Z1557⟩,⟨Z2842,Z6570,Z2842,Z2842⟩,⟨(R Z4187 u84 84),(R Z7676 u116 116),(R Z4187 u84 84),(R Z4187 u84 84)⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R Z5354 u90 90) u107 107),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1762,Z6054,Z1762,Z1762⟩,⟨(R u126 Z3204 126),Z6753,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R Z4555 u42 42) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4978 u14 14) u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,(R (R Z5545 u42 42) u93 93),Z1044,Z1044⟩,⟨Z2164,Z6262,Z2164,Z2164⟩,⟨Z3528,Z6988,Z3528,Z3528⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z5103 u84 84) u93 93),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5675 u107 107),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2596,Z6424,Z2596,Z2596⟩,⟨Z3830,Z7490,Z3830,Z3830⟩⟩,⟨⟨Z599,(R (R (R Z5227 u45 45) u93 93) u109 109),Z599,Z599⟩,⟨(R (R Z1603 u87 87) u93 93),(R Z5853 u117 117),(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,⟨(R u121 Z2949 121),(R Z6622 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4278 u90 90) u107 107),(R Z7751 u28 28),(R (R Z4278 u90 90) u107 107),(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨Z804,(R (R (R Z5392 u45 45) u90 90) u109 109),Z804,Z804⟩,⟨(R Z1817 u107 107),(R Z6096 u116 116),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z3319,(R Z6791 u116 116),Z3319,Z3319⟩,(R (R Z4630 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4691,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z877,(R Z5436 u48 48),Z877,Z877⟩,⟨(R Z1868 u116 116),Z6158,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z3376,(R Z6827 u116 116),Z3376,Z3376⟩⟩,⟨⟨Z247,(R (R Z5019 u14 14) u42 42),Z247,Z247⟩,⟨Z1113,(R (R Z5577 u93 93) u117 117),Z1113,Z1113⟩,⟨(R u76 Z2281 76),Z6316,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3609,Z7195,Z3609,Z3609⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5148 u42 42) u84 84) u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1384,(R (R Z5755 u42 42) u107 107),Z1384,Z1384⟩,⟨(R Z2662 u116 116),Z6480,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨(R Z3947 u48 48),(R Z7578 u28 28),(R Z3947 u48 48),(R Z3947 u48 48)⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5286 u45 45) u109 109),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u1 Z1663 1),Z5984,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z3019 57),(R Z6694 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R Z4394 u48 48) u93 93),(R Z7832 u116 116),(R (R Z4394 u48 48) u93 93),(R (R Z4394 u48 48) u93 93)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4917 u14 14) u84 84) u117 117),Z35,Z35⟩,⟨Z926,(R (R (R Z5481 u45 45) u48 48) u109 109),Z926,Z926⟩,⟨(R u7 Z1995 7),(R Z6196 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3428,Z6857,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z316 7),(R Z5061 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),(R Z5615 u42 42),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2448 u107 107) u109 109),Z6356,(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,⟨Z3663,Z7274,Z3663,Z3663⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z5173 u48 48) u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1464,(R (R (R (R Z5792 u45 45) u107 107) u109 109) u117 117),Z1464,Z1464⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6538 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R (R Z4134 u84 84) u93 93),Z7615,(R (R Z4134 u84 84) u93 93),(R (R Z4134 u84 84) u93 93)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5328 u90 90) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u38 Z1724 38),(R Z6024 u116 116),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6729 u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,Z4467⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z4944 u14 14) u45 45) u90 90) u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z977,(R (R Z5511 u42 42) u93 93),Z977,Z977⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6236,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3501,Z6920,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5083 u84 84) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1222,(R Z5649 u117 117),Z1222,Z1222⟩,⟨(R u121 Z2541 121),(R Z6396 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3800,Z7412,Z3800,Z3800⟩⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5200 u45 45) u90 90) u109 109),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1564,(R (R Z5827 u45 45) u109 109),Z1564,Z1564⟩,⟨(R u120 Z2856 120),Z6586,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z4203,(R Z7703 u116 116),Z4203,Z4203⟩⟩,⟨⟨Z788,(R Z5358 u90 90),Z788,Z788⟩,⟨Z1770,(R Z6064 u28 28),Z1770,Z1770⟩,⟨Z3211,Z6761,Z3211,Z3211⟩,(R (R Z4575 u42 42) u117 117)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4983 u14 14) u45 45) u109 109),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R (R Z5552 u48 48) u93 93) u107 107),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R Z2185 u110 110),Z6278,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3547,(R Z7020 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5680 u45 45) u48 48) u109 109),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2611,Z6436,Z2611,Z2611⟩,⟨Z3858,(R Z7499 u116 116),Z3858,Z3858⟩⟩,⟨⟨(R Z625 u45 45),(R Z5233 u93 93),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1614,(R Z5871 u117 117),Z1614,Z1614⟩,⟨(R u121 Z2953 121),Z6638,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4307 u90 90),(R (R Z7764 u28 28) u116 116),(R Z4307 u90 90),(R Z4307 u90 90)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5397 u48 48) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1822,Z6106,Z1822,Z1822⟩,⟨Z3323,Z6799,Z3323,Z3323⟩,(R (R (R Z4635 u45 45) u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4715 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z885,Z5441,Z885,Z885⟩,⟨(R Z1897 u45 45),Z6170,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z3385,Z6832,Z3385,Z3385⟩⟩,⟨⟨Z294,(R (R (R (R Z5029 u14 14) u45 45) u48 48) u109 109),Z294,Z294⟩,⟨Z1119,(R Z5586 u93 93),Z1119,Z1119⟩,⟨Z2285,Z6324,Z2285,Z2285⟩,⟨Z3615,Z7218,Z3615,Z3615⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5156 u42 42) u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1389,(R (R (R Z5762 u42 42) u45 45) u109 109),Z1389,Z1389⟩,⟨Z2668,Z6490,Z2668,Z2668⟩,⟨(R Z4076 u14 14),(R Z7588 u28 28),(R Z4076 u14 14),(R Z4076 u14 14)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5291 u45 45) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1677 1),Z5994,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z3029 57),Z6708,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4923 u14 14) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z942,(R (R Z5486 u45 45) u109 109),Z942,Z942⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6206,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3445,Z6863,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5066 u48 48) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R (R Z5626 u45 45) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2452 u107 107),Z6366,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3725,(R Z7288 u116 116),Z3725,Z3725⟩⟩,⟨⟨(R u76 Z575 76),(R Z5178 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5798 u48 48) u107 107) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6548 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨(R (R Z4154 u84 84) u107 107),Z7636,(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5333 u48 48) u90 90) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1746,Z6036,Z1746,Z1746⟩,⟨(R (R Z3118 u116 116) u128 128),Z6740,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R Z4480 u107 107)⟩⟩,⟨⟨⟨Z87,(R (R Z4951 u14 14) u90 90),Z87,Z87⟩,⟨Z986,(R (R Z5517 u93 93) u117 117),Z986,Z986⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6244,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z3509,Z6960,Z3509,Z3509⟩⟩,⟨⟨(R u71 Z362 71),(R Z5089 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5665 u42 42) u48 48),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2560,Z6404,Z2560,Z2560⟩,⟨Z3806,Z7437,Z3806,Z3806⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z5204 u90 90) u117 117),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1577,(R (R (R Z5833 u45 45) u109 109) u117 117),Z1577,Z1577⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6596 u116 116),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨(R (R Z4224 u45 45) u109 109),(R Z7732 u116 116),(R (R Z4224 u45 45) u109 109),(R (R Z4224 u45 45) u109 109)⟩⟩,⟨⟨(R u76 Z795 76),(R (R (R Z5375 u42 42) u48 48) u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1789,Z6074,Z1789,Z1789⟩,⟨(R (R Z3234 u61 61) u64 64),Z6772,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R (R Z4596 u48 48) u107 107)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4992 u14 14) u42 42),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1076,(R (R (R Z5561 u45 45) u93 93) u109 109),Z1076,Z1076⟩,⟨Z2194,(R Z6288 u116 116),Z2194,Z2194⟩,⟨Z3564,Z7100,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5119 u45 45) u84 84) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1363 u28 28),(R (R Z5686 u45 45) u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2620,Z6446,Z2620,Z2620⟩,⟨Z3862,Z7515,Z3862,Z3862⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5243 u117 117),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1633,Z5960,Z1633,Z1633⟩,⟨(R u121 Z2957 121),(R Z6646 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4322,Z7791,Z4322,Z4322⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5413 u90 90) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1832,Z6114,Z1832,Z1832⟩,⟨Z3331,Z6806,Z3331,Z3331⟩,(R (R Z4646 u45 45) u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34046 ok34046)
