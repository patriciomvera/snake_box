import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s24914 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9328967780) (lf 57349) (lf 57349)) (node (lf 88859811120685952352403462) (lf 1144037459111002208) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040845519) (lf 999900282413105174) (lf 16040845519) (lf 16040845519)) (lf 3375389)) (node (node (lf 352267) (lf 85769021341724) (lf 352267) (lf 352267)) (node (lf 16040452263) (lf 1103473178237517846) (lf 16040452263) (lf 16040452263)) (node (lf 1843421) (lf 8191327237512327004198) (lf 1843421) (lf 1843421)) (lf 3539277)) (node (node (lf 12013707411) (lf 864785694508711980) (lf 12013707411) (lf 12013707411)) (node (lf 846779546229620890) (lf 134702523826218) (lf 846779546229620890) (lf 846779546229620890)) (lf 893029) (lf 3383707)) (node (node (lf 86322065875085) (lf 102261695742010) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 7674584199774221926408) (lf 15235375299) (lf 15235375299)) (lf 1007675) (lf 954863185889493046))) (node (node (node (lf 1204359) (lf 139647037456504) (lf 1204359) (lf 1204359)) (node (lf 102815948431523) (lf 1103466580228128776) (lf 102815948431523) (lf 102815948431523)) (node (lf 1745107) (lf 765702099425329184) (lf 1745107) (lf 1745107)) (lf 3408169)) (node (node (lf 774704907479523466) (lf 100062269456424) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1466419) (lf 1103473178505953306) (lf 1466419) (lf 1466419)) (lf 140202833862815) (lf 3227993)) (node (node (lf 954848892909928580) (lf 94565114347564) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823216705591) (lf 134703463465030) (lf 69823216705591) (lf 69823216705591)) (lf 1958065) (lf 85770967367708)) (node (node (lf 4228112407) (lf 105560230510656) (lf 4228112407) (lf 4228112407)) (node (lf 14027382921) (lf 6051198665889813790732) (lf 14027382921) (lf 14027382921)) (lf 140204310388927) (lf 1008908580441292858))) (node (node (node (lf 2483200005) (lf 9371720694350722990108) (lf 2483200005) (lf 2483200005)) (node (lf 11068532857727317475340) (lf 666609718919331852) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 9003002017000365523092) (lf 7305658340891777351716) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3424565)) (node (node (lf 1433735) (lf 116556286296104) (lf 1433735) (lf 1433735)) (node (lf 1499191) (lf 134704133701664) (lf 1499191) (lf 1499191)) (lf 123709958062288) (lf 3457383)) (node (node (lf 14563860617) (lf 954863183272247350) (lf 14563860617) (lf 14563860617)) (node (lf 140200551866551) (lf 1103500669249847366) (lf 140200551866551) (lf 140200551866551)) (lf 679987) (lf 102263641554984)) (node (node (lf 2617548835) (lf 1144030862041071700) (lf 2617548835) (lf 2617548835)) (node (lf 7181295691) (lf 7010501415318493364236) (lf 7181295691) (lf 7181295691)) (lf 3547567) (lf 105562176946240))) (node (node (node (lf 581639) (lf 954848889755303964) (lf 581639) (lf 581639)) (node (lf 4228259887) (lf 1103472078591655956) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769431) (lf 8191327236412815376420) (lf 66526963769431) (lf 66526963769431)) (lf 3375425)) (node (node (lf 5436219409) (lf 8053932072) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651826838) (lf 1103512761596231716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 61029808365639) (lf 3408249)) (node (node (lf 10404224882845061103626) (lf 100063612059702) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115691389105) (lf 6124985639985762959368) (lf 106115691389105) (lf 106115691389105)) (lf 8121147479) (lf 819749699241558060)) (node (node (lf 6778331173) (lf 1144037459110920278) (lf 6778331173) (lf 6778331173)) (node (lf 6376005711) (lf 8191102047635353419796) (lf 6376005711) (lf 6376005711)) (lf 3260687) (lf 123154631229526)))) (node (node (node (node (lf 548869) (lf 8053882887) (lf 548869) (lf 548869)) (node (lf 100067236438150) (lf 139646433427556) (lf 100067236438150) (lf 100067236438150)) (node (lf 15101206735) (lf 8781650060673777647638) (lf 15101206735) (lf 15101206735)) (lf 3522845)) (node (node (lf 1400971) (lf 819749693805658152) (lf 1400971) (lf 1400971)) (node (lf 35737416622121) (lf 134702523662358) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101304989) (lf 999907981276201030) (lf 15101304989) (lf 15101304989)) (lf 3260753)) (node (node (lf 12013756563) (lf 954857686116761644) (lf 12013756563) (lf 12013756563)) (node (lf 12953559213) (lf 1103512761998884906) (lf 12953559213) (lf 12953559213)) (lf 1957999) (lf 3539327)) (node (node (lf 990878240020267148) (lf 102262635315258) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 116561454579844) (lf 7674593206973476683784) (lf 116561454579844) (lf 116561454579844)) (lf 2007261) (lf 100064887078966))) (node (node (node (lf 1335435) (lf 954848888546983964) (lf 1335435) (lf 1335435)) (node (lf 837764100167843978) (lf 1103475376321282056) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 48933972369429) (lf 101166210138144) (lf 48933972369429) (lf 48933972369429)) (lf 3309867)) (node (node (lf 385055) (lf 1008908577555300392) (lf 385055) (lf 385055)) (node (lf 417811) (lf 1103492969715548186) (lf 417811) (lf 417811)) (lf 1843297) (lf 3375457)) (node (node (lf 10256632915856606773254) (lf 1144008871808647212) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 96114251527134608856825886) (lf 134705074077790) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 15906513073) (lf 85770967498780)) (node (node (lf 12819095707) (lf 105560230625344) (lf 12819095707) (lf 12819095707)) (node (lf 14564335813) (lf 7010429357724455305228) (lf 14564335813) (lf 14564335813)) (lf 140204243271870) (lf 102263910350906))) (node (node (node (lf 10000343173) (lf 819740901202378780) (lf 10000343173) (lf 10000343173)) (node (lf 95119232770189) (lf 1103472078054785036) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106488855) (lf 828755800930730020) (lf 48934106488855) (lf 48934106488855)) (lf 3359031)) (node (node (lf 1695919) (lf 7114244136) (lf 1695919) (lf 1695919)) (node (lf 11437512780695877238806) (lf 134706147213344) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 6778806339) (lf 3457387)) (node (node (lf 14564139157) (lf 100062269718582) (lf 14564139157) (lf 14564139157)) (node (lf 140200551833759) (lf 1103512764146368586) (lf 140200551833759) (lf 140200551833759)) (lf 2007219) (lf 116553870016523)) (node (node (lf 6644097059) (lf 9371954912317672259668) (lf 6644097059) (lf 6644097059)) (node (lf 5436432397) (lf 6272586620770541846548) (lf 5436432397) (lf 5436432397)) (lf 3227913) (lf 1008922873824018516))) (node (node (node (lf 1630343) (lf 1008892084881113116) (lf 1630343) (lf 1630343)) (node (lf 7449468971) (lf 134702523645972) (lf 7449468971) (lf 7449468971)) (node (lf 15101272277) (lf 7969786164642314584102) (lf 15101272277) (lf 15101272277)) (lf 3522881)) (node (node (lf 11879456905) (lf 8264961094718503436332) (lf 11879456905) (lf 11879456905)) (node (lf 1531963) (lf 101166210834470) (lf 1531963) (lf 1531963)) (lf 13208400242012121219110) (lf 3506553)) (node (node (lf 12550660251) (lf 864793391090106426) (lf 12550660251) (lf 12550660251)) (node (lf 106115624304816) (lf 6493929528659879837704) (lf 106115624304816) (lf 106115624304816)) (lf 8523800631) (lf 954857688331354156)) (node (node (lf 11544076450) (lf 139646433263702) (lf 11544076450) (lf 11544076450)) (node (lf 7449731147) (lf 6051225692985136201750) (lf 7449731147) (lf 7449731147)) (lf 3227925) (lf 9060679766)))) (node (node (node (node (lf 548883) (lf 139647037456484) (lf 548883) (lf 548883)) (node (lf 26940786663433) (lf 134700107522068) (lf 26940786663433) (lf 26940786663433)) (node (lf 15101206673) (lf 6272631660065350516762) (lf 15101206673) (lf 15101206673)) (lf 3277089)) (node (node (lf 1946263557) (lf 94563771711528) (lf 1946263557) (lf 1946263557)) (node (lf 11215908654132681310224) (lf 1103490770423824406) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 69825498701911) (lf 3424597)) (node (node (lf 1946329107) (lf 94564711579692) (lf 1946329107) (lf 1946329107)) (node (lf 35738356244535) (lf 1103490772168654896) (lf 35738356244535) (lf 35738356244535)) (lf 13503516619794991923246) (lf 85770966990876)) (node (node (lf 990895282651824268) (lf 8265096213702441074752) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12027736546106338197510) (lf 828759097586614280) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1810621) (lf 100064887242806))) (node (node (node (lf 1597603) (lf 85769960357916) (lf 1597603) (lf 1597603)) (node (lf 26941055131661) (lf 1103489669972656136) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531270608053633044) (lf 999890383049900064) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3457325)) (node (node (lf 1187975) (lf 954868679756480552) (lf 1187975) (lf 1187975)) (node (lf 12282388643) (lf 134701314785312) (lf 12282388643) (lf 12282388643)) (lf 53332287299617) (lf 3514795)) (node (node (lf 10671546515) (lf 7822257256844736544822) (lf 10671546515) (lf 10671546515)) (node (lf 106115691405471) (lf 1103500668712976446) (lf 106115691405471) (lf 106115691405471)) (lf 974947) (lf 85771235967004)) (node (node (lf 14966841503) (lf 105561170165824) (lf 14966841503) (lf 14966841503)) (node (lf 14564237449) (lf 6493947545257412608012) (lf 14564237449) (lf 14564237449)) (lf 3187075) (lf 102263910498362))) (node (node (node (lf 13221601413) (lf 864776896133988380) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577741) (lf 1103489670241091596) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232641372183) (lf 828759099465662500) (lf 52232641372183) (lf 52232641372183)) (lf 3359035)) (node (node (lf 2214731789) (lf 123152416636968) (lf 2214731789) (lf 2214731789)) (node (lf 101717107859607) (lf 134702523777060) (lf 101717107859607) (lf 101717107859607)) (lf 59930162520101) (lf 3482023)) (node (node (lf 118759605059732) (lf 1008906378800791606) (lf 118759605059732) (lf 118759605059732)) (node (lf 9371806279240076607646) (lf 1103512765085892696) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1859795) (lf 6711214091)) (node (node (lf 15235063971) (lf 1144030862041186388) (lf 15235063971) (lf 15235063971)) (node (lf 7315529741) (lf 101165002129428) (lf 7315529741) (lf 7315529741)) (lf 3178765) (lf 116557293076564))) (node (node (node (lf 9740061023700435124228) (lf 1008892085149630492) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11879702699) (lf 1103492969312894996) (lf 11879702699) (lf 11879702699)) (node (lf 14832722075) (lf 909828290939273254) (lf 14832722075) (lf 14832722075)) (lf 3227975)) (node (node (lf 1204243) (lf 819749698234925100) (lf 1204243) (lf 1204243)) (node (lf 11585104749883086422042) (lf 1103492970520854566) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 109412288176133265261609034) (lf 3375485)) (node (node (lf 18143888236565) (lf 954865382698156090) (lf 18143888236565) (lf 18143888236565)) (node (lf 4765294659) (lf 738665108095631368) (lf 4765294659) (lf 4765294659)) (lf 17114783927) (lf 94567060521004)) (node (node (lf 11544076420) (lf 139646433312854) (lf 11544076420) (lf 11544076420)) (node (lf 14027448523) (lf 6272631657866327261206) (lf 14027448523) (lf 14027448523)) (lf 3277079) (lf 123154362826848)))) (node (node (node (node (lf 1138821) (lf 139647037456486) (lf 1138821) (lf 1138821)) (node (lf 58827831877675) (lf 1103458883646619656) (lf 58827831877675) (lf 58827831877675)) (node (lf 5839167571) (lf 6494019610548032061466) (lf 5839167571) (lf 5839167571)) (lf 3227943)) (node (node (lf 95118293082253) (lf 94565113888808) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953460909) (lf 1103512760656707606) (lf 12953460909) (lf 12953460909)) (lf 15101321423) (lf 3408215)) (node (node (lf 10182981046450943836164) (lf 1008900881645305900) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35738356211743) (lf 1103503966308384816) (lf 35738356211743) (lf 35738356211743)) (lf 17114718383) (lf 819740903148535836)) (node (node (lf 4228128799) (lf 954868682172563520) (lf 4228128799) (lf 4228128799)) (node (lf 1630405) (lf 8191210127429340741640) (lf 1630405) (lf 1630405)) (lf 14093884496544902529118) (lf 954865384912748602))) (node (node (node (lf 2483101701) (lf 774704904525938716) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416781) (lf 1103500665089097736) (lf 59926672416781) (lf 59926672416781)) (node (lf 119311307415701) (lf 999917870841004064) (lf 119311307415701) (lf 119311307415701)) (lf 3244337)) (node (node (lf 1302667) (lf 1008922871206674472) (lf 1302667) (lf 1302667)) (node (lf 20669939748) (lf 134702925594656) (lf 20669939748) (lf 20669939748)) (lf 1585320401054597152) (lf 3457381)) (node (node (lf 10134659209) (lf 864791190724673590) (lf 10134659209) (lf 10134659209)) (node (lf 140200686117039) (lf 1103496271069052996) (lf 140200686117039) (lf 140200686117039)) (lf 1007699) (lf 1144000076588236828)) (node (node (lf 53330676293649) (lf 1008922871206690900) (lf 53330676293649) (lf 53330676293649)) (node (lf 1712265) (lf 855760899175350284) (lf 1712265) (lf 1712265)) (lf 3285391) (lf 105559827677195))) (node (node (node (lf 1105927) (lf 864776898415689756) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488437388) (lf 1103500665357533196) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 103367511405016791359471638) (lf 882806693040783396) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3244351)) (node (node (lf 3288473609) (lf 8053882920) (lf 3288473609) (lf 3288473609)) (node (lf 7010591510958326464662) (lf 1103492970386636836) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1603340847750594596) (lf 3506547)) (node (node (lf 1269787) (lf 100062672486454) (lf 1269787) (lf 1269787)) (node (lf 175926223028256) (lf 6051162634893771505672) (lf 175926223028256) (lf 175926223028256)) (lf 2007253) (lf 9329000488)) (node (node (lf 1351717) (lf 1144030862041235540) (lf 1351717) (lf 1351717)) (node (lf 1495254455284170764) (lf 6493992585651732906004) (lf 1495254455284170764) (lf 1495254455284170764)) (lf 3293453) (lf 116557293224020))) (node (node (node (lf 1187977) (lf 85768752889884) (lf 1187977) (lf 1187977)) (node (lf 11745452199) (lf 1103512760522489876) (lf 11745452199) (lf 11745452199)) (node (lf 122060556353690) (lf 1071957877524906022) (lf 122060556353690) (lf 122060556353690)) (lf 3391821)) (node (node (lf 5570224147) (lf 864785692227010604) (lf 5570224147) (lf 5570224147)) (node (lf 102816351084699) (lf 1103503965637296166) (lf 102816351084699) (lf 102816351084699)) (lf 1941613) (lf 3473789)) (node (node (lf 1279039888305635348) (lf 102262635151418) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14161584323) (lf 6272631650169745866760) (lf 14161584323) (lf 14161584323)) (lf 206716307161176) (lf 837769595309211702)) (node (node (lf 56628540137507) (lf 1144037459110953056) (lf 56628540137507) (lf 56628540137507)) (node (lf 14966972619) (lf 8191147084731138834454) (lf 14966972619) (lf 14966972619)) (lf 3195163) (lf 123154362990688))))) (node (node (node (node (node (lf 90117) (lf 9060565092) (lf 90117) (lf 90117)) (node (lf 819750800901554310) (lf 8053899364) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1712209) (lf 8191210135125922136086) (lf 1712209) (lf 1712209)) (lf 3391773)) (node (node (lf 614411) (lf 85769960865820) (lf 614411) (lf 614411)) (node (lf 16040583343) (lf 747680009770287126) (lf 16040583343) (lf 16040583343)) (node (lf 1810645) (lf 8781623047872106397734) (lf 1810645) (lf 1810645)) (lf 3178833)) (node (node (lf 10403111059) (lf 954857684774584364) (lf 10403111059) (lf 10403111059)) (node (lf 12953559227) (lf 1103489672254357546) (lf 12953559227) (lf 12953559227)) (lf 7315693613) (lf 3408255)) (node (node (lf 103914386137229) (lf 102262635266106) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613893) (lf 7969732104954111623176) (lf 1613893) (lf 1613893)) (lf 1007725) (lf 100064618528822))) (node (node (node (lf 1335431) (lf 139647305891960) (lf 1335431) (lf 1335431)) (node (lf 6862972516324592599178) (lf 134699301470216) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1728707) (lf 792723697592205344) (lf 1728707) (lf 1728707)) (lf 3457321)) (node (node (lf 774704907278172292) (lf 100062403674152) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 450611) (lf 1103475377529241626) (lf 450611) (lf 450611)) (lf 17114587343) (lf 3277145)) (node (node (lf 1237015) (lf 94566053871660) (lf 1237015) (lf 1237015)) (node (lf 69823216672799) (lf 134703731900490) (lf 69823216672799) (lf 69823216672799)) (lf 16040730801) (lf 1008892084880637959)) (node (node (lf 6375596055) (lf 1008911876358930496) (lf 6375596055) (lf 6375596055)) (node (lf 1777863) (lf 6124985642184786214924) (lf 1777863) (lf 1777863)) (lf 140204310257855) (lf 102263641899066))) (node (node (node (lf 4630683653) (lf 7084369465202851627036) (lf 4630683653) (lf 4630683653)) (node (lf 11068532859376786243596) (lf 1103464381473275916) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 9003002018649834291348) (lf 7674593222366639472676) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3473717)) (node (node (lf 1695879) (lf 1144030862041055272) (lf 1695879) (lf 1695879)) (node (lf 34638307581975) (lf 134704670638112) (lf 34638307581975) (lf 34638307581975)) (lf 123709823844560) (lf 3359083)) (node (node (lf 14564139159) (lf 954863183674900534) (lf 14564139159) (lf 14564139159)) (node (lf 140200551866543) (lf 1103503967784779846) (lf 140200551866543) (lf 140200551866543)) (lf 13651140118577370775602) (lf 102263909990440)) (node (node (lf 2885984291) (lf 1008922871475208276) (lf 2885984291) (lf 2885984291)) (node (lf 7181262915) (lf 8191093036038052151308) (lf 7181262915) (lf 7181262915)) (lf 3383707) (lf 1144019867529101376))) (node (node (node (lf 1122439) (lf 954848890023739420) (lf 1122439) (lf 1122439)) (node (lf 7449485359) (lf 1103473178103300116) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769429) (lf 828755801064947750) (lf 66526963769429) (lf 66526963769429)) (lf 3408193)) (node (node (lf 9731940489) (lf 139646433312808) (lf 9731940489) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 1103475378334548006) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 56631493189671) (lf 3424633)) (node (node (lf 102815008792731) (lf 1144014369366818870) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557171377) (lf 6493920521460625080328) (lf 106115557171377) (lf 106115557171377)) (lf 8121147447) (lf 819749699509993516)) (node (node (lf 6778363941) (lf 6845923414) (lf 6778363941) (lf 6778363941)) (node (lf 7449747535) (lf 8781397857995132813332) (lf 7449747535) (lf 7449747535)) (lf 3293455) (lf 9060515926)))) (node (node (node (node (lf 155659) (lf 9060679780) (lf 155659) (lf 155659)) (node (lf 819750800901554310) (lf 8053932134) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1712335) (lf 765696601867157530) (lf 1712335) (lf 1712335)) (lf 3178785)) (node (node (lf 1663115) (lf 837764092583575592) (lf 1663115) (lf 1663115)) (node (lf 35737416605737) (lf 1103486372377247766) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832803997) (lf 8191246185913173721150) (lf 14832803997) (lf 14832803997)) (lf 3342673)) (node (node (lf 14161240211) (lf 954857687056285740) (lf 14161240211) (lf 14161240211)) (node (lf 12953559197) (lf 134702523875376) (lf 12953559197) (lf 12953559197)) (lf 69826438324327) (lf 85771235328007)) (node (node (lf 990895282651873428) (lf 1144016568390074426) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 56630687883331) (lf 7969741112153366380552) (lf 56630687883331) (lf 56630687883331)) (lf 2007229) (lf 100064618659894))) (node (node (node (lf 1597579) (lf 85767678656540) (lf 1597579) (lf 1597579)) (node (lf 837765199679471754) (lf 1103478674856214536) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 48933972254741) (lf 891803990382395424) (lf 48933972254741) (lf 48933972254741)) (lf 3326251)) (node (node (lf 647199) (lf 102261292744744) (lf 647199) (lf 647199)) (node (lf 3959873587) (lf 1103496268250480666) (lf 3959873587) (lf 3959873587)) (lf 53332690018385) (lf 3408225)) (node (node (lf 10256777031044682629126) (lf 94566053920812) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 96114251527134608588390430) (lf 134706147819630) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 1712305) (lf 85771235934236)) (node (node (lf 14966579355) (lf 105561170149440) (lf 14966579355) (lf 14966579355)) (node (lf 1712325) (lf 8191020978444014092300) (lf 1712325) (lf 1712325)) (lf 140204243140798) (lf 102261695397899))) (node (node (node (lf 11074084997) (lf 819740902141902876) (lf 11074084997) (lf 11074084997)) (node (lf 130303739125925) (lf 1103475376589717516) (lf 130303739125925) (lf 130303739125925)) (node (lf 52232641470535) (lf 7010528450110397169700) (lf 52232641470535) (lf 52232641470535)) (lf 3408183)) (node (node (lf 7600842271574581133446) (lf 8053768232) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015777091751) (lf 1103473179177041956) (lf 105015777091751) (lf 105015777091751)) (lf 7181492323) (lf 3244399)) (node (node (lf 14564139145) (lf 100062403936310) (lf 14564139145) (lf 14564139145)) (node (lf 7084410014100092207262) (lf 1103500669920936016) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 2023651) (lf 9060401192)) (node (node (lf 11208532131) (lf 116555078467668) (lf 11208532131) (lf 11208532131)) (node (lf 5033730061) (lf 828747003763834900) (lf 5033730061) (lf 5033730061)) (lf 3260681) (lf 1008922874092453972))) (node (node (node (lf 1122313) (lf 85768618557468) (lf 1122313) (lf 1122313)) (node (lf 4228243495) (lf 1103486372243030036) (lf 4228243495) (lf 4228243495)) (node (lf 1777877) (lf 855785095410728998) (lf 1777877) (lf 1777877)) (lf 3547567)) (node (node (lf 14026940553) (lf 819749696892747820) (lf 14026940553) (lf 14026940553)) (node (lf 34638576050203) (lf 1103486373450989606) (lf 34638576050203) (lf 34638576050203)) (lf 13208400242012120989734) (lf 3539321)) (node (node (lf 12550627475) (lf 954865381355978810) (lf 12550627475) (lf 12550627475)) (node (lf 106115624272048) (lf 7674521149379438624776) (lf 106115624272048) (lf 106115624272048)) (lf 7986798679) (lf 94567060504620)) (node (node (lf 94569074278532) (lf 7114375254) (lf 94569074278532) (lf 94569074278532)) (node (lf 6375989319) (lf 972859988789952534) (lf 6375989319) (lf 6375989319)) (lf 3162391) (lf 9329115222)))) (node (node (node (node (lf 548899) (lf 7114375179) (lf 548899) (lf 548899)) (node (lf 26940786647049) (lf 16442679328) (lf 26940786647049) (lf 26940786647049)) (node (lf 1712273) (lf 6493992588950267789338) (lf 1712273) (lf 1712273)) (lf 3326241)) (node (node (lf 3020005381) (lf 1008900880973791272) (lf 3020005381) (lf 3020005381)) (node (lf 11879702701) (lf 1103496267982045206) (lf 11879702701) (lf 11879702701)) (lf 53332690001951) (lf 3490133)) (node (node (lf 5704425491) (lf 94565114232876) (lf 5704425491) (lf 5704425491)) (node (lf 35738356244527) (lf 1103492971191943216) (lf 35738356244527) (lf 35738356244527)) (lf 13503584176538449985582) (lf 85771235426332)) (node (node (lf 1302559) (lf 954868680830386240) (lf 1302559) (lf 1302559)) (node (lf 113263053914246) (lf 7674638242969750470664) (lf 113263053914246) (lf 113263053914246)) (lf 134156258083004) (lf 1144014369970962486))) (node (node (node (lf 7158066364012550996100) (lf 1144000075715117084) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 1103490769484300296) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531272257522401300) (lf 108863999754272) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3506477)) (node (node (lf 1302673) (lf 105559827677224) (lf 1302673) (lf 1302673)) (node (lf 12550824099) (lf 91267719807008) (lf 12550824099) (lf 12550824099)) (lf 1585320401457315920) (lf 3539297)) (node (node (lf 12282159251) (lf 8264979114614571089974) (lf 12282159251) (lf 12282159251)) (node (lf 140200686117051) (lf 1103503967247908926) (lf 140200686117051) (lf 140200686117051)) (lf 974931) (lf 85770967646236)) (node (node (lf 35736342749213) (lf 105561170198592) (lf 35736342749213) (lf 35736342749213)) (node (lf 1613961) (lf 7010456379322219577356) (lf 1613961) (lf 1613961)) (lf 3195139) (lf 1144016568994218042))) (node (node (node (lf 11074183301) (lf 8265006121918684200988) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488486564) (lf 1103490769752735756) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 65426780905495) (lf 7010555471708161441828) (lf 65426780905495) (lf 65426780905495)) (lf 3391803)) (node (node (lf 3288473613) (lf 123153356161064) (lf 3288473613) (lf 3288473613)) (node (lf 105015642841239) (lf 1103486373316771876) (lf 105015642841239) (lf 105015642841239)) (lf 55531981545509) (lf 3359091)) (node (node (lf 972878684649324680) (lf 1008906379203444790) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1581121) (lf 1103512765488545886) (lf 1581121) (lf 1581121)) (lf 1859763) (lf 9328951336)) (node (node (lf 11476983971) (lf 116555346919508) (lf 11476983971) (lf 11476983971)) (node (lf 1495254455284219972) (lf 855765297221861396) (lf 1495254455284219972) (lf 1495254455284219972)) (lf 3195149) (lf 116557293109332))) (node (node (node (lf 1188972292462395396) (lf 1008892085552283676) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11879702695) (lf 1103496267847827476) (lf 11879702695) (lf 11879702695)) (node (lf 14967005339) (lf 936849888703545382) (lf 14967005339) (lf 14967005339)) (lf 3260743)) (node (node (lf 1543675923) (lf 9371765739143089799212) (lf 1543675923) (lf 1543675923)) (node (lf 105015911276715) (lf 1103496269055787046) (lf 105015911276715) (lf 105015911276715)) (lf 109412288176133265261609002) (lf 3391869)) (node (node (lf 18143888236557) (lf 954865383637680186) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033746499) (lf 747672307484590088) (lf 5033746499) (lf 5033746499)) (lf 17047675062) (lf 94565113888779)) (node (node (lf 30239321546787) (lf 123152148234336) (lf 30239321546787) (lf 30239321546787)) (node (lf 14966989007) (lf 828753600967917590) (lf 14966989007) (lf 14966989007)) (lf 3293463) (lf 123154362843232)))) (node (node (node (node (lf 1204357) (lf 8053932039) (lf 1204357) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 1103463281693196296) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5704933443) (lf 7453250302382673575962) (lf 5704933443) (lf 5704933443)) (lf 3260711)) (node (node (lf 6346382602072256233604) (lf 94566053412904) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879686289) (lf 1071939182941552662) (lf 11879686289) (lf 11879686289)) (lf 17114603743) (lf 3424599)) (node (node (lf 10537312403) (lf 1008900882584829996) (lf 10537312403) (lf 10537312403)) (node (lf 69823350956087) (lf 1103512762401538096) (lf 69823350956087) (lf 69823350956087)) (lf 139654017433774) (lf 819740903416971292)) (node (node (lf 6375612447) (lf 9371900858127027437632) (lf 6375612447) (lf 6375612447)) (node (lf 13356277897) (lf 8191246156226359771144) (lf 13356277897) (lf 13356277897)) (lf 14093884496544902529086) (lf 102263641784378))) (node (node (node (lf 4630585349) (lf 774704904660156444) (lf 4630585349) (lf 4630585349)) (node (lf 59926403915789) (lf 1103503963624030216) (lf 59926403915789) (lf 59926403915789)) (node (lf 9003002018649834406084) (lf 6272640672762163413028) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3309873)) (node (node (lf 1433739) (lf 116554944118824) (lf 1433739) (lf 1433739)) (node (lf 20669939732) (lf 134703328296992) (lf 20669939732) (lf 20669939732)) (lf 1013431976714764496) (lf 3506533)) (node (node (lf 12416376981) (lf 864791192066850870) (lf 12416376981) (lf 12416376981)) (node (lf 140200686117023) (lf 1103500669115629636) (lf 140200686117023) (lf 140200686117023)) (lf 1007667) (lf 94567060045864)) (node (node (lf 10625612834976808796176) (lf 116554944135252) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1777801) (lf 6125057699778824273932) (lf 1777801) (lf 1777801)) (lf 3293443) (lf 105562176798784))) (node (node (node (lf 73735) (lf 954848888681562140) (lf 73735) (lf 73735)) (node (lf 1433647) (lf 1103503963892465676) (lf 1433647) (lf 1433647)) (node (lf 1777753) (lf 936849888569327652) (lf 1777753) (lf 1777753)) (lf 3277119)) (node (node (lf 5435957257) (lf 139646433263656) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925158) (lf 1103496268921569316) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1603336999258325028) (lf 3539315)) (node (node (lf 85231410240267290920763402) (lf 100063612010550) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1441187619047604256) (lf 6272523563778688778248) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 2023543) (lf 9060679720)) (node (node (lf 6778298403) (lf 123152013983830) (lf 6778298403) (lf 6778298403)) (node (lf 1695823) (lf 6494001592850987663380) (lf 1695823) (lf 1695823)) (lf 3162383) (lf 116557561659476))) (node (node (node (lf 1138699) (lf 85769021325340) (lf 1138699) (lf 1138699)) (node (lf 12819226795) (lf 1103466581167652886) (lf 12819226795) (lf 12819226795)) (node (lf 122060556288154) (lf 8191210143922015158310) (lf 122060556288154) (lf 122060556288154)) (lf 3440973)) (node (node (lf 3422773267) (lf 864785693166534700) (lf 3422773267) (lf 3422773267)) (node (lf 855787295844221098) (lf 999890384996515878) (lf 855787295844221098) (lf 855787295844221098)) (lf 7315742821) (lf 3506557)) (node (node (lf 1279039888305635340) (lf 1008908577824047162) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15235326147) (lf 6493992579054663139336) (lf 15235326147) (lf 15235326147)) (lf 25233924184) (lf 837769595577647158)) (node (node (lf 56628540203047) (lf 123152416686176) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040714443) (lf 855785094336987158) (lf 16040714443) (lf 16040714443)) (lf 3244315) (lf 123154631426144))))) (node (node (node (node (node (lf 155653) (lf 7114358795) (lf 155653) (lf 155653)) (node (lf 95668720124038) (lf 8053932132) (lf 95668720124038) (lf 95668720124038)) (node (lf 6510223377) (lf 8191246163922941165590) (lf 6510223377) (lf 6510223377)) (lf 3440925)) (node (node (lf 1155211) (lf 85769960898588) (lf 1155211) (lf 1155211)) (node (lf 8781505959783715651750) (lf 1103475377260806166) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1810589) (lf 8191327243009885143088) (lf 1810589) (lf 1810589)) (lf 3211601)) (node (node (lf 12013723795) (lf 8265096202707324796972) (lf 12013723795) (lf 12013723795)) (node (lf 12685107373) (lf 1103496269324222506) (lf 12685107373) (lf 12685107373)) (lf 892973) (lf 3441023)) (node (node (lf 121506572181645) (lf 1144016568390025274) (lf 121506572181645) (lf 121506572181645)) (node (lf 6778560579) (lf 828753600028393480) (lf 6778560579) (lf 6778560579)) (lf 25502367852) (lf 100064886964278))) (node (node (node (lf 1597575) (lf 774704900767809564) (lf 1597575) (lf 1597575)) (node (lf 783720904639398026) (lf 1103472077786349576) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1728659) (lf 101166075904032) (lf 1728659) (lf 1728659)) (lf 3162411)) (node (node (lf 253969) (lf 100062672109608) (lf 253969) (lf 253969)) (node (lf 483379) (lf 134702523695130) (lf 483379) (lf 483379)) (lf 17114587295) (lf 3162463)) (node (node (lf 47832446984211) (lf 1144008871808630828) (lf 47832446984211) (lf 47832446984211)) (node (lf 96111964126363120197550110) (lf 134704134553680) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1941713) (lf 85770967482396)) (node (node (lf 6375858207) (lf 1008911876761583680) (lf 6375858207) (lf 6375858207)) (node (lf 14564253833) (lf 6272559594774731063308) (lf 14564253833) (lf 14564253833)) (lf 140203773386943) (lf 102261292744715))) (node (node (node (lf 4630814725) (lf 8264961085922410414108) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292645) (lf 1103466580496564236) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232775721031) (lf 7969741127546529169444) (lf 52232775721031) (lf 52232775721031)) (lf 3506485)) (node (node (lf 1433759) (lf 123151745466408) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503578662) (lf 118755510911008) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 6913040483) (lf 3391851)) (node (node (lf 12416360585) (lf 954863184614424630) (lf 12416360585) (lf 12416360585)) (node (lf 140200551866527) (lf 1103496271471706186) (lf 140200551866527) (lf 140200551866527)) (lf 2023669) (lf 105557411561483)) (node (node (lf 2886000675) (lf 1008922871877861460) (lf 2886000675) (lf 2886000675)) (node (lf 113263322349706) (lf 828753600296828940) (lf 113263322349706) (lf 113263322349706)) (lf 3178761) (lf 116557292945492))) (node (node (node (lf 1237127) (lf 954848890963263516) (lf 1237127) (lf 1237127)) (node (lf 3154468903) (lf 747678910258659348) (lf 3154468903) (lf 3154468903)) (node (lf 1549291054346977364) (lf 828759099599880230) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3440961)) (node (node (lf 11879456909) (lf 7084369473998944649260) (lf 11879456909) (lf 11879456909)) (node (lf 12953526455) (lf 1103478676869480486) (lf 12953526455) (lf 12953526455)) (lf 61029808136231) (lf 3449251)) (node (node (lf 10671595675) (lf 1144014369366933558) (lf 10671595675) (lf 10671595675)) (node (lf 869299194305118384) (lf 7674512142180183867400) (lf 869299194305118384) (lf 869299194305118384)) (lf 8523800679) (lf 837764098019508268)) (node (node (lf 88255274378863047984037892) (lf 7114358870) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302214727) (lf 8191237155624174780436) (lf 5302214727) (lf 5302214727)) (lf 3326223) (lf 9060532310)))) (node (node (node (node (lf 548875) (lf 8053882891) (lf 548875) (lf 548875)) (node (lf 26940786663461) (lf 139646433427558) (lf 26940786663461) (lf 26940786663461)) (node (lf 15101206735) (lf 855768595756744730) (lf 15101206735) (lf 15101206735)) (lf 3211553)) (node (node (lf 1155085) (lf 864785690750451752) (lf 1155085) (lf 1155085)) (node (lf 91880723694654925561987088) (lf 855766400827375638) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1826911) (lf 8191327255104513048646) (lf 1826911) (lf 1826911)) (lf 3375445)) (node (node (lf 7748434236364146507923) (lf 9371900847131911159852) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684992669) (lf 1103486374122078256) (lf 12684992669) (lf 12684992669)) (lf 69826438324271) (lf 100064618266635)) (node (node (lf 990895282651873420) (lf 1144016568390189114) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 56630687948871) (lf 8191102041038283653128) (lf 56630687948871) (lf 56630687948871)) (lf 1941725) (lf 100064887128118))) (node (node (node (lf 1335443) (lf 85768618180636) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 134702523547656) (lf 1417261) (lf 1417261)) (node (lf 1531272257522516036) (lf 936839987327189024) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3391789)) (node (node (lf 81605370723245044590002182) (lf 102261695397928) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691405347) (lf 1103500666297057306) (lf 3691405347) (lf 3691405347)) (lf 53332690018337) (lf 3440993)) (node (node (lf 10256777044238822162438) (lf 1144008871808679980) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 106115691405495) (lf 1103490773108179006) (lf 106115691405495) (lf 106115691405495)) (lf 130857723101360) (lf 85770967531548)) (node (node (lf 12819095703) (lf 1144019866924908608) (lf 12819095703) (lf 12819095703)) (node (lf 14027366537) (lf 6051225687487578062860) (lf 14027366537) (lf 14027366537)) (lf 140203706269886) (lf 102263910383674))) (node (node (node (lf 10000375941) (lf 837755299309240348) (lf 10000375941) (lf 10000375941)) (node (lf 103915460059277) (lf 1103478675124649996) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232641470487) (lf 7453250307880231714852) (lf 52232641470487) (lf 52232641470487)) (lf 3424567)) (node (node (lf 1187857) (lf 139646433148968) (lf 1187857) (lf 1187857)) (node (lf 105015777091735) (lf 1103475378200330276) (lf 105015777091735) (lf 105015777091735)) (lf 6913024035) (lf 3285391)) (node (node (lf 101165137297544) (lf 100062672371766) (lf 101165137297544) (lf 101165137297544)) (node (lf 9371810785588751483038) (lf 1103503968455868496) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 2023635) (lf 123154362794024)) (node (node (lf 11476967587) (lf 116555346903124) (lf 11476967587) (lf 11476967587)) (node (lf 7315529797) (lf 7010456383720266088468) (lf 7315529797) (lf 7315529797)) (lf 3293449) (lf 116557293060180))) (node (node (node (lf 9740061023700435124228) (lf 85769021210652) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7449468967) (lf 1103489670777962516) (lf 7449468967) (lf 7449468967)) (node (lf 1843417) (lf 882806693175001126) (lf 1843417) (lf 1843417)) (lf 3162439)) (node (node (lf 14027202705) (lf 819749697026965548) (lf 14027202705) (lf 14027202705)) (node (lf 11585104751532957909034) (lf 1103489671985922086) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 61030211084387) (lf 3187075)) (node (node (lf 6862900449933387776138) (lf 8265096210403906191418) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115490054320) (lf 8191029983444245594120) (lf 106115490054320) (lf 106115490054320)) (lf 7986798647) (lf 94564711235595)) (node (node (lf 11074289796) (lf 139646433280086) (lf 11074289796) (lf 11074289796)) (node (lf 7449731143) (lf 999881586956828694) (lf 7449731143) (lf 7449731143)) (lf 3211543) (lf 139647037456470)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060679782) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333091880732491784) (lf 134701181263908) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 15101206673) (lf 7674584209669826576410) (lf 15101206673) (lf 15101206673)) (lf 3195173)) (node (node (lf 3020136461) (lf 94564711235624) (lf 3020136461) (lf 3020136461)) (node (lf 12953460911) (lf 1103500666028621846) (lf 12953460911) (lf 12953460911)) (lf 69825498701903) (lf 3539285)) (node (node (lf 5704491029) (lf 94566053756972) (lf 5704491029) (lf 5704491029)) (node (lf 69823350956091) (lf 1103496269726875696) (lf 69823350956091) (lf 69823350956091)) (lf 13503584176538181550126) (lf 774704906874748956)) (node (node (lf 2214846491) (lf 954868680964603968) (lf 2214846491) (lf 2214846491)) (node (lf 14027382981) (lf 7969786148149640167432) (lf 14027382981) (lf 14027382981)) (lf 2089087) (lf 954865384644313146))) (node (node (node (lf 872488965) (lf 7822194192156302082076) (lf 872488965) (lf 872488965)) (node (lf 26941055082509) (lf 1103492968507588616) (lf 26941055082509) (lf 26941055082509)) (node (lf 117112149942421) (lf 972886377069330464) (lf 117112149942421) (lf 117112149942421)) (lf 3522861)) (node (node (lf 1433745) (lf 105560230330408) (lf 1433745) (lf 1433745)) (node (lf 12550824083) (lf 134701583253536) (lf 12550824083) (lf 12550824083)) (lf 1585320401457315872) (lf 3391845)) (node (node (lf 12282224791) (lf 837769592960401462) (lf 12282224791) (lf 12282224791)) (node (lf 106115691372703) (lf 1103490773510832196) (lf 106115691372703) (lf 106115691372703)) (lf 974899) (lf 85771236081692)) (node (node (lf 53330676293663) (lf 1144019866924957760) (lf 53330676293663) (lf 53330676293663)) (node (lf 1777873) (lf 738667307118886924) (lf 1777873) (lf 1777873)) (lf 3227907) (lf 954868683179196480))) (node (node (node (lf 13221666949) (lf 864776897207730204) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486540) (lf 1103492968776024076) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 103367511432038939215151174) (lf 7674638258362913259556) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3440955)) (node (node (lf 5435957261) (lf 1144037459110920232) (lf 5435957261) (lf 5435957261)) (node (lf 105015642742935) (lf 1103489671851704356) (lf 105015642742935) (lf 105015642742935)) (lf 59930162274341) (lf 3391859)) (node (node (lf 118759605059720) (lf 1008906380142968886) (lf 118759605059720) (lf 118759605059720)) (node (lf 35738356162593) (lf 5682227753418909384712) (lf 35738356162593) (lf 35738356162593)) (lf 1728691) (lf 9060532264)) (node (node (lf 12013887651) (lf 116556286443604) (lf 12013887651) (lf 12013887651)) (node (lf 1495254455284219916) (lf 999880487445200916) (lf 1495254455284219916) (lf 1495254455284219916)) (lf 3244301) (lf 116555346771979))) (node (node (node (lf 1188972292932182022) (lf 1008892086491807772) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 12819243183) (lf 1103500665894404116) (lf 12819243183) (lf 12819243183)) (node (lf 14966939803) (lf 972878685722574886) (lf 14966939803) (lf 14966939803)) (lf 3293511)) (node (node (lf 1812111379) (lf 837764095402262572) (lf 1812111379) (lf 1812111379)) (node (lf 105015911276699) (lf 1103500667102363686) (lf 105015911276699) (lf 105015911276699)) (lf 109412288176133265261412394) (lf 3416479)) (node (node (lf 15944730714125) (lf 1008908577555529786) (lf 15944730714125) (lf 15944730714125)) (node (lf 6644359235) (lf 792708304429383688) (lf 6644359235) (lf 6644359235)) (lf 206716307161176) (lf 94567328989228)) (node (node (lf 30239724216359) (lf 123152416669792) (lf 30239724216359) (lf 30239724216359)) (node (lf 16040730831) (lf 7305658333195195957270) (lf 16040730831) (lf 16040730831)) (lf 3326231) (lf 123152416636939)))) (node (node (node (node (lf 1335429) (lf 8053932043) (lf 1335429) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 1103464381204840456) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5704933395) (lf 7674611231267590848538) (lf 5704933395) (lf 5704933395)) (lf 3309863)) (node (node (lf 702640716170477700) (lf 1144008871808172072) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12953460881) (lf 134700509429786) (lf 12953460881) (lf 12953460881)) (lf 15101321375) (lf 3490135)) (node (node (lf 14295474325) (lf 9371954890327439704108) (lf 14295474325) (lf 14295474325)) (node (lf 69823350956079) (lf 134702926594110) (lf 69823350956079) (lf 69823350956079)) (lf 16040960177) (lf 837755301926486044)) (node (node (lf 2080595991) (lf 1008911876090413120) (lf 2080595991) (lf 2080595991)) (node (lf 14564335815) (lf 8191327221019652587528) (lf 14564335815) (lf 14564335815)) (lf 14093884496544902398014) (lf 102263910219834))) (node (node (node (lf 1409392645) (lf 774704904928591900) (lf 1409392645) (lf 1409392645)) (node (lf 11068532859376786292772) (lf 1103512759717183496) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 9003002018649834406036) (lf 828753601907441700) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3375413)) (node (node (lf 1695883) (lf 116555078336552) (lf 1695883) (lf 1695883)) (node (lf 169328146415636) (lf 134703462531104) (lf 169328146415636) (lf 169328146415636)) (lf 123709958095064) (lf 3539301)) (node (node (lf 14563860629) (lf 954863182332723254) (lf 14563860629) (lf 14563860629)) (node (lf 105015911309487) (lf 1103512763743715396) (lf 105015911309487) (lf 105015911309487)) (lf 811091) (lf 100064618266664)) (node (node (lf 10625756950164884652048) (lf 116555346788436) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 972891882010476680) (lf 6272631652368769122316) (lf 972891882010476680) (lf 972891882010476680)) (lf 3318163) (lf 105562176831552))) (node (node (node (lf 188423) (lf 8265096193911231774748) (lf 188423) (lf 188423)) (node (lf 3288719403) (lf 1103464382010146836) (lf 3288719403) (lf 3288719403)) (node (lf 53332287348821) (lf 999900283352629284) (lf 53332287348821) (lf 53332287348821)) (lf 3309887)) (node (node (lf 3288604689) (lf 7114375208) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651925142) (lf 1103500666968145956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 13134568224772871192612) (lf 3252619)) (node (node (lf 10404098780955983101962) (lf 1144014369366769718) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 175926222913568) (lf 6493884492663606050824) (lf 175926222913568) (lf 175926222913568)) (lf 8523817079) (lf 9329115176)) (node (node (lf 3020234789) (lf 123152416637014) (lf 3020234789) (lf 3020234789)) (node (lf 5436465227) (lf 828753600833699860) (lf 5436465227) (lf 5436465227)) (lf 3211535) (lf 1144030862645379156))) (node (node (node (lf 106507) (lf 85769960849436) (lf 106507) (lf 106507)) (node (lf 16040452267) (lf 134700240994326) (lf 16040452267) (lf 16040452267)) (node (lf 120960373571738) (lf 7969885243834116915238) (lf 120960373571738) (lf 120960373571738)) (lf 3457357)) (node (node (lf 10134659219) (lf 864785693300752428) (lf 10134659219) (lf 10134659219)) (node (lf 855787295844221082) (lf 1103512761730449446) (lf 855787295844221082) (lf 855787295844221082)) (lf 893035) (lf 3539325)) (node (node (lf 1279038238836817932) (lf 1008908577958264890) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624729795) (lf 828752500516749320) (lf 13624729795) (lf 13624729795)) (lf 1040507) (lf 864791193073483830)) (node (node (lf 88858040197222780681601030) (lf 123153356210272) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14966972615) (lf 891813891356016662) (lf 14966972615) (lf 14966972615)) (lf 3277083) (lf 9060532324))))) (node (node (node (node (node (lf 286725) (lf 9329000548) (lf 286725) (lf 286725)) (node (lf 100066766635142) (lf 139646433312868) (lf 100066766635142) (lf 100066766635142)) (node (lf 1513262256791076880) (lf 8191327228716233981974) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 3490077)) (node (node (lf 1269899) (lf 1144000075715657756) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 1103478675795738646) (lf 1450033) (lf 1450033)) (node (lf 15101305045) (lf 891817192172601406) (lf 15101305045) (lf 15101305045)) (lf 3244369)) (node (node (lf 14161207443) (lf 954857685714108460) (lf 14161207443) (lf 14161207443)) (node (lf 12685107357) (lf 1103500667370799146) (lf 12685107357) (lf 12685107357)) (lf 1941677) (lf 3506559)) (node (node (lf 846763051944411276) (lf 102262635282490) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 6778691653) (lf 7305658325498614562824) (lf 6778691653) (lf 6778691653)) (lf 2007277) (lf 100064618643510))) (node (node (node (lf 1204363) (lf 819740897712603164) (lf 1204363) (lf 1204363)) (node (lf 837765199746654346) (lf 1103473177297993736) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1744981) (lf 792724797103849504) (lf 1744981) (lf 1744981)) (lf 3195179)) (node (node (lf 647185) (lf 954865381221548072) (lf 647185) (lf 647185)) (node (lf 417827) (lf 1103486372645683226) (lf 417827) (lf 417827)) (lf 1144037465621381278) (lf 3318163)) (node (node (lf 47832447049751) (lf 94566053888044) (lf 47832447049751) (lf 47832447049751)) (node (lf 96114251527134608856891422) (lf 134704671424600) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 1941681) (lf 85768618082315)) (node (node (lf 10671579287) (lf 1008911877701107776) (lf 10671579287) (lf 10671579287)) (node (lf 1630345) (lf 828743704692031500) (lf 1630345) (lf 1630345)) (lf 140204243271902) (lf 102263641915450))) (node (node (node (lf 9463472261) (lf 819740900799725596) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292621) (lf 134699569905676) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775720983) (lf 6494019616045590200356) (lf 52232775720983) (lf 52232775720983)) (lf 3522869)) (node (node (lf 1695903) (lf 6711590952) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503578646) (lf 134705073340448) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 7181475939) (lf 3441003)) (node (node (lf 14563844233) (lf 1008906378532274230) (lf 14563844233) (lf 14563844233)) (node (lf 140200551833775) (lf 1103500669518282826) (lf 140200551833775) (lf 140200551833775)) (lf 2007251) (lf 116557292929064)) (node (node (lf 3422871587) (lf 1008922872817385556) (lf 3422871587) (lf 3422871587)) (node (lf 5436432453) (lf 8191327223218675843084) (lf 5436432453) (lf 5436432453)) (lf 3211529) (lf 116557561380948))) (node (node (node (lf 1368199) (lf 9371900838335818137628) (lf 1368199) (lf 1368199)) (node (lf 4228243499) (lf 1103475377126588436) (lf 4228243499) (lf 4228243499)) (node (lf 15101272277) (lf 7674638259462424887334) (lf 15101272277) (lf 15101272277)) (lf 3506497)) (node (node (lf 14026940557) (lf 7822239236948668891180) (lf 14026940557) (lf 14026940557)) (node (lf 12886417590) (lf 134702523793446) (lf 12886417590) (lf 12886417590)) (lf 13208400242012121219142) (lf 3473785)) (node (node (lf 12550643867) (lf 864793389747929146) (lf 12550643867) (lf 12550643867)) (node (lf 106115624304824) (lf 8191020976244990836744) (lf 106115624304824) (lf 106115624304824)) (lf 8523800663) (lf 954857688062918700)) (node (node (lf 94569074278532) (lf 8053882966) (lf 94569074278532) (lf 94569074278532)) (node (lf 6375989323) (lf 8191246162823429537812) (lf 6375989323) (lf 6375989323)) (lf 3195157) (lf 9060565078)))) (node (node (node (node (lf 286739) (lf 9329115236) (lf 286739) (lf 286739)) (node (lf 22542605918217) (lf 139646433427562) (lf 22542605918217) (lf 22542605918217)) (node (lf 1843409) (lf 6125057707475405668378) (lf 1843409) (lf 1843409)) (lf 3244321)) (node (node (lf 3020038157) (lf 954857684640038952) (lf 3020038157) (lf 3020038157)) (node (lf 11215841098488869093392) (lf 1103489670912180246) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 53332690001999) (lf 3391829)) (node (node (lf 1220629) (lf 1008900880974135340) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 1103489672657010736) (lf 1564735) (lf 1564735)) (lf 69826438291503) (lf 9060679691)) (node (node (lf 8117414155484147122316) (lf 954868679890862144) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12027664488512300269574) (lf 6494019600652427411464) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1941693) (lf 100064618807350))) (node (node (node (lf 1597587) (lf 85769020833820) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 1103486371437723656) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531272257522515988) (lf 972868784883023904) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3440941)) (node (node (lf 1187979) (lf 102262634922024) (lf 1187979) (lf 1187979)) (node (lf 12550856883) (lf 134701180551200) (lf 12550856883) (lf 12550856883)) (lf 53332689952801) (lf 3490145)) (node (node (lf 10256777044239291965446) (lf 1144008871808794668) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 106115691405487) (lf 1103496270666399806) (lf 106115691405487) (lf 106115691405487)) (lf 1007735) (lf 85769020735499)) (node (node (lf 14966579351) (lf 105560230641728) (lf 14966579351) (lf 14966579351)) (node (lf 1777861) (lf 6272586616372495335436) (lf 1777861) (lf 1777861)) (lf 3162371) (lf 102263642062906))) (node (node (node (lf 11074117765) (lf 837755300651417628) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 134702523580428) (lf 97318390243469) (lf 97318390243469)) (node (lf 47834326425623) (lf 7969759141945038684196) (lf 47834326425623) (lf 47834326425623)) (lf 3522871)) (node (node (lf 1140957193) (lf 123152013983784) (lf 1140957193) (lf 1140957193)) (node (lf 135802505339063) (lf 1103478676735262756) (lf 135802505339063) (lf 135802505339063)) (lf 15235301538) (lf 3309935)) (node (node (lf 118757323341960) (lf 100063611895862) (lf 118757323341960) (lf 118757323341960)) (node (lf 9371810785588483047582) (lf 1103503968992739416) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 2023603) (lf 9060515880)) (node (node (lf 12013838499) (lf 116556286427220) (lf 12013838499) (lf 12013838499)) (node (lf 5436383245) (lf 765693303332274196) (lf 5436383245) (lf 5436383245)) (lf 3326217) (lf 116554944118795))) (node (node (node (lf 1188959098322862084) (lf 85769960734748) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7449600047) (lf 1103490770289606676) (lf 7449600047) (lf 7449600047)) (node (lf 14967087259) (lf 891813892429758502) (lf 14967087259) (lf 14967087259)) (lf 3211591)) (node (node (lf 936845489248239752) (lf 819749697295401004) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11585104751532957909018) (lf 1103490771497566246) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 61030076604459) (lf 3219847)) (node (node (lf 1286173) (lf 954865382295502906) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 693629111553441800) (lf 1597507) (lf 1597507)) (lf 7986667575) (lf 94564845453319)) (node (node (lf 94569074278532) (lf 8053932118) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449862223) (lf 6125057705276382412822) (lf 7449862223) (lf 7449862223)) (lf 3227927) (lf 123152013983751)))) (node (node (node (node (lf 1106053) (lf 9329115238) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 16443179131) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 828753601236353050) (lf 1728595) (lf 1728595)) (lf 3162407)) (node (node (lf 80999653353768227677749252) (lf 94564845453352) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 106114751766673) (lf 1103503964563554326) (lf 106114751766673) (lf 106114751766673)) (lf 12913153249393488019486) (lf 3359063)) (node (node (lf 5704425477) (lf 1008900881242652716) (lf 5704425477) (lf 5704425477)) (node (lf 35738356211759) (lf 1103500667773452336) (lf 35738356211759) (lf 35738356211759)) (lf 17114718415) (lf 774704907143184412)) (node (node (lf 2214846487) (lf 954868681233039424) (lf 2214846487) (lf 2214846487)) (node (lf 14564253893) (lf 7674701293364533772296) (lf 14564253893) (lf 14564253893)) (lf 69826438225983) (lf 954865381221548043))) (node (node (node (lf 1409359877) (lf 774704903586414620) (lf 1409359877) (lf 1409359877)) (node (lf 59926672416805) (lf 1103496267042521096) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510599237781) (lf 999907975236206624) (lf 121510599237781) (lf 121510599237781)) (lf 3178801)) (node (node (lf 1695889) (lf 116554004594728) (lf 1695889) (lf 1695889)) (node (lf 837769598262853778) (lf 16443179040) (lf 837769598262853778) (lf 837769598262853778)) (lf 1585320401457250336) (lf 3424613)) (node (node (lf 819742003734659206) (lf 837769594302578742) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200686117047) (lf 1103492972534120516) (lf 140200686117047) (lf 140200686117047)) (lf 1007715) (lf 1144000076319801372)) (node (node (lf 53330676293661) (lf 1144019866925072448) (lf 53330676293661) (lf 53330676293661)) (node (lf 14564335753) (lf 765688905285763084) (lf 14564335753) (lf 14564335753)) (lf 3260675) (lf 105562176667712))) (node (node (node (lf 13221798021) (lf 864776897476165660) (lf 13221798021) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 1103496267310956556) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 103367511432038939215151126) (lf 7969786163542802956324) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3522875)) (node (node (lf 2214731785) (lf 7114358824) (lf 2214731785) (lf 2214731785)) (node (lf 135802505322647) (lf 1103490771363348516) (lf 135802505322647) (lf 135802505322647)) (lf 1603340847750594628) (lf 3424627)) (node (node (lf 118759605043336) (lf 100062404050998) (lf 118759605043336) (lf 118759605043336)) (node (lf 175926223028272) (lf 630578716770140168) (lf 175926223028272) (lf 175926223028272)) (lf 1108019663920054450) (lf 9060565032)) (node (node (lf 15235113123) (lf 116556286476372) (lf 15235113123) (lf 15235113123)) (node (lf 1495254454881517580) (lf 6125057704176870785044) (lf 1495254454881517580) (lf 1495254454881517580)) (lf 3260685) (lf 116557561544788))) (node (node (node (lf 1122437) (lf 9371954881531346681884) (lf 1122437) (lf 1122437)) (node (lf 16040468655) (lf 1103503964429336596) (lf 16040468655) (lf 16040468655)) (node (lf 122060556353738) (lf 999900283486847014) (lf 122060556353738) (lf 122060556353738)) (lf 3342663)) (node (node (lf 1812127763) (lf 837764095804915756) (lf 1812127763) (lf 1812127763)) (node (lf 105015911211163) (lf 972868787232243750) (lf 105015911211163) (lf 105015911211163)) (lf 109412288167125515646877738) (lf 3441021)) (node (node (lf 18143888187405) (lf 102261292974138) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 999873890375434248) (lf 13624713411) (lf 13624713411)) (lf 25233924214) (lf 94567329103916)) (node (node (lf 56628540153895) (lf 123153356193888) (lf 56628540153895) (lf 56628540153895)) (node (lf 13893198023) (lf 8191102048734865047574) (lf 13893198023) (lf 13893198023)) (lf 3162395) (lf 123154631311456)))) (node (node (node (node (lf 1597573) (lf 139647305891946) (lf 1597573) (lf 1597573)) (node (lf 102816082665643) (lf 675614719150833672) (lf 102816082665643) (lf 102816082665643)) (node (lf 5839151123) (lf 747687700647411744) (lf 5839151123) (lf 5839151123)) (lf 3326247)) (node (node (lf 774698310208405636) (lf 837769590141796392) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 864788446912544912) (lf 1103472078994309146) (lf 864788446912544912) (lf 864788446912544912)) (lf 140202833862863) (lf 3178841)) (node (node (lf 14295408773) (lf 94564845912108) (lf 14295408773) (lf 14295408773)) (node (lf 69823350956063) (lf 134703329247300) (lf 69823350956063) (lf 69823350956063)) (lf 1958097) (lf 954848891969896476)) (node (node (lf 4228112411) (lf 105559827857472) (lf 4228112411) (lf 4228112411)) (node (lf 1712327) (lf 8781650052977196253192) (lf 1712327) (lf 1712327)) (lf 140204310388959) (lf 1008908580172857402))) (node (node (node (lf 2483134469) (lf 774704905868115996) (lf 2483134469) (lf 2483134469)) (node (lf 11068532859376786292748) (lf 1103463281961631756) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 9002984002601856041108) (lf 7010510435711887654948) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3391797)) (node (node (lf 1302663) (lf 116555346772008) (lf 1302663) (lf 1302663)) (node (lf 20669825044) (lf 134703730999328) (lf 20669825044) (lf 20669825044)) (lf 123709958095056) (lf 3408231)) (node (node (lf 12416376969) (lf 8265096208204882935862) (lf 12416376969) (lf 12416376969)) (node (lf 105015911309471) (lf 1103496271203270726) (lf 105015911309471) (lf 105015911309471)) (lf 811059) (lf 100064886702120)) (node (node (lf 10625756967207516225552) (lf 116556286312532) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1663051) (lf 828752500785184780) (lf 1663051) (lf 1663051)) (lf 3449251) (lf 105560230330379))) (node (node (node (lf 319495) (lf 954848889621086236) (lf 319495) (lf 319495)) (node (lf 3288719399) (lf 134700106776596) (lf 3288719399) (lf 3288719399)) (node (lf 66526426882133) (lf 1071957877390688292) (lf 66526426882133) (lf 66526426882133)) (lf 3350935)) (node (node (lf 5436088337) (lf 8053899304) (lf 5436088337) (lf 5436088337)) (node (lf 9076626847213796245654) (lf 1103503965503078436) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1603340847750348836) (lf 3375481)) (node (node (lf 10404224882845128286218) (lf 100063612026934) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 106115691421881) (lf 6051198663690790535176) (lf 106115691421881) (lf 106115691421881)) (lf 8121147495) (lf 139647037456424)) (node (node (lf 55528357437477) (lf 123153356161110) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436465223) (lf 7305658332095684329492) (lf 5436465223) (lf 5436465223)) (lf 3244303) (lf 123154362794070))) (node (node (node (lf 221195) (lf 1144000075715608604) (lf 221195) (lf 221195)) (node (lf 12819226791) (lf 1103472078725873686) (lf 12819226791) (lf 12819226791)) (node (lf 122059885199514) (lf 8191246172719034187814) (lf 122059885199514) (lf 122059885199514)) (lf 3490125)) (node (node (lf 10403094675) (lf 864785693569187884) (lf 10403094675) (lf 10403094675)) (node (lf 855787295844155546) (lf 1103478677137915946) (lf 855787295844155546) (lf 855787295844155546)) (lf 7315742765) (lf 3359103)) (node (node (lf 1279039888305586188) (lf 1008908579166224442) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14161633475) (lf 7010501413119470108680) (lf 14161633475) (lf 14161633475)) (lf 1007723) (lf 954863185621057590)) (node (node (lf 88859811084653856798556166) (lf 123153356243040) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040714439) (lf 972878684648833046) (lf 16040714439) (lf 16040714439)) (lf 3326235) (lf 6845923339))))))
set_option maxRecDepth 524288 in
private def p24914 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bd430145b58dba16d2335c6dd0d4117a636e85e88bb71bb42ed45af8dda16ba334c66b0cd1195e33586568c8f19ac32346358cd618d2304c66b0c111abe35886ae8d3b1ac434e46938d621a4a33fc6b10cfd181e35886068d871b4436446c18da21b0233ec6d10cf91ae636886b88b6f1c042db468b8e021b0a32fc65f0d151a9e35386ce8d471b3435146118d9a18422d9c6ef0b65185637786148b0b1bf42c246f78df61612379c6f30b091b6e37c85848db31bdc2c245438db6150a369c6d90a8516de3698542802b16dc00a45b58b6a00522d9c5b3002916be2d780149aa7035c02d8d529aaf09ec199822a99f3017c67c4d1381ee0174689459d8afa1672662c089198933060448cc08147021405143c581160f12105c0670415081e03382068413019c104422b811208aa111c089044508960448224844f02241134229811208a221ec559087904de03281368137021404d40a1810a0282221c559088510fe2ac843e8877156421d44418ab211020b6c08702d9323e0338c8e9aa7355c03646318da218c20c4c30904a5061e0c48591030d067e0cf805f0586354a1c9c0690725363e2f786588cbb1a9c32e46198c321b7432c45f78dda17da6c6c07d01a608d401f80969b1703cc0944d89805e0e226c3c0ff006536160f08ca09b07072c6c0c281040b019c1024d7f80620e226bec1cb03d9328e0448ca29af709f428d45e187e614b2056c5e1015935e609f82e29aef11b42614d7581da0fcc0654d7386aa06ea6b8c66d0b891afe36a86be99f3099467c4d6f8d06101a6b6c08904e2032a6b5c29b019534760568d1d02550b5616a83509ad3019c13980ca8bc7016c6b44515815a178c35386cf0a2935a6004806e8bcb17940564d6780b604aa654c4af195135962e486868bb7176c0564d6399f607fa36ac6f50daa150a690c05b041e00e40364d0385320da231cc5c90c71003e06b821104be003a30ec4af080d003e02d8d210d4e18740fe800f000e340a690c05b0b9a17cc690465b8d9a196a683c0ad1a0e06fa685c015015a342c2d94d0d811234326b0c1cd04a919de32f86769abf013c1248d5d839a079a2eec5dd015932a605684071952176a6adcd4b06b93566072829e9aaf34b40dd42038396080a6aac05b019e025c03785c90ba9354e07b812884370bac10d4d518102086a31fc6f50c7d353e145835c8ca71bd4329462988b612f22ecc6290d4e17626a6c0e5049e0a7a30bc08501ca093c30b4d4b8dc619922ddc629002a1a9c2dd4d498aee351e2c286e10dea1bca311c6430da2188a6a2cd25057532fe65f84b49a8715742bb46e38dca1b8a6a0c5e3015934fe17283669a7b103c2614d3b8d3a1ac4383468f8dea1a3a69cc2a5057516762b384910b3934de15282b89a6b06a41a84d33898a3282698c2ab06420bba37fc7010dfe33c21fac3f5019534ae1528d2a8c4b1bb43124201838a13941004d2f8dba1862696c60f0b931b742e44d2b8572335417746518e021942694c0c706a1349e15c8d2599de15da04fc085013d18fe31f82b88ba71bbc2e946378c6e0a3a652c5430b0a32943694d1b8b861672313c5c319e1185e027809a8b7b1bbc31345b19076078c43c40718c2e18742d885bd0b8a19d403845df8bbe02b2038cd1b00e119c636e86709a47187435386749a4301b400281289a3f347405645b98b7202b22f7c6dd0bdd34762f786dd0bbd16e62dc85e08c7716f431d4d1b80120e422f5c6ed0bd5346602e803901ae345e0368cf7815a33dc2e2420384fe019c16582028bfb1b342fe4d1583c2276a2f8c66d0c1516e62dc85f102510276042809c99ff33fc30b4d13833a04a2688c6ed0c2d343e172836c8bf31bbc2fc4d0d839a08aa336c6ed0cd9342e37785dc9a13182c0de4d0799ee182a682c0b3053d186e2f886cd0c35340e094806d1a0317ac67fc6ed0b89179e37785e683e302240f84cfd8b7a1872362c6f50d8933ee30e80ad0b7a178a0f8c27b044d07a60f4801d03e133e60e281fc8c6f02b431b8cf78dda176a67ac55d19ce166a64cc59b0b871bfc2e186f18de21612327c55d193117062e0864e99ab33543284ce799ce1bfa679c10f029d33c62ae8cd899df1b84676c6f50c7d15e6370857899d71ab42dfc5bf0dc615d2674c6e30b7e19941ab4ce78b861b7c2bc4ce5850e0d5a66ec585096e33743794ce383a200ca670c691085d337e2b4859c8c931c043244cdd8dea1aaa66dc1b706b133662be859c8c8319041ac85bf0cc9335e37f8cd58e0218f2669c2bb195b1614656864099a30a8c0fb82c48daf1b5c2a14ccf8c0a1a4637286908d2f1c0434b4ccd85fa0bfc159822499971814664c6e50c81331e14e8295019533160eb827d0449330e1858592998309e41124cbf8dc61b943564cbd8ad20c6c1624cbb883210b265cc33305f932de1828300996b0c242c940018012001400083df08920e3c095867319671b342f840bd817a030c0194cb189be32be2c286b7195b1b9437b41d1839e07442ab4cab8802032a352c6ed0d4932a63768682994f16141ab86f30dea198a652c7010de1328e13e8226994315dc26c8c9f8dc21ad637a86b4993b161431886d10df110262048c9b8822032a64cc5770b361b7c64bc7010dfd32562b18578992715e429a82b899231604155831105d9323e0e982790415) (q (ReplayFast.packedGroup 6 0x2245e48ba502e605d45e74ba5979202140448ba502e22eda739c08501122ef40b98c209cd7022c04385930a8e11f261fc7911cc12fbe04a81df1759208e0428087030e043c69c86470b02208a5bfc08903ba304c5d482eb187e2dfc1088c529753312c5f882c31875208e28285848f6307840fb8bee8f23022c04384831cd51b463d88791181e1cd4368848109061fec3ed82ab022a0aec32286931c5e1faa368c7b11cd21b4460787350f220aac05d80b901160214043847b08fa1fac21087db1cc2045415d86450d2638bc3fd849b06a2208c1908ba8981f12146074e71885e0aec737c6470d2939b65d782351831304e0428089010e2eb46088231182539ae210847c981f0c2c042808703192fa600c802903cd1b463c880bb003200a4368820b0eba07b4043880f03c2303c1618be88da31d7436881e1101d39a605c8027026d399e0f682569ccb141c12a4c0b8db61ae426b4bc9810a02240438baf181605dc5e4481f8f1a0c8440f4e6384ae303600c802903d92f4e7318576976702140438ba917652ee62b18e6497532ea45e9817517712ece5d98c0c9ccb0b1c2ba8e638b821baa730c0270032048272fc4ff0f1939761528cd28fef0c8431347d78fae118c3fb4e5b810a021c244818c979b338436c4bb3979a05dc5d94ba982e205cc5d4427984f2074c1024e599a0204a272bc2731ca508ee67686a104760afa0ebc1d503ae155a72ac55703ae0c02729c1cb04093946380830d013916be02f81c10b5d393e07b8d1c98ab036406d8c549c9b0394123809e9c9715942cd427184e2089237fc6ff0dbd392626384dc9c8f39040658087060139166a38c949b7736ec1c74e438d5e1bda08cc0430231144e27785129c83022413d80ca9c7f141c04f4e3d8b66171a68ec05d1a3938ee02b80329aa3070c1198d509c7309740e1822f0439069e0d38103026d347e0cb8d1f025d38de279830f042e0bea128c25101ca027a71accc90cc938ce19682af05f535d66ba836c9c37121c70d4d759aea130a718c4c509b138be20c845d085d38a620c8e289c5b12442ce84b51c571abc3834e2988ba167421786910e09389e24484bc9c4b121c2c94e23890e10ea710c0ff02d9387e13d834e9c3b18240be4e1b898612f41b68d7506cd3866210843a9c2f1ac43634e15861a141c2c94e138afa1b6a708c2a30c8e0ae2707c57d1c1b1a4c37b4e0b8906108421e4dd189f63742704c68f0d6a135c29e842c9c0f0e1c1eb468b8842110227ac6f10d1613d2702c4630ae9380e36d86c309ed38062468cf09bff19546648d389bfb123423c4df188be37c42174dfb80fe02041784df9890a37d26fbc6070ded37d60b384789be70a8415d4df18d261ba42ba4d6b852635aa6f7c3050b2537b628c85171bd7032c20a84be9bd314640654de79a960d626f2c481081e378e23484ba9bc30f5420184be9bbf047421e4ddd822a05f2409c45f1b9d1ffe3ff84fd1025376e0a4818a9bb3181430486e31baf161429785749bab0a6429642f1854a0bc23ffc7ff0d16204c2bf86f09ba707341124dd18106020469a4dcf9a8e15d26e6c5bf0c09372e2d182fc9b9301fc03e8dc7836e05ea6e2c5bf0ca9326e1f98c9a8fff020c04087ff102634d626384f68d7f09ec17b8d3489d31afc2744dc380a202726e0c05303d936fe1c88d7100d9174601e805d01a2350436e85eb0ba135060bb80968cbb350432e83249b7b00ec1c88dbb9ae201ba260c46d0981364e04b8d93037917660d082c30251071613281c50bb1042e0b6810b08ed36e628e85929b6f0fcc2534db589c61b5230dc48b0b25067e161819f0c3607f2690c5170b4d33fe0e08d2119fe07f26d9c581194d36c61f085da9b5f01940d680ca9b5b0d8c2c94dab80de36a62e7865f080d369e29385929b4b013404f4d098bd634226cec34d069e0c1c6ce4da3877605426d0c5290b25367e026809c9b3b0abc1804d9b861a141c12b4d998662032a6bac275036235d2655c1b11955005630880149b2f0dc41c74d9581fa04da6c9c5d30c1936461fe839299570a0c6554d8b854a0bb26b3c67d07ad358e20c8d189aab12c40de4d31996600520c1c1830b2506160738185013934ae2d2851a9a47194437841198856046267accf50695346e027809c83df07440f74d198b6e18f267ac2830b4d337e023809c8e03039c04f46fd809a028a2ecc0970bb208721bdc5850cd20d621bcc37b06f2155a37dcd011a251be62e1859885c31bdc35784b285b30b642a782e08deb348c1c846f380be358a377c57d1a3501c603080708ddb065c68c421b8102086a30ec3e10c39080603082008c4f15f431346e580fa3552327c57d0c9d1b760cb8d8a8daf065c6b3400f832e003a368c5811a551b3e2c08d308d9b15f467a46c98afa337a036c05b00d901ce02d807280df016c037407580b601d227ac57f09e913de2bf84f689e715fc27944f18afe13c20adc07f02b507f602f81fc843b020410e415d80fe05720b0c07f02c10e460308390812f01f404b438f80c20e3a0afc07f02bd07fe02f81fe82570174095412d80ba04b2097c05d025d04a602e81288b3315f42cc42ed8b020bb2178c58105e10bbe2c082ee8b3715f42cd46b78dca1b5a34dc6e50d351936372864c8d631b9435b46a18dea1bca33cc6f50cf118b637a862c8c07) (ReplayFast.packedGroup 6 0xafa74cc16719cd3a5e15782da9d2b0cdc5d941df83be140c7184e9384e60822310c6b50c413a46016801b03d901c606c80709b2b34040374d2b9b2a055a038cd2b00e13a3e02981209d1b0e1c7244e8b890e10f2744c1151c513a1e25884069d0b070413581fc99bf038c66f483590720e1c41a4e83922e0e1c4824ce7884211e2660c55d19cd074e0e98cc09a1306746848d129c2b38540ee81e11071385641281e31059269e2448e1493233a0c4c8845f134d3a0e22e846113313a061858366864f15f42c0832696ff140426b47df8abe13145bf85768f931f7c3e484610f891f7e231845f0fbd39fe1518ca49cfb14046504bb789ca2eda6d3c68f0d5612e2673cce70b311bce0e086f299d333a42bd47118e8e0454388436386c6369a73dc1a308a204aa73cc0b1002e027a73bc10f1899003e161800e9ceb1b9c2bd4e738c8e0afa738c5610ae939b60108017024133fe1078cfe9cd71bfc6a14e699a5e07fa379c20d0de53996692870a9cc3059c15782fc97df15c45f747758eea34e272fc535057507260e481c70b6d396e2ba8e4f8b6e1b7a005c6730ce232cc2ef800b0255390e0fb875a9c67131c27d84d89c3b1ccc0db87c09b7f33b415f4dbd8aba16626d2c0c3004a0f126d0c19d1c9d3626090814c96df18fc3704b5783c234da5aac09d02eb2d545ab817516dd2d560bb817116a934ae00980071b7d348e7178c67821e053262cc30718213146184829906d93136032806302993086610874698870dc46de4c3f80ce018c5c48c430426319a5cac20d041e2e5261dc73905710a3e31c828e98431f440fb877e973b01a40328063173a2db42248b9a983b0c6c63d4c1b8fca1e0c0fb874a98330c6c3648357182719a43844c11890a059c0c54c0f86660c0c1b4476b83ba07843b54bf1890a164a5f7c06700ca0d0415782e297d308441078c5097a3019c032833705b12f3e2c58e668bc7172c33985e3071d1bce12f86f280e301c40ff4bcb845608945e4c2af17830c1417e4bbd90d611844384bb784da07fa16ac27f05a92ed605b80b51a552ece2b885a881a7098c06985de976302c4057837700aa00ca083c107026d2ebe0c08e20975b379c2bd438187f60e041e24ba98db61b0c2784ba7860638ca5d2c06500c6053a5d0c1e303ba1d3a5bfc6e10d6a135a411c3030b25204e26384d6900314cc29a8e708faf122425f47ad8ae20cdc2d547a98b1e0da23d0c58f0b1a06346d2818a8f0b19fc35d477b8a0a025436d867d07b11dde00d8d888ecb140c0ef828b04851d0e2348e0a83d70144051408f8db2332415c402b811e00ac3bd80bb0052082c3a181eb03ee1ea20f5c765010a0064044802918c62f1411981eb18791d761e38c6c8e6b1a5c22b402b8f2200aa38bc1150e6900ae38b808f0eba1f6c3bb802b003200a4407838903d60e1c0ef8c588f03022c043848508f51d8e72184b48e2f160438b87631cbe1e443c087850f3b158440947699a621b723b1ce69011e1c5c2b185050b02161435086470dc234e42ba810f08b60542369c6d30eb31a4c216471b812a090238bc08f0f221da46078717010a009c00c8087024204545e88bcb02e62e9a368c481176d023e368808f0e361c4c3b185630b021d646a447998dc215da3c6c1150f130aec3bac6470dd615d23acc4fd0ee91d4e0428019011200a4733473f89b21ce635c86428e37023c3b287138612021404482991cc91c2e15182ba811f1b44047877b0e160c2c39587a10e361ce437087130f311ce60428087091604740c7472b8616396a389c68f06161c4c23186a1010a021c29c842f090a1c76087818e8e373254230879c8e2713fc3d6470b8e3a1e447308743045a0064014809503ce07740428087175a2e840b88bb48c9b0ee4296408f811e39a436888230e161c4c1168029003207ac05d820b0112021c32681df182230ec739871b03ee1caa326c7890ac60aac17686550c9a0b140fb88008e2708b4014801903d60c3c5e480bb0052082c0448087174a3042385c22d005200640f580bb04161604044873f0ea60aac2818d2305da0c3c5e48ba8878738742c2408f811e1b4410c85810f1a158c24184810fae0d7e2828dce812732b469b408f9cd21b44411822d003200a439c81e7175e0d7c5bf80bb0052082c045808500f602243ac8bc9188e39cc6268bbd187630845f8825f0e361c2c38983c10786023c049819701ee07cc6854baf86be2dfc05d8029041602241b08bc9174b2ea4739871a96ff08643acc75903ba1e342b187910fae207e2ba86e10e6333b469b435f86be08641168085003200a404387310eb207ac5f7880686bf0d7c116808b010a02240438aa3175e306c5f48c11046a30646d083c918390d7e0428089010e0d8c5d9835f1cda02140438233045e2ec21afc35f06c6207c61f8b7f17492ece1af8363103e08b400c802903ce304c7398c3f16ff0bac5d9481f845a006401481e70176082c04280890e361c4c0ee8c1317520bac5e0823118a51ce67348823017600a4105822d00321ce41af836303ce207c38d871316fe052c69e481f904630fc40f4bc983ba078c3a947f7898e136239cc6d1104639ac61f84f90116021c23d8bb7091a207c38d87f70e71207e5d28219103d2ede0458087093611ea40fc0bb0172022c043847b09360d4440f8bb2974b))) (q (ReplayFast.packedGroup 6 0x15747b8c5011a913db610b83bf1d950d9627a8305043e3c0c14c82171de60efc765838706ca221c2be8ef086cb13d4182821f05323c0c1df82171d9614041c3811506ca3dac7b88a0f12c215f415186f7057a19fc7b64f71870e140408a8f6b0e16258c2be86f70d263d5c21944f5860a087c78182991de613d44e68a0710f60d944ac8569140a045473244f5860a087c110821709e93cfe22f886a86cb0c141b244f589fa15fc14c83bf0dee13d433f85091baa100c1f883d5078a023479f4365865a0b941b24f0386663c0c2d584711973153c65c4f6f87e20f127b6c3d703b2023412c4ef18a021bdc33f83d7011a09640ec8cb0843f085c77983bf043e3da47784f15870e1f7a778cef11d963c544eb89d3098a157c73e81e1117d3c5676583870a023c544428961022a1c2c7b5c6450c8e1a4c2c2853908613c567ab8f14935f1f7c4d74f159d963cc43ef8f149de33bc45e589cc9de33d742bf8f0d09fa21e477889569dd704547754f6986823d962b885aa9ec33b342184ce18afe338210fc217077e087c7b08ecb13b226f42808f6513ae3d9e22d84611dd227127b2c5670afa373c4eb4f61939a3d764e58f0d89fa3c32670c4fd19c1087e10b8ef3077e087c7658e0d1eae283c44289ef0afa04541c3850108323c3a7abc45b1dde3ba6240840f097538367658ee9022a3cc4507857d070e140470684329e6320042ba86e119da3b347ab4ee9910a268e43688870ac215f47ae421f8442087c77983bf134612043148bcb0afe3ba408a887d10d613f47634ee98afe3d844f384fd1c0b10645e649a39796085c4d18eef199f3cc44fb4bcb940a279477b887a9347085c2bf8e05022a2f2c4cf89a31c5e13f47064bcb842e381408a8ccf02b23d847748a09061e0c6c5e5895a9ec315fc7b04ccf8afe3d8c4fb89e709fa369c66783cf0785381643884fd1c093d8e2bf81151ec3200427e8dce9ebf0e1c65d4f5d8a02373a7adc4910ec53d662808ec89e5f0dfc1e243f786fa0fdc1e24ee99dd2273c76585be9ddf118c22f89dd1d96276a774ceef141e3ba44ff4eef9d963cbc77789f69eaf1a3c217842d022a3d541c3887a9eab15fc7a9c4fd0d413bce24281671de53a8675085aa9ea313ec3504f4f88be21a2733c0170046399a7a6c1e11e913d2e173814c9e9315fc26384fb195e13625b7c2a316dd2ea62bf84c709f62ea27a3cd3905760a8c49a4f459e1615d27a1c5591bdd3c7e44289b3036e3c7a675cceb0969361e045843b087a0ddc6c34f418d8e1ac44094de78622379a79fcf0504b13cf62b08ec09e77106435b4f3985460af279bc30f19b1356e6ad85749e6b11844dd4f3388be276a69ac4fb1a693cc622e89e69e5f3b2c5044f2d8ad20c6c2cd4f2b8706204a3ccc57f0996157c36a87989cbb160472e4f298d261aea773cee70e093c9e2318f2588be2772791c4631b9d3b3e2ba86e119da1a3c7674f219cde10ba77ac30f1dea15d26e6cdcd1da13c7e187834112c21906320870a9e3b15f476e4ce19c06338436c4f1b88be21b2670c53d19c13c661878cda9c0b15fc76586a11c0621f437085311c093c5e35086d90dc2332472f85769e2b04544404f13836e05fa788c69308613c3e70684309e1b132c7014f0b9b7e1b82780cf011a413c2670486e09e0f0d746a585769def106477b4f05803e07b2781c5ab1e0315142c94eff87f614b277ec4630865335614b825885e30bc466a8d368dff1bfc2ba4efb862a260a77cc1151c5d369e22e8115036e369c7174ef7822a37c277acd4b19b53bce23c85471bdd37c62b08df08b7f2714431899713ae26f466d856108c216fc3324ef1822a3b7a777c87d1d12279a776c6951dd7191c3854ee9910a3a244f74de79bce3252773c6e31a853b9622d8433085a045420c886c9dc7161470186470a7e0aea770ccc905753b7e36c8cc90e153b7635086e11a853b6e2bf8ecb0db2380c4e18871199214fc08a82ba9a3f017468f4ed988ba27ba701c57f1c053b5e17282d89dab118c769c45d0fd1333e08a8ed1199e10ca768c1b702f13b1676284ab09622b1a765c57f09f63b2a767c42f1d9b150415d4ecb898e380a1e1c11507853b262be855d1b9d351e6a3857a9d8f15846e74ea3836e3a8a762cac3095e2d3a27ac57f09e93b0e1738b269d8311846e74d9381a2364a75fc0db1d0d342606b8d08979f161c5e745e381b6178a069c07d01a53af606b81bc833f09ac0cf4e8d89f63a3271fc0e71c7d350601e8d408437099c10d461d81be1872100c26904011b9601a86e49d5f12147574e9989063a62724c4fb1c910b560d682d49d770c6c3644e5181ce394236ec05d0db932e61818cb8830b01340c24e9d813a014474e4eb98a0e3adc75c80b71d5a028275cc5071d6e0f14756801f01453ade3198eb3013d3ad61e2842106ee11026fac3c500620dfc6fa82289d67007400f8ea7844a03241e2462f8c5e13e42bf808301023a9c3ff4eb18b1a169c2d6854d05ee11e2757c16708f53ab62c7858d1d57059c752c4790aaa0c02317c58d09f2020c03e80810c5d3a76026868a8c6702d405b822500620f12317cea5100a078c120862f0c66332433f83d707060e1c3ea84211d393aa6200827d01953a9e2658e029d4b141c3b94ea38b0a18240bd4ea18a9e0bea74fc1e304813a762208e9b821e) (q (ReplayFast.packedGroup 6 0x164a32ec21f0cba210c42989d910c215f44de89d70ac23d9c6e74853842e0efc7658eb710be1214428c30702ce0632421c65d043e085c4288217077e210a428c90913b2273443081e3127d210e7658f5c8cbb087c10b83bf10a21974429884313222212508ce110b092646429899093373854746499190fa264441f484390a2214c32e821f10862656430898f910e20f443d857d03c60e1c6584853890a059c411854708f1210e10b83bf1086120424284fd0afe3b2c43f8f2310e1210e411854708f2059c7658f0d10f11976428821f10863acc10b816f024219744c78217077e15fc08a84fd1dc519761df885310c2045475b81d307ee0efc4ca865d090211c41c38f6b0e1626644a989631c1e3bf24ccc303055e0cb417e465d86a60ba44118547142229bc5318a77147e11e42c2806107d601f40ac82f70c12191c0bc8a6b0e16066c068826b0cb926564308921140e15f404a85850dee2eac51f86090cfe208c0bf83d5090212bc4fa48618a0214144904853822a085c2bf8ecb09fa1bdc70186930a7a10bc22d84631dd23cca428c21f1d6e085c1df885310a22184442892b141e2814242830702ce063c282857d070e11e408786f7082e3c42430c4fd1d96380c2658a0290a3214c10f8eb7042e0efc428886110f63c6c7064851890a0c1c0b3818f10a2043c40048618afe13f44308d4690cb153423c4853843e085c1df886510a626cc4d58901132313f426383871a6a078c70b84dc90a7087c432821710a6263e4958a0f131e281227ac29f09e9214e0b78217077e26444ca848110a5265608a8217077e3b2c4fb862919c126461df82171d9604540db857f09fa248c2c280950c1205fa4c7c1e30a0a24fe2be8875812a3274120486582de04547988861842e0efc7ab485389fa3b6a428c45b077e11e41bf8eef1cce0f12421c02d005e3a9a2dfc46306b70454400421f90860c14779821f1f0221447508f691e060c3c1a28d5b0b7e15fc42988651332271c27e835b0b09214e2bf885310ea218442e84fd0abe373c42dc46110b5214e2bf899509fa157c4298dce90eb15fc18284fd0b0a329c323835b050e24fc129886785463dd242ac1b706f52146421885113b2275c2be855d10aa373c42cc501139921567b389bc90a33bcc421857f10a2219c43284fd0aba373c22d885b08c23ba442e48519de6210c182821f1ef221444e78f4d118121461df88511336264c5d4850b1329214e4c8898e90a315fc18283bf10a2120477f854905f60c3c27e86f7194e19fc1438255011a37821adc6470cd20c140db835b06ba0a841438f77057121462bf830510a20a8415784fd0b0a19a432382b903b2094c143835706ba06dc4e4831b127d21462bf84fd0b0a1a841ad86e11a862722421c3051de6087c7c088751d423da4781830f068a356c4218851022a221442b88491e4e325415186e10dd633b433482b906ae0764143825290a3211478f89fe908b3c9c4004843860a087c7798f8110ea3a841a28d5b1e063da42bf8ce5108a216442988551086118c265855f054615d437086d508322142422c305043e3bcc7c088751d420d146ad8ce5061e3da42bf84fd0b0a1b6c35086690c8e1ae4370884510fa3b3e2638deb870e2dfa422c357050e094c0ec82b919260a8c23188449ab7022c2408f01078a00946f54ce5843e3d1243ac21f1de6356c43a8ecf19ca2214443857d1e3621ec2808d469d9f3bcc182821f1ef2022c1df89b50f7a26942be84811d4a05a44d48501070e1bdc77886931ad63b94733c3f10975339618283bf1cce120477f854905f60c3c08a8ecf140a283c28083870afa1614778866919c9399e4ff81151e4a200243acd5b1de6087c1df8e670afe0c1443a848109fa1bdc36d867f0d723e0c43e83871ef53e0e3148d4690eb15fc43a88770aba13f47a78dce9db326444ce4e678afe0c1410f808b1db21204752815902d213f41e1808d04aa399c7c14ecf8c5220064008ece9f0712fc1f88d6a9db30c14779821f1ef23b626adc3051de6087c7bc8d5a9f0302d40648293078a095400f809c9ef30a6427a825304aa013c04e80b501ce146c6ea4641863619021adc6090cd206dc1828cb705f605641878dc706b6023414382549db3087c77983bf1db23de44fa8a0110e614042be8f7f870e045437b8f6b05761a4c7bec54108613de6182857f09fa3df47bc89f69efb13f42bf8f451e9e351a7a2c4fd0afe0c142c281150c8e0afc15d81d90542095c65b808d02b20f0a76cc21f1de6356e1828f451ab6281450788850a0215f408a83870dee1a4c76c84329ab7118c6ad89a3934621ea6adcd5b135226d408a85010afa0e1c37b86931df9356e2318d5a9e8b087c7798305077e15fc7a284fd1efa3de443e4f7d89fa15fc1828f7d1ef226aa7bec4fd0afe0c140db8585022a19a43048ed102fe056404682ff04aa0c3c7be4f798dee1b6c1c3867f0d720f5c7bc8e489e8b15fc23184fd1a8d356e6ad82871eee3d127bec28706b53dee74683d71ef3076404682569eef07641294d5b822a118c4008d5a9e8b04544008f449eeb076415c4f6d836e373c2ba86e10dd2180c3578dc707a212e2791c55d1e453bfe2408dee9ab7118c0db8d5a89eb0fc477f416b884a05ac23c436583c238c210fc36509ea0c1410f8f031eda27644eb8f738afa) (ReplayFast.packedGroup 6 0x23e61c1810f08812236283888c91cb141c048888d89063d0a43cc4fd0afe1bdc3038ed1021e2116235843c9083043c705483b821e116c21e48378906108402b805308811dbe23089bc8d770a2c653468185ca3a5a33dc56309fa383a332c5071ba918a62af8d488c4f1d6435d45bb83c60784446456d90fe197442045658d621992286c50b0aca166220ec2a31cb50f561c38e08847f117c4f0421f8a021a820bdc46312a102461df821f09f2141c048817b1ed224fc48489cd13a6250c4eb81e30ada34ca0bdc091043e3ae4283858f0b1a13e41df88fd047e27642be8863121202544e681e30db61bdc318867d0c0e09041ea821708063a940ac817b097e271425781e9178508fe11f821f0122273c32e8507121508fe048821f09f208fc32e84f90a0e15fc76e890c847f20dc4e84091843e141c2c684f9077e0244214823f083a21ec4428f15110110763148a05108a24aa11fc21f0a0e0244214823f0a1a0efc20e8edb10f9107675c8da501160efc76d841c885316347568df507f63ac220ecf690b1e163427c841d0851143628383bf0a1a20fc4938ead042e3c32286ceb91b4a022c286850709f20efc1c38ecb0fbe085c313883a8a1b141c2c7858d107210760b3818f083a043c6ad8800883b163447c8ead1bda3ac220dcda50a0e163c04585ad1d420fec28c8633019508fe0b7857f043e024475c862f0a0e163c2c684f9077e1bdc36c8607199208fc08a8f691d063b2c10b8ea51d42056419988e51da21c2c474837f881e1302048c21f0a0e13e41df88fd0122263c283858d09f20dfc20d81151481106e08a8bca86ff281c49080950afa045436d86f70cfa1a4c1ea89e5080638bc73f4091877e15fc0488e03043e141c47e837f10fe15fc27c83c3877e1b6c3618bab10f10dfe048821f0a0e23f475c862f0b1e163427c823f812a04542bf816b077e1b6c37b83c30c6219f4303815907aa05fc23c8ea5032a037c1bf821703a63acc1e28f0d047e090409083db0de62e8a048c21f0a0e23f4317850709f20efc34080911076266c4204091870e141c2c684f905d20efc08a867b01223b941c3857f17521b6c76586f70a1a142c35c86930ede3a3421881db1aa2106c20e85ba9dcb141c27c857f0db61ae47468ee383c22272340c57f0a0e13e44928681123d266e5d586c70d62266a76dc57f1c05358e248859891fb16344288eac91f305a41a284790a9a16aa472c1150afe240447e88e511f21c2c2b184cb0546358a755c50303c63a9e262855f194139fe25f89f49ce73cd44e14df389221bba5b7ceed1c5d2646790870a89eb2dbc64a443388b6373a10fc21f086613d47b489911212274c4a18861139a078c262873f1c2934d669a86430571264627e8f69077e24fe49f8991139d34d626386b909b126462bf86d919922514733890a927f13f42bf893f0db22ea437185090b4e156c2bb493f89fa15fc4e589410ada352227ac21f086634d47b484f5127e20f4440884910c221ec1c381e3098a0a8c61d84dc927f3da469a899109fa24fc43e499189fa2644214c57f10f2211c265856d05461b6473f8dcf199210a415d4d35890a0c1c3138f011be913d62198e731ed2087c69a84f491df0f5c3c284dc89eb218408a83bf09ea0e1c7b5870b11de290604a8df289eb21840b7892112b2025438584f50c8e0f142c2802f003e028c0908a408c5304543144845870e025433d4629908a200424086289a6b087c2198f691a6a13f42bf85850c8e24fc08a870b12b53a0e38588ea9a6b13f42bf81150b0a191c3858d3519ca200422f89489ce70c0c78148358abe15da219c21f086620d448489d90a0a3c744eb48358866087c41a890b0cba273a41ac9951069383e2bf8d48932b13f441bc57f1db920d648689d10cbb078c7a444338cba189c10f8433132a087c32e862708660efc41b88350afe0efc701887c906b13f441c883510a520de3138e0f106d399e0f18e1585460ae2707c57f09fa380c79f8d469c1b10ac72448378c4e20e4420855d1c1a1b842ba845f106d383635a899a9c070e1c27e86f70db23b2c33f86b107ae08cc7464627890a0c1c7554433843e189c1df843310c204541df8bcb012a28146f9c1e3070e3dac1eb82bd0cfa14ec36d4bcb90c2248449683870afa1bdc34984310832244a219c86102de10cc04a8df30afa1bdc33f83d7070e2f2a6f9c115140e078c1c38f6b057d378673985848867218408a8921125a0e1c2be86f70d2610cc22f89128d031b6c3618baa8c4f197410f86268cf704541eb867b0d021a4430484311bba105c670c15908f1189e27e81150afe1614323862719c216442388df306013386670857f09fa02541e181591d4a11e4181837f09ea0f12670c4fd127e248a313c57f09fa1bdc33f85850c8e182408a83bf0e1633842c8848108e20bfc180830f055e34d4672895d12a2189c04a83d5095e05fa69ac4fd1a69338627e8ce1022a15fc2c286470dee1a4c672867f077e02541e183d502b2100c23c84bf082e10bc6adc45f08c6276a672c1e3057d33866728ce09a6b24fc4754ce58aba15fc27e8ce50c52373a672c4fd0afe1bdc34985850c8e04542df82bb1d063df2670c991124913d606480b709e92eae265850b09e1264627e893f870e214e263857f1815214675b885090870c1c0b384790a8e)))) (q (q (ReplayFast.packedGroup 6 0x1e22662c167090a0c1c3ef8440997312347574271839a09c264ac3cd0965324e24685aa93f7158c6a449ed93f6191c4f682b8987713f44e24bcb8a760ae25e1c2a30ac60b12443c28b06ad02e605c8886977b15c41734bab85660bea5d4c3f9094d0ad6183818a85670acc15a8032831f021c042818e93c30bfc17e80890a9e27825d1ccb9135d290600e809e93f71bac6eb49ed8a7614d46e749e18666333417f89d384fa16a24dac2fb198a155a4d7c3330b55268e1bb83c492a315743c449018996142c71b8e4a91fb13f4282892a91df04740c84681865a1a02472c1dd0571221e06281b1199922062b18ec090e7043c3c4486d89221184660471d8db21b6c6648631057a0904046871c8fbf043c0c5467f855e0d0417e467d83ba385231fc66306b918260db893f02fd16c611a82be8adb15742b1896288832394297853b0f1110ee6a1841b99421b8429f863e87a714d461d43c38a0226a20bec4c51cf902f60488483017a10844a8847882d724b42818a06817b02441e180bd0906108423c81690ab2208c20d850709f2056474c83bf10e605ac507888511fa24aa0b5c483084211e40b485591046106c28384f91d3205ac443887b107a15f42ae81e30db233246e7845b1d36382a0b5c483084211e40b485591046106c28384f902b20efc0be845b1c1610ec087838302d615f41afc6f70c0e19fc0bc84b107a505f62ac84831046141c27c8421077e3b240b5c92d140e02540f1816b021e11041c183d711de19f429b86da82d705f430286091992161429d82bc817b024474c83c30906156405e8f6902d608862838dee82d7120c210847902b221840b58a05110a26cc4ff892b141625840f18901098a0a8c2b6860482d705ac110887b107a3aac440422190c2120c210847902b2274c0878e0b1d6a110422d83fb1a420e0c2d6855b1dea26ba0b5c9f512323aac4fd40bd8786024474c8483084211e40ac835f0a0e02f45028a0f110a26cc4ff85010afa1bdc303898f1da102f61828483084211e40b58e990ab216c43ef845b08c2382c21d805506ee0f1405b80bd1d3a088412b825503a20a1c43689a10ab610ca3efc9a30b621f7c4d48f5913691f7e0ac87df131f043c43cc46b1c151f7e7688dcd10f218122d8c483084228044fa857d0a0216c41c187df13f50d7e04883c31d32120c210847902b20efc430887306be283c44289b3125615f44c7435f877e02441e1842109063a6423c815910c221cc1af845b08c2382c087886d13a724fc768817d012a23fa49fc6050c1233242c2853b05750d7e1df8091078610842418e9908f205644308873127e221c42b855d06bd24fe4308483084211e40ac89d3127e26d24e9cec91bb224044964873940221cc48c88fd8afa23f21afc9d3110e20f42be835e93a715d437086031eda24042be892c935f26a447f8503135d24fe4d488ff0a063b22494c31b0b3923b60f181e11125212e0f181e1113520fe18082fd04f6089241dc55f0ac227b22d8c6d9199210ec220845b021e397c6e74433836e3c1a1e1c3c30122108424185b10ab2208c28384f91d3215fc1df8433107e21f40f184c70db23b2c2b6821705462e9c42544338786024421084830b621564411850709f215fc1df8433098e20ec36c8ecb042e2e9c47882a3113607842b6483b812216c41e1865d086515b666486b1057a23e426e44338842120c2ac88230a0e13e42bf83bf12460254235843b0db60e0c6b343c38b6202442ac84831046141c27c8e99107615b42ae83c3098e10cc6c2882488671564241882308423a6427c856d0786131c2ae857f03c61b6435884dd070610cc21d43c38afe0f0a2b6c421090611e40b485591046106c2838e990ad920ee2d880911252120c210847902b20efc2bf8559104613e441d86db0d862eac2c286090cfa141c49f8ecb042e2e9c32e88ec90771b64664855d0e1620ec6e7493f927e247a494c421090611e40b485591046106c28384f902b215fc1df89d30ab2208c28384f90afe1b64371865d106a24a24e9c8fd1249266e087870a88370ccc20d4901812a371a472cdcf0db221e629a8ee08b63266c27d80911d32239421084830b6215fc43c883f03c61b6435889d31c9121e604884210906266c26384fb11ca16c41df887913c2240243cc0910842120c23c89511336131c27d88e50b620efc43c891b13c3078c04a88ef13a70e0c235843a90f31084241847902b221e24cdc0911d322394210848308f216c42bf892309fe26ac43e815912a227dc4c7c0951d4523a60ee88ce8b63024474c88e50842120c23c895111d213f42bf86d90d621b8c664898f0b62116c4f045b1906a16c4649498f89fa15fc5de8dcf1926157c2d848e991ca0efc048857f0842120c23c815909fa2544474898f0db21ac4235843b070616ec724498f91f623f637b80950c0e19fc47e48e989fa0244210848308f205642bf86d90dee1a8466486e30d62181c33f8663131e266c4f0845b192632544e981e31ed223a24f0c4fd09061084795843a93a73b2464981e31239266e768810f087a116c2bd498f8842120c23c8159077e263c49f8916931f1084241847902b2336c0db8dc71da20c3c1ae810f087a3ad422d83fb1d92324c2d68235124925464a883c50062009400f84691b0d25461f88de2927f025447ec3d702fa) (q (ReplayFast.packedGroup 6 0x26414b82548fbf005c012806300d20e241de47a182ce11f2278c4c709e1147628e8592856b0c1c15a466f84ea0d3a0e9c57d0afe27620b5c0b909120c1c0b585550a92164c0e9866e893311b469e41d38912059c23e8da50e56122418381671bf2127424c87a1127a10540e9451d86660da428e85a88cdf02e42448549060e164c2aa87df0cde02e23efc2af0aaa02e4244830702ce37e423e849d0116333405a87a08cdf126c6fc42b5865a34fa0e9cddb098505ae0b581d302ce02e42448307107e0c0415a818d003a3934380836d0292130a0e9c30702ce0c043ef8dd5060e02e42448167107e00740c5830103a600c442884990cde130c1e2813d029211f42a682de8fbf02e424480c7093a37d475747598ace24b42cc4163860e0d140b182fc8d63127c2d64429891237b42d3423d8686274c17d416b8172122424d8eaf0852210a05cc23d08b605ac05c89f50afe245c27f89f70d6215541508cd3021e356c4e1848b08791ac6440823d02d602e44fb8d5b138508f60b580b913ea15fc48b84ff13ee3b1c4ed40b982d602e4502823d08c2279211ec23d02d602e450286b1110108f605c816b139a279420c8a05060e059c24287df1be102e63ac8921110205ac3ac830702ce121417e830f017213fc483892512221f7c71440b9860e059c17e830f0eb202e420b848502d608f4481857f0dee37cc3498dd69207356c79a47f7854624bc72247598eb2122c2108946847b08f449087f6847b05ac2bf892309fe08f4245842102ce22046fc847d0542240a358c48b055e0a842aa81671bf211f41fc86b1021e1e242b085631299251e0b38def1bf124f6663836c925f116c21dc43b087924761f182690159246627d8d3482d705ac64f855502ce02e46fc84a3090a378a481c4a308761ac62458eb48877043c66943d387a613620b5c88102d61ac448c81e30a0608f43ac8a010aba10ea358c16b0eb208f448186b109f6131c49746b189f615fc4e4891d0db233243588a10920705ac11e875909f6240c4a3891c925f15746c288b908be2312496cd3b08ad244e32f86128dff157437f490d927a1362481c4fb1d9105ae440816b0fee0c1c0b382fd061e24344818ec909f6244c2488e6a920711842318902921b140c24281670aba1bbc2468e0e82d722040b547358e6a1b7a3fbc1670fee08f2440c1670fef0c1c17e855908423a6405c85a31c3d1e7627c88228cbb13ec3fb416b847a1d6432e84630f3a24b40b589468f3b08f43ac865d08c60c1c0b38301042e12142bf84fb0db23b2c34883bf08fa105c6eb465d921a19744ec423d8eb2359c11e8a091246281427f879d0aaa1a843818a051bf212342868a028f3b08f43ac8d67141227dc502892309fe1a84381830702ce0bf4187871d8b3a279a11ec23d1236078c4ff8881195e1e7211ec8810eb208f438e892b098e24bc6b3830702ce266447880b9122a105c2488ca48e3b1d6438e88810542359c047471d847a1d644408d67060e059c242899905fa0c041878217198a32e44b081e30e3932e618381670602085c17e830f090a22043508e351d961c0c29a83bf19723362662ce5b12c908f63ac88811ace0c1c0b38c9f05fa08f4187892f0d421c0c2ce8914993f1d64490c555017108f63ac8d671102161431a8167060e0c0410b8921136608f44704921910237643ce48818a0613ec495471d890a059c2b482a3060e1c743778217091a3a923cec90b0cba275a3accc9f0eb222044e1891713ea13fc2bf879d13b5220664f875911023314490857f122221843ce4cc5993e1d644408463060e059c242867f198a27944ac8561054634ca662c57f09fe391476389489103241c4e684ff0afe0c1c0b3867f137622044a04c9f8eb2273c4918a0513ee15fc27f86f70d260c1c0b3848513ce1f7c7174a118a06078c6728e0d13d9251e0f189ec927b1ae473a490f9e8213ca482c0e104c618da20ec5630839239e183893c8eb31d6418388e7120a24f44a3857f09f6243a4a3c91913ba254c0f1845f09e9243e36c879d1992243c7338946920b0c1c4ff89df120a255449ec1670cfd241620c84c709f615fc71b48e7938a271c48289b9127a131c0f1856119411d6643088e70eb2118c662475991ce0c1c0b3867f1422258449589ef0546078c22e8419057219141c387589423239c18381670cfe15fc26386d90d6228440f189151caa23c2508ce8d11cf327c49e830702ce19fc473493d8a0613ec48448e7927a078c484890311ce15fc440493d93da11844de893d0afe284264fc3071216275c281857f03c6059c33f8a1112891fde2ba8c9f0fed38de35b86d8994b1a8438185690d9232941878e369cbf078c7714e5b83c60a8c38e46b7854615bc35b4e55854615bc79d4e4b8a4e0db2724c159031508f60f1828b047938de15082fc9c6b078c38e4cd79d76335c70a44f3898e13ca70fce55107d383e048847a90a312140b3885108f502e62428167060e37e423e80b9175137ce4e889bb0ace37ca69ac1e31a69188631082149c0738d415d481388623ca4409408f83c6023a6f7c4a31bc711f408e8eb49bb3078c657486189fa2182657c57f195e3a32337c7010319179e2f3866e9baf1f7c2174dd58602387c17e4d87816e129a4f0c33313c133361a78ccc9acf15f42bf8a0e9aa30fe41e24d338fbe) (ReplayFast.packedGroup 6 0x140479e4327802a1d342308e710dc21a3c248848d0a8a15346fc8737064e38bc22087dd09f2120c4114327821e045443c87dc83ff07fc19382e50ae511662c08f3c864f0c9c00a874d08c239c4370868f03fe12440328bff089711ac3a6806500c6348c3ee4327802a07fc1934329822a043c43c87c4864f1fb47b987e283ff00542ad857103fe1e0c1518c1b17a60b220ffc5710b2a12343a680150ab61184249848f064e1e2c1518e7117721b8436f8ced0c920b240ff841918821f420ffc353089609ac34b806500c611640e485b706ea0e4433986750cb633f419481ff1a6e3294107820d0ee20a645b4444b84d601940318581143e0ae4194820f038239a432c43278e9a124c00a84610b2a12341a9855b00ca018c22585750dbe192434b8459064e0a8c1648bb909c607dc0fd841d0b02287c3c48329006e19642e48072864f156c23085710aea1b7c34b84590dc21a3c67683530f6218642ad806509ca138c19385b70b422a6a30cc06700ca2a0c2db84c50f0d0c9e032806309c616dc5468a1f05720c9c10786191d091ec62b885450a9a14ec1528779060637e438c8f3d09f2164c2418ef90efd112e2b8848d00d2019c032841908962fd46208c208e6b1424660468d89ca33022d1c6ff05861cd4738425180ca0b0c60040158e9a1ec43f48dbb16ce2f7c00a859f0b462bec40a85710f1e0a8c3ec84190ab6019c032806317c6094457b8c8309c216dc3468cf31c5d09462ad854500ce005c0a48a65022a1ccc185848506d20644128859294cb10645328e2e97c71f6420c80670042005c73b8e811c5e0484532c68d17c6299427085b697bf1ec45b385710f1e20543f48dbb0fb20d4c034806700ca390c63e8bf5024e31bc5c3c06900c6019c5c3814917be30ac72ac115022e393606b81bb1a5a01ba00ac7b10fd200545b385710f1e20543ec855b08a22bec72684c510153936033806515060a8c20c86d50c960b2257dc8150ae2390c3c740158f621fa46dd874d16ce15c43c787d90832156c40a80150d32115c09386ab054612cc25a80df15f61a5432382bb06a6019c0318115022e06ec307875b0b9207dc0378b8c95f7037c20c835300ce018c2168e2f022a06ec307875b0b9207dc31f8b8c802b0a8c20c870f06a601a4033806500c601643478e2f022a045c089875b03ee31fc5c68bf715f630c41c581270daa035c0dd84cd0029302620c806900ce018c6408c8d17ca1c0c383868f0d5e10b4259838308060ef25b3c74d0f62208472280c3017e129c3ec87e91b761534034806716ce32046468e4d17cb156c2cc84e510292d9e3a687b11042391406180bf094e1fa43ec8dbb0e1e0d4c2ad854d00ca018c02c8021002e0ebc7268cd90b322d9c355868f1c5e043c08a87331bf21ebc0a6832118112d9e13784b3096a0f8c06f8199015a176c30885c5037605bc08a812116ce18fc5f24e4d80ca018c38186530d1e38bc0878115029a1ccc172830b090a37e40c5878f0f5e05643674c418a9a120c5e8cda508ed1ec6034806700ca1fa43d88bd117e631bc2248bf988d631d25e8c7b10eb61d34033806517f21e3c5e882d9104239141878e4c97f307dc40a47b18eb61fa400b80230f62205440581ed03c22fe40fb8c0985ca1e3a5fcc06900ce3104224846b18891ec65fc878f00ce019400b8023102a202c0f687b097f31d3406180bf00d2019c03280630ae220542538e4517ee2db460284e5042230242908bf89c9b156c37785011015391641084910fd138f608e816c9c6f1e0c24887929c6314043fb4ceb88c633aa6c2c06900ce31bc2288c768ff3160415285b68fe338f4036474d8e9a1fc43fc47f385560c4416244f389f61ad43628e311b0a13ca3f8c7f30fe136160ec821704a51fce3f984c50abe14046c24e1985ca2f426ddc7c90fb211743fc44f189f613c23d0c4850f4113ce27d84f29a8303446a0498b8afa262a37ac4831c3116e602e85b88017017400546d789ca1bd45db463f807601ba2f1c5e319661b5c00880051b7516c60258ce2847716c411cc583047208ec31f45b18d421b643318cc90b620d72715c4b31c56336271ac46d1c3f120424d84bc9c1f045469c4e0d8dd620d2701c4691d1537a628b8de89beb127c6904df386760ce40654df19c0624ea6f7c1b70969335604c8cd49bdb021c045847c813f038c04f49b78bf2171a4b2c965136d0b8624882e09b330a946cc4de3823a1d0a6ecc22f06ad262e2c0857f1315375e2828dd58b02024a180c08701120c02443c315110d34ce0458d329b4306c417e4d99862a0bba05dc0af01760a7a69dc0c91a7534160628d049a7702dc14f4d35839a08a2178c21905e134ce1bb803299cb03cc0954ccd85320962662c29904a60da413d822a995f32bc1734cb985b632be0a182e28a370a0c28d498d88a236824b2c98d0622259249dc31506b105960b28478925f24bc49d4be9806e01ba5bec505048524f649e8b7d17d230f2652c1dd1a6d327e23484c297230144380496985ce04cc0a7493d972224f249dc969064224ea5c8c213041a2e12508c1650315274e3ee845d0fd9251e09a814e927b31945f48b90925f0c6c18a8936925b121423b479f8f3e12443cd492191a607dc4fe418d81320632481c5771a8620ea440cee71b79214604c8254907f0cbc6cc4297861a))) (q (q (ReplayFast.packedGroup 6 0x129c5f68449186d07ee0fd87e8854f304c49d41fb88b607fc6dd41f9802a142c286876b054e0b3c2a6855b0e9a1f0440a85710f1e0a8c33a87d908320e2c1c6870f00ce018c02c841f1c3a06d40dc86ad0c961a6438381fb08ae04940fc41fb8ae21e3c2ad87f30d9e1eba0fcc2a303f607e42718d0b0a861b4c0228e108d9f153c2a686ce8e0f153c2a685810f5e1b3e0b38df9060e372a356c2a300ca018c676868f1c2a0aec65d810f029a053c35686a10b021ebc359c48502ce0c1c6ed46ad89aa202a20fc419054612d435586ad0d6633b4347869b0cd2385415d8cbb08ae107c1ae8359008a0b0c5598b730daa084c06c87608ceb1d34033806508d607fc70e8beb096a30bc562844f1b6a1aaa167c50b002a1534367850b0a1a0a9c2b8878f054600543b5855b00ca018c3ec841908aa1a64676867505750a9e3b5850b0a1a1d342ad88210afa0a9c3be87d90832115434c869b0d1e1a843568c9519750a9e00a850b0a1a1dac3bc846b0ed6143428580150f82030c05f84a7054e1bb440a838d0582019c0328bf70ef22084387874d00c61f64167830f063a0c7c16c814918622f840dc81130b710b3e7148c7b021e0b3c0a646ed9042030405f80670f1e0d3c60e42a781861dac05f84a70a1a142c41080150f821c3c3a6855b01820194031877d0fb20a9c3c7834f0636306466b8b99180638b4715821104be16661ef86ec854f10642be870f0ab6016416088150716139427185990eb21c0c383868f0daa1abc71780f9054e12d408b87688efb0054285850d0ed611ac3bcc0c3017e129c410874d0f82153403480671812323464087d917ca1c1c3578def0ee307fc399476b8a161fa2286c50b0fd2142c3a68e450ae2005440a854d05ce14323b0c4cd0fe11b3e3a6806908d607fc70e8c348a1b1e3c3a6848d018202fc034806700ca1b3c5fe8c6f058614341a58df91c3a30ca367c06700ca11447218bf28a17142c00a874d0d9e120c2428021002e04842ad85750dc233b403280630ec216fc0a687c509222ef43ee47618042005c090848d00ca018c0a6872109221d8417346cf8d9e142a3b0c5710ec21cda3b3c7211bf21e6a367c54d091a2f42286c06900ca2fec2288c868a171d3400a855b018602fc2ba86df192e142c2b884a70d9e1eec3e1850d0f791b3e36785710ab615d437486af1bde1cdc3708ced0ec31d7c2a68df90e5b1ecc394cd3703c22042367c55b0aea1ba43578def0dbe325c37f83150d9e1ca4286872c8d9f15346fc8ec90a021e8a20fc0f3083e115a285c74d0ab6142c367854d002a15d437486af1bde1d843b3810f00ca018c7a547678aea1b843478e2f0f120a8c3bf476180ca018c23581ff0e32053c15188728d9f142c3a680150ab60194031877d05461b3c3da846b19e61e22367c5750dc21a3c03280630cea38ba285c0150a16156c03280630f060a8c3c48675821e3d2a285c6750fca330428587e68ceb15c43f6465b82ce11fe18382fc864f0fb40e086d683ff122c6ef4015864e1d3400a854d08fe07fc23087c90fda120c2be84590fc638c43c1465980ce019464082c3180d07fe0ff80c3017e0c9c2538c408ae70c3c37f4459817e0194031802105ca1164196816d023a05320ffc47f02b2030c05f8327094e07fc3a680150ab6019403186590ae60b9422c830f065a33643818653029a0ca4087879b1c521e522f8c4190dc21b7c374868f192e1a5c3578e2f197633c46de8455096612d408a837103320fb42f846598fba196422c85728be3037c0dd85f1072119662ad854d061e196419687b31b8a0ca232cc0c1017e0d446fc835b0e6d11fe06180bf064e129c2a68025078a11fa269c4b30806199222cc06700ca3b5a193c1ff002a1d3422c83270b3e156c2b885750dd21abc37086b50966100c26984f50cca2e843b5873a89a7100c3c586650ec21cf40ef8786864f00543a684590a9a0c9c2698da51259134e2a680bf0162008400b816d08f216342c88483013a156c2b885750dc21a3c26987830f621c643c6877e89a70a8c27a878903b21c440ee8ccd0ece045438a449380d2018c5cd84e5173d11663a6817d88c205f2193c333064e16b2226c22101710c9e19983030a420da20ffc74d002a07fc193817d0ab615c423085750dc21a3c676844d091a11643c584930f4e31042c08d370fa2107465d84d30ff9124e2b8878b0a9a124c6fc84830e521f44275c1150e1511662ad857108c215d437386c10dc2113422881a3091a11642758c410efe1e5415185810daa13143e646198916047442244eb866616b428485710ab6124c2418c2109d5124e2a68bd088b31a3c2308e2f022a124c2a2854d0e3212146fc830b0b261de427c84588927194c1a9854d00d2019c73b849303ee2e1c63e4493821e109c1a9806500c61c442428df9029e11e43a08b8702b20b0c194417d82fa1f9207cc0f901e610ba0bec55b0e961f8c0f0817c86530a94177432783fe068c2468015064e1fb4249879f054a156c2a6806500c618642ba87890dc2043c0798ce50652194c2f685f902ba053436782e50f05186605f802108b61f242418e0b1c7a11e2249c74d064e123400a855b0a9a37e439084931c6e0a8c194870b0f1219143e484ad0c0e120c67081788927019c032832d1dad0c9e3a68491002a0c9c3d985811022) (ReplayFast.packedGroup 6 0x1394505472d8ab226fc08a886e8e531f243f44719819606ac2f847178ab2217c2318870831f043c2c4858b0ab2063c38b87da8e1f045443547078b121c1620884c28ddb16242a38dec8daf1564434811513711ab6224844716851aa617c847313691a6e04c82588c371564186861a8d33078c1b5468d9c1215e2340c1e106d519d60d58da08cb3072c6e046418ab2120c2c9460188d2110a04fc047013d17c62c58589031516de13e822a8b470fb40e083710dad16660f081dd11d515ce01c806e887b00d404b41ff887a10e421a81fe8a1b03dc095450b81ee0572270c1d7044512d60cb8e4c89270984683444b806a01ba21ec44b020f121c2348157097a053c21e82e5035e041a22cc3f1134511561df847685df121c64f42ab85560bba225c48708d210de1d684c2883f037c6aa441b9d2204da1e9c9f31396118c501438d86ee3542164c05d00be0b220c4c50703110e2e240849b08f10dd6140820886d70dac29883d286d7106c2bb428f81b20a3c036435f85ca0daa1a7c3091a050d36283882280e3097c03843258a02281216cc05b1a2d0b3e01b80f502e2035c0ae89b700dd07ee0d1844719c907e61f58d9683cf0f941b9838e839303d40ca815c837312b40cd8ebc824b120c67341179a7239bc71741138a0e32d207cc30f1925016606c806c801f0054007805901f2044c3a681171032116c73886df192e019c2ce830f024a0d4c18a82e7195e0abc3d34117822e003c02c80f90226116c06180bf094e1d340a481c909221cd40dc41c98226052422d874d1ce21b84676875f08d61f742df873718b21cb20dcc06700ca018c2488cc103722fdc6188b8d02fa2f820dcc06900ca13942498c37180a2f9c0bec0d70dba00dc6ca4117801e016407c845b0e9a39c436f8c970ac2030c05f84a700d2019415181170afa12442ce8929198204940be82c309ca30120bec06900ce019463f8bf709c2113c2db41258922158422d85f108d61f4208bc2c1001e016407c811308b6052423582e70e9a39c4370868f0fba38bc08a87370ebe0c2c08b8c110f65045e73886e119da1ca2089c45b0e9a39c436f8c970dc21a3c06180bf094e045c089844a822f116c3a68e710dc21a3c06180bf094e112c73886df192e01a40338065092216746448c77061e1a3416c878a8227019c24881f90b3903e600780590fda116c76485010fc501663f4800f018602fc25380150e9a0304033806500b2043c0a480f91042044c3c782d905be0c3c2aa82af1c520d343ec8459086e11e2089c149021e116c0f38821039238a416782c31b0903e6722874c80b3003c06180bf094e00543a68c4d08b6030405f806900ce0194031805910423914387856708d61f640be82cf022e065c3e081b9022603e4160831b19ae30641a78e2b041a097c6458599173103e63e0846b0fb210642b3870f08b61e3c3ad81250b3a38ac38187050e121a3c34d866906ae0a2407c845507be16e2092c7c100ce0c3c18a8caf055e1eba089c7c100ce018c3768b8d17c20b0401b806f0226396208bc2cf0e1e01a4033806300b20d4c172878f0eb6049c08b82c3171a39545f04117824a0a8c20c8e891c52045c0fd42cf8832159c034806700ca018c22b875916da2fdc602869907da139406b868f188632ea0fdc1271c9a2e6c5c681270ace15f416181f503e61674715870301be0f7c36a83751a1505f65bb8bd5186230dc5f68037022605f20f3c46b0fb1072625a86ab0d1e39dc717417d889e159c248857d096a1aac354868f192e072465d859d06e234c42ec400f974a0054007817d04a21fb40f3810f0e9a019c032811d0e6e20842b087891ce20a8415186eb0f2619a417282e31e321f0a0f3c74d08c220820bec00f0fda043c3a689d30fba38bc34986e90fda39c4410400f821e030c05f84a70e9a019c0328021002e008c0be812102de07ec2488b9d1b7632046038c3901ae0b3c32c826b001e33fc6428c6103ce08b412786e5178d0b3e24886ff1c521f620fdc17d021e07ec3e2425180ca018c0aa41fb8e9a3b5440087e883f3094463b417d818602fc25381f902fa10842418477077e11e437a80150e9a07ec3b8815907061d342be810f02de0b3c405850106bd0b3e3a6857d021e202c61c85011c3a334c22c82a30f1d07ee2b38421090611e40ac810f017e01a40338065004211846468c81180e113c2d181fb02de37340b682e90f121bfc154826b034217646c7832483f7019c210848308f202fc032802103fe05b438c82af0ae60b8a0bec4210e9a043c00a87e902fa1c843b381fb054a25420bec55d0842120c23c81590afa043c05f806700ca00840b7816d059e1edc0db8ed10c8205f430087830542325c79b82e2859f156422c87830f3a1fda0fcc421018602fc253848308f205643a6810f002a12440fc838b0fd215746e687b7059e1e221c5c42109221d9c15289511c8907e63a684910842030c05f84a7090611e40ac810f095a07e43db84590f0639140fd87210e16332c0bc42cf8e9a124403382a3054a1e0c340879e83f312b42488421090611e40ac817d054a1d9c3f18ed10a0224fa0becdf105761d9c32286071da100563a681f902fa00520fdc45b03fe1f2200ac1f9002a15343a682cf03f63872167c01503f2116c032806302aa2ef43f4874d018602fc03480651c8a)) (q (ReplayFast.packedGroup 6 0x15c3f88388825b046c0138559045a04b40cf841d15762944372816f02ee3a3c536441d848a1fc42ac8057071107061ed81ab0149067e2ac8aaf15aa2924372816f02ee29840a9c055024104b608d8559049e2b54028812d02670ddc1c4412d8236093c56a8051155e009c2c485590a8e2b64096806f006e2984090818108f904b61ee85cf0cbe3afc1d78adc823714ac14982990076046c096824f15b601bc2e78133078e2b62099c24f15b6009c32f861d15be11d454f81950ab201bc16785c50b9629842fb8611009a04840b7841f02ba2b7407b813d14fd04b614c82930a56046c01d812d14ae292412287f100de173c32f861d14b635441e38a54825b009c116812c82630f2c5a2412d825a0f3c56d412d8ab21b940b781771d1e0f3c539411b955e2b046a683cf148d043652e8d41148503c62ac801d1afd02962c5829b0a0e35ac6b680851cc5009e14c82871d2212fc05280fd01fe009c17382c101e229fc54f8d131966172c3c585590eee1fb2078c4bf014a046c00d829b01e2035c067809d148d03c614c802705ce0b04052814901fa12fc0788589021a15cc2e285cf0bd6197c69e877d025a29f4094c2870a421e4c54c83e31d7d043614c802705ce0b04052814901fe03f425f8aad152a1bec2b94027897e009c06b8ab6804f029407e84bf1d222b440868021004e35ac03581550816054c592410d814a03f407f8aa51d222b4425f802d0b12151c149810d036211e2086ca890a8a152416e8b1d04162b9c10781c1033d0296149802d014a15242a38131021a06a42a28299097e01ac0a682e7040a0b8a052c0a50dae12fc748802d0ab20a4c09481330286040c1058ab70be22a945688a1714d22b9c0b8820f105a20a44158831104e10642b78dcf09a21072094c0f11d2212fc0528021004e35ac20580a9005e006c2ac812915b6298453f8037074601bc56b85c50bd639ec56f83f907122b641e38ad4825312fc0528021004e35ac20580a90252054e25f803907b603c4017801b005a15641498287045a0e8c03785c50b8e17ac68883890a4208140a98a9915222a04272879c82a7054c5778aed1cf60f1c57c83f915e1054e30a803900b6156410781c103ca054c59a8387070a1d242d941539cf62edc59e8b53078e0fe45a44129897e00e407880a5052600840138d6b081602a40168a93025217142f583a3167e39ec5a683f9168a081404183730b5e2bca094c573097d02a606d80d71581029636b84bf00d63a44078829915ba00e476182c10266054c54a80a5025232cc2e5806f01b614ac5a540a5858202a405281a119fe2cc41658af48daf116c25f806b0042009c14d829305321b5c20580cb0262053a36bc45b0b12130c36b486f81b636aa36bc06b0dad21a65688a69108b1df41ec46d788b63a44434877d12d22b4225fce910042009c016858905260a6425f852b0a420e9c1dd83b3040a21146b583db10de0c9c09c810309322adc2f88b2515a22c9c53484b10efa1b5a437ce9101e216241738145027e0b0424c878716962d0454a8b5115ea2b0c272826d01be065c3ff85b88f0f21a43be8a7f08922b5a3bec7870efa117c4fb81e111a51e1e2ac845d08c21e1a434c3d914c229cc52f878d89621e32422ce910a8a15242a38131064e0b9c0a2884505c50c9e5688b1f16562c9c5448b2115ce0dc422484e5064e07844f148538892111454b484583520432410ca91168229bc35683d890230ffc1c944bf897e1c662958a36897f0a6c38c84be900f0b9c516471982361c623fbc14914591c66017801b0ab20e2404e8a31079e286225fc2990536006c0178021004e156414984bf071228c41e383cf146a28641fc8719013912fe50d8a2301be100c2c484bf1476187425786870d1217bc308819b01e206f40b887f7154a28b40818a8902a239ec1d28b208fef3a4417382c102661b7453f81150ef91fce1e48177157d095e13c8e5704ad1fc6018801f179d1fb606d85730c7e2b52289c2690a251f9e68e800b0fc300441c74109821205b23eec5bb11651f4624484988f97140427e88068f8f1f1c22f84630fc11f1e3e384610f9505fe04a811502fd1f0e20c845f085d1f0608a8cd288cf119c69e47bd810a02246cd47bb84ce16e22fec3c918e505862fe81608f631ec43dd8b59045e2d723ddc23104662dea3dbc48108f91ed619086ee8f6705cc0de42ff8112021c18182fe8f632d6c5bc8235171d0aa60f08f0b1a850446154811105751e7e2a4858b0b0e0224042830104aa00aa3cec79315222a3c06d8c428f37036c06c8b148f272a4c2958a86838f07040e382b88f172b6c2958ace8f0f273c0f088c08e5b158c6928e148e1f23b4474891687b31e1c08a83d910561cb4387878983c21e221ecc10f0f0e10ac2c4858b032202343c584631196279c0f0850107b232c42588a128f17162422d878b1a7a1e3668a88c48f171e2c22d87858b1234f21ecc50107b21e1426f478b93b6277c3c4c50106d514fe29f82b88f0f15644df89bb0f0e0dac27d89bc8f0f156445b81e113751df62ac89c303c222e23bcc0570ee335fc0f641e79ae2079a34cc5030d311dae6b880728ed3116c7628ac1095a12c45a647178e2e21f23b3c39914611d862628c0a8ebf036c31f475989f6214a39bc589036212f239acb0315da2cdc59a8b3d09de) (ReplayFast.packedGroup 6 0x2ab41b7815b1696037c30e81e503822d3a0adc5231ede2d442778b46826b051414c82e705a214ac097c589098601dc6be83a70f0d02461ff8d8100620e4a000c0550002289c0488af515ce051409f8a6315020f6422483a715dd02460a58ae6800301540008091021a046e0a18a2c821b019414c8055100e04d405283db045a28e4086840b146e037c2588407145a1a1409d85d3143635044228a19049e2892048c001027204fc5348001053204e40a0810d027e01541498091164d04360328589098612f420681af014902462c4858b050e08b44228ad11a9a09140c88a4f160203440bb8d41007a071438b85d51a5e33e43108e32800308b40488265000204340a58a890ba2051c0a58a68821b052c527400184ca056c0488027053208b416f852b0002046c0868a5315221744537410d81be080434386850bde174c0868197089204ba000c559028a0124090816f149e2a245908b25032e12c40008d9285bf15142a48ec30262051416f426582b6024402a85450a920a641168807143a28cc50c82df032e03442e88a1b029228e4224812f0bea197c38c820187be3a1a0adc09100aa0e9c50c852b146e0f3c3b3413194b22a542e88a748237295c53985d1152502a61e78b1e8123093c12380550a5614840488131023602a451241318a42093c02a85450a920a6416f880707760ecc1d3832682370244123852102b614ac1278055023602a61d983a70151046e2c48a1d145228dc098808101be0f8c0a48d1f09a228e2054c15b0b121264054813107761e1c08d4131943a28a451b8a1b032e020406f83e3025303cc2dc411b80be2c1c5a08b4b152a020410083df01be065c67d40a9828a05241de40918a4214ac12780550b1228f41d383bb076612645a88327028a1e1a02ac0270532046c02a824701220b9c16080a905960b3409480d70a5614840988cff02b709941368b088263035c02d8ae3150204c45798afd0102065c659891c8263156454086dd1a26298c5508181026504a6048829905ce02a416582c100aa091c08d8ab51562099467f80db026102a604882990252050c1a58a7d0292297c0798ab90342056c17382c10a56148456080a915920f8c0f2434b82b6020404881290286046c01c805b050e035c1a58a8b0332099c290879315320f8c2ef85c900dd0d2e06b811b02b6070c0488129029201541168197069629ac133808100b614ac2908a7314f20f8c2ee85df0b7a172410e863f09de29b40968a708697035c08d829901220b9c16080391b2a1b720adc29901220b9c094814302920b0402a8247023600e45428a67156a1b7406b8d9482530a6404882e705820154123811b00d6009c2ac834b083a053c099816f030204a45518a85160e2ad468484b10a562c12094c05500d60a64048811b048e0b9c1a5841d029e1564013813303020b0411681c302522ae453e815b153904a602a806b0532024408d824705ce0d2c20e814f0ab2009c099818102de0b040948a8b154e2cc468484b10a562cba094c11b0386015403582990122053c2ac80270266060417382c1045a04a454a8aad02b7056c68941298236070c02a806b029e15640138133030208b42898a7b043618ac32f81288a27066402a806b053202440a78559004e04cc0c0816f05ce0b0408d85890a263af430785ef025e14ac26845138332046c0e1829901220b9c160822d095212c43be812f0bda16f410d852b15551076160813b05a2297c5338a6b14c6035c1338cfe86970a6404882e705820154123811b00d61624087814f128e019416880a50696211420584c286972b0c5838af501ae099467f41e581021eea0adc5ed0b7a086a07dca89154a2c042a285490696367416082df0b2a344c0338d690be637a41ed8d210d4e2cac1fc85131645024655b80d7023601541238b010386016c048820f15ce14ac2908067164a2cac1f180fb0b8a15ca07dc269010208b431285db043a064c0cd84ef014a2ca41fc8b2281232adc06b811b00aa091c58081c30072009c14d8287045a01b42e285c70c4a17dc30a81e5012205bc20e810f03022a9410d81951aa60d5c3318ced1a720aec07d815a883b285c035855902ae116c1d78b1f09aa0e1c6a388c0812316242ac85471b86027458f801f0a562c9404883c7164504c62958ac080ab046c01c82990262100c06d806f0b8a17ac02a8a4f05ce10741608a3f0b5e050c52386dd148516be20e8a3f0b1229641ec84d189861df220ec2e7058216240a4813b14b2290c26186d7148d01560988027045a1b941e783c909a20a6411686e502de04c406d811b007201bc1e785c50bd6100c01385890ab20b9c16085af083a04840a4813b00aa130c55d8b3b151e1b5e3be8197025d107611686e502de04c41e483cf004e16242ac854714da107453845af82de16242ac854702ee1fcc20e8aba89a305bc2c485590a8e2c7c591841d86ee0242098c0270ab208b426885af0242007c02a841d0b1215642a3852b012204c22d7c16f0dca1072268c4d10a5629ca268c22d0a5613422b7c44907b1134652b86e502ee2b0225fc3fb078904c60988b38883b14ac52b4091878a3544063809102da11e20cfc3e1095621ba099c04d024104b602885590265046e14982990236035c0678aaf1a9a291a08dc11b0a5615641498299025a2b6c59c8d4d048a))))) (q (q (q (ReplayFast.packedGroup 6 0x13861098b8a88cf121c23342f98aae0be427047838ac2158c3c144f18abe158c45144259ed60aec29d85411e1d0db670b84f0801b162c1b6400b8fce003400540338aae10942118032918b117c23188c4920b0f8c20348f9809e07b2476c4150a590bd608a8de083530224754410983520bd408448e986060bea459c4010a59213e040825d0bbd188e1998268842b188c10a48319bee3b4215cc30d10fa0c34182884f054a20c40f082b90c861ae4719888490eb16ac357848d1bdd21ce18a8868811b02346e340f981f22eb20a8c2e702a121a61ac8d4b1a851cc60f08730908714042ea483b805e007c0904179822a24fc0bc48378b020c441bd482b836e24ea414c1b70ec5209e45584fb1159204e1c084768fe705c449d40a99cde0af2052c0a501511fc60ac8dfc8f7704140d6456f8ade11f2286c1950a190f5628083d4859f0654167424f81be093a100c0df04011ed62b38d628f670c2c66a47a187be365a3cec0cf0895062614c81888e0f11b438341f9888a07e20e4c17103911d2628387488f27039c6e145b180c616c23c6c50719891e1e1f189048ef711a470d47778a063a7a3b3c55d10751d261848ccc8e731214508471989f6243a38bc30313c11c1624288428dff014c671450d81a21eca0cec19d0a1910f6118843c8df70a9472746dd8352390228ac1a50b2e145213fc27f0411135e262845f09ad11062bd86e10d6a1b8c22088f90a251a361c384630d191b5e1c38f090af51136242844c8c37141c30d46a789221ed2342c30f069d19ae65f8e708c83128c69044d789ae32ea31fc079013203ba2b2c30b1a7d077e0ef85651a9d18ae244830b1aea3a02310c4890985187e0878e4889af3ca426b46158ab23892309c6f507061dea2f9c347176507be41b81ee82f304540bc45ed8336066437f45e3812a327412145e18c8e3b322eec27f0415175e2628dea8bab078429fc6db0b0a1ae4323853f09b117462308e708b3b0c542ce45bd87be178a2d7c197037915be0b681ab08ed029e232869f0cd619b4307838f0156029c0de452399ea16aa24bc3e7095a125a28dc1b91a5a01ca289c6d90a6e135a277c3871025136e6bd851b05f5127628084fd140d0b7618482dc80ab127402a441b83c2106c15f44d189a2136c5ba820f184d136e109820d16e513466118b710422307a238c53719411076186818a88371ce426d43fd86060d9a1fac30b060605b21a5cdf50e0a032a193c50510e90a6e157829a85d732b433e429b860e0a6a16fc45f1ebd0a6e6fc829b0f410b762838640853719d45d442938362129a12bc0dd04ad09a6185836884cf037c6d8405180a234ca132c5a50a35095e13185de849f0f7c0cb8449049e00343f3424f832e1124005421d81da08720f2c19b03c9091e1f1826f0bbd01661088058843b09dc1fa407381ae01ba004c61f1a2219dc2e28391001201ca005c00b071d086e2e7865f0c3906b60d6813683cb0f8465441c5833209842ed41c386f238ea0e0c6830c39064e06d806c82cb0384203415b84fa0fec1e2803108e208ac1108224826b37fc1944131861a02640c8412f819637a42f08d2081f73bec4d540a992ba26b41888984814b029449c832112cd029618d8315126901de497896480ab12140b24027804e311c1308c4a804f09741338c52800301540008a2300020a6401382e7156d009e0138063000215142a480a5029604fc52f8ac314fa04d41ec8449088e0b8c55e8ac7036201da052c001156d01de1fe80a480932b7453f8ad70ade2982013c001028a2ada000c055004e156414c800105820b9c4038077009204e40908147151205bc76181970a562c9406f84b1083e184c32f8201080e2c841ee83f7164501de295829900020b041738a69045a01dc5278d410bae18440bb8055100e162459280a91512050476184c310d2107c0c9841a815335042eb861102ee0b9c0cb841f1d860ec405440778532000416082e714d201544038589049e2b4424c884507763b0a000c055053208b400080670a5603ec0978807146e287406f819700ee053450d82cb0ba203cc36e8a2f143217b4123824f0b7a28a451281c303ca086c1ed83e1144202940d58a3a80ef0a6402a812f01f628742958a37100e01dc0008067004e15142a4858b05360a4c283814905ba04c412b820502b600c41ed8392826315142a480fb05320154097880700ee052416e8a1d0a5628dc0008067004e0a6c51983df02b604c4000415b832e037c2ac8085048e04cc0c08a2902de288404080f71a2616e42f782690c1e28f40de8cab095e28ea097c3bb00ed04360258d7c81f701dc02a8141023501de2958589098604bc086800101f604e459380771afa21a207dc589098604bc0868001004e15142a4855905360a4c14c8151009204846be87bd0262091c0c08cb701f60b747618b2516022a9458e84b105d624ca07dc151030214841d3815b036203ea0adca89164a2c845808aa516522cac06f83eb010209a44c641318b16141c12b410d821a0552097c00100aa162414c82e705a204bc51c814f0cb2289429584c3146e1df43c6412f8a560514000829905ce0b44098812f14e904c60a2829900020b9c16582d100ce08b409a8a9502622cc402e819701e61b74123824f0bda17d45838add0b7a197c04081c304ce087410d80410b66) (q (ReplayFast.packedGroup 6 0x10b2190c5010b090aae1908c970ca21b2424682ab02b2049223bc72b08ee389a010c0211cd514ce19983030ae21eb474a86a9174d14a630d80b88a4b128425e451d891a19aa279c4a10b551366250829d06d1134625185ac853b0a7411584150d61005624d8014835315846a440a181ca0282007c00f035100ce0078032899f003c37f44b5801e1b7223bc00f0c550d2e007834a80a3003c02841c3801e070a10ec00f043904be007812e885b003c5d54429801e37ca20ac00f1bd11026007883e8567003c15943f5801e39021eac00f1c8d0d8e007877a8657003c6b542b7801e326a128c00f195508ae0078cc68197003c065420d801e10220a7c503029d05d60878c5882b7126c7b4414f83c60bd2090c1d91e91042e24d838b1e5e11ea061c115022d030634987c280ab003c185848509361b443eb80550b2614a420a840d1be61ea202ac00f0da2126c2a3854500aa10a205fc10b08f502c61c3868d0a6214cc3138b7e81270f542bc406783b21d22032c3370ac9018e23189ec804b08ac2db827b0b51008e24d85a6802f37ac7948f5e802b26bc2a2854d066616b41818ea1174612040ad8476801f019c00b84d900ca018c01187950e9a1d2c2b084610aea1b843478025012605341b08015001e14842d44093821e04747178746804b008c3ca874d002e1d2c23085610aea1b8467684d9004a043c007870b1c321cf2012c0230f2a1d3400b874b08c215842ba86e10d1e009438887e680d305646ed406780ce0ed400b84d900ca018c0aa814f0eb60b94087873d1cca158c39e4067802e008c26c806706121d3c3aa85070cca20d428486e109e61d5a033c73b0d321d3a012c46b1749008e00b875a8043123471340178f2a005c241812100461364172848500421e3c3ec8733004a1fa2010c783004215d437080671eaa1f4a033c5750dc21a3c20c842d06b60e1c39240238046005a012c419022a2642011c25108d6121429240218f8a0d6c390401780ca018c00b892f002e1e540128023099e136400a82e5001e1564010802300ce0adc210855680cf0c0c28e40178f2a1d3404980170bb20cac0a484d9002a003c3cc806705ca048403480b10fd20d6c3e240b181621f643c7811516dd02c61ad877f09ea07843e6406989b20d4c399871f0e4215842bd8419123a1b8436f868f0d2e38bc22b80370969019e26c8353017e019c0318021091a26bc2d5816d06c21dd42688037095e066c1da8e4d187e05c41078c14802f1e643ca832b012613642ec82e50292005400783630186037c00b85870b1e05d41b08db90b51005e033806300d21dd400b8593144a28ac04dc20d144d005e26c80c1017e02c40318021002e008c18483f50606026a034c4d900d2019c03280631b5a0d845178a1b144e287451981a104d60b0c07983df0e1a16e20bac58f09b20da43ba83330d65026e04d822302ea1ec438a46b3817e00840b684f90162018c00b8b550f450d8e26c806700c6288c1b184d08bb3024c292c06500c6008400b8d888657024c29241219b761ca2061c0930f2a030c05f86b3094e008400b85250242019c0328063029a1e6419583b517110cae2ca83b509b20d4c032806316ca2dac5c0819701e608345c98361172e09ac16185d91b1e0caa359c0930f2a1364033806500c61494359814d002a003c2d5879906c20ed45c48b81041a2e4a359c0931cd9149603280630042005c4004405880a342a049c7410a4a1ebc2c0880b03c2140404945258e821f643ca87a70e9a1acc76985248e831e5400787990f4e1f2429281490e8213641858e790321149626c830b0fbe14942c947df80ce018c00b802303da28e457a820f15b91e9e26c830b00ce018c00b80230f4e164c0f68ad1145a083c57347a789b20c2c725477580ce018c3ba87a716c208345b147a7841e084c5ed47a38e661a043924799802e008c0f6477580ce018c5eb8b5f04222f623a0c4d9004606246ab834e8a4b14943ef468b89061a2a398c3071cc11bee1ef838e8ba30c446ec8c9089b313642e8846b08da003c2ca8bef0df61d0439887e48e831744235846d001e2fbc37d874110161fa43ec87af098a10642b5858116ae0a9468c47418ba211ac236800f17de1d043f187cd0f461064152879910051d062e8846b08da003c5f787890df71d6c3a787550e8e1d2c3a088350abe131420c85810df513662e8806500c613643ad8755106a1b846768775001e2fbc3a08cf31a711dd626c875b0eaa1d3c41a86e10d6a13140348063081e0ef41c18b7e89b31dd43f187a70f2a13623d3c7e50eeb24ec398856b0ba21e540078bef0e9a019403184d910161e8c2308cf30ee913662e8800f17de13140f087a70a0213623d3c6bd0d72191c3738b57106a1eba398c5d10ffa205440c85610aee2fbc37087310f4d24ee2ca800f0f2b119c3ca4939861a094a335c4610cd524b6262841a833b34040ce48018242053a3cac46d081e1f7a346c5010d1917461738801127224b449d874d0f8a17443708ced0ac21f240328063029a043c00787750e161e545f7877e92770194031892e9273200403280630fb224be2358154925b11b4128480180ca018c6338800923b1e0c675490f833606f2400c25108b620043f4846d0e9a003c71781170d2a1ebc3238bef0e161e3a451c4691c451f9e3a587c30e8d) (ReplayFast.packedGroup 6 0xd3a0fbc1f717751d4e08a8f168e9715dc3708ced11ca14ec6a4474383ba27b239cc1ab01951cce0ee872c8df315742be88611a911b262ae857d1a9219ee280867a8d1b120423c467b8a0a225231cc6390a45163e2c7840f0a5913461158db909a118e67a4849a8bbb25fc4b9845d12f115b64678f3d118d0cae283832a8aaf229c34688a8864b13f419241d783ae00922a5c90b122a117448d453d92b2250c058895289af22fc46b88dd11920e1c28084d68a47333c4e744f386720cec270c6c90cc912e679289c4893727bc4ff845d13ad123e4fb887d036e26aa220c33f11a6232c22e88c081f703ec504440592ce25ec0db884c862f279c4e78e2f13ed086610c8a048417082c2ee831687f716042bf898883e3328c0f885a8832700e40c9438b8a020e2a1eac5610abe278a1e6c73308be118c4ba438b8a0a249210cc9830432248a019c01f0062022c01943858afa1be21b6c9ff092227ba1a2c7c70fb61fec22e87ea84e302545be4245848a2e545c1821118ad091663484e1188905b612f816c837f0ce4097416d81b20844148863900d9042e122827081930db471940bf81ae06fa017c0c91a51008e27985710902056c24d8023017e0fec1e2810b005e05b2020cd990fe634e200dc01b008225641a28041003625644a980b1128614044a684610906108422043458a02010400d8e350ada1d2c6a44317850216a20bdc931126602c449a417582f62502020c4fd0afe1b64371854b0aed006e2b183170aee1b84676801b0cf60a8c6a2810f008205d41a2887b09d61d0c4e643458546158c6a2810f0aee1b846768699107a13ac3a1890882eb0d14151856302ea3512020c67b00360c5c4308345017201021a2c8610e5a158c2bb86eb0cd21b843298ced07aa15444fd43178cf60c5c4d443198aee1b8437186b50a250c5e33d801b0d3223fa0edc78d105d049e2c089fa8037006c33d81270ac615dc3708ced0e161ad437181db09d61e3a0edc34510f6218c21585010a25049e09385630aee1b84676870b021e0c62093c01b0cf6158c1e685770dc233b40208501024e21ec27589cc824f19ec00d83cd0082140443d89f513ca06dc2308de7111a2602020c5630aee1b84676870b0e5a010436f864905460b2437586690dd21abc35a86e303b60c5c08884eb0faa27144e6812713790c5e1c5834483b7158c2bb86e119da263c385412788c2049c0db8cdb1bde144c0ed84b9062e123c1c28404886314f421843cd879a19ec00d88570ac60a8c6a2810f022a1d0c4cb43cd8cf626a44d085630cf6269423085750dc233b435a86e30d1a265c280870b0a260b7e087855680370b7c2b185770dc233b44cd801a85bf158c3a985770dc21a3c3d4867b05be1a344f28e2f021e118c65d86e90d5e1b7c64b830d0a0e1ebc3d183cd0966123424287050e72164c2a2852285bf277416f89f48f5f158c2bb86e10d1e1a344f28e2f021e3cf462c85b88f5319ec30d89c5137a21642b185770dc233b43858f3d021e160462c89708f4f116c70547a38a0212744f2892913e91e6622f80928ea71f4433d89a50c36265c05889a88d37141c3a9463f8d9218fa195c7bd06561a6c065479593a2117c4f444379bde1fc4768431985ce10da093c319024e0b1a2abc3830d1504260848556886f121c23484370885061e2418220803712242368151034e062c0c384bd098606bc728801b026d1e3e4e688bf0f1b078470a43759d260dd4296476f84221dba1eace6707a90d161a2887a8163118c0584725861206322e8c0e1120910f6067843c88e314bc23845bd81ae16f2084c54f02110b4e16987ba89df1404277456f86121e32238c58308e1125e0cd8496838b03740e242678336099a1eac5d113010e2e392846310b50d16049886281ff141c30a40c781fe0f140638e210add04262aa810907150d0e1a2834307a91e0e08e848b08391d2e71a874a8eeb05543ba81ac8e7715f439d477f939a1dee4fa85bf8b7e21ea3bac15701fa05523b7c25f051d1d6e2b1855f12ad1ca6231876e847f1ca4231823e8eaf13f44fa40bd817a11ea3aac5810afe22b23a7cd5b1ce513662d284d88a97157c2a5451587de1452216c30308591d3623586f48e9715f42bf89628a9715842b1894a80a712042a580528e8f1564110474181fe382a084c49b021216aa27ac1dd09e903067078115018219121a5c3470ae2121c2798469069515462c0857f11ed014e2a8849b1026008a027c04f00a606421a3c3470a322eca2e1c5c30f691cf62448cc28bc715f42f14437886e055a39dc57f11c50cfe462833e8e6725ac230896c8e53272423089c08e4b3d3c42e44f38ae20d2427947218902164a38fc2791ca6094a38ac58d093116e62c085b88e230c2c477456f824a0fe407fc421090615bc07f847c8e1b21fc04a89248dff02cc6c346dd86920d1c36446d1803e0f12364c40b0826032a31fc0cb065618fa359cd7905b50cfe45b846111710cf619e833f01951ac625381ab08f9095612988f904a91aa60008d048d2f218435041ef884207ba328c7ad08023a522f1c5050bc514962368525041b083426143fd865a0ff223bc2e508da11da315c3371a7d07be2ac81ee8c4f15f464c45d98afa15fc50345b98afe2602054c419022a02a42174579836e1596248866a8a9b15fc46b442d8812))) (q (ReplayFast.packedGroup 6 0x840ec836a8043023401080230486043c03185611a9215fc43c877e80c7008404689e50afe014e1ea8d4880470a6c029808d0352008a029c0210b02014c2ec4023811a3c74010802313d1014e2b8802102b6014c031408d8536141427e8021002a0bdc07c808d1352279424e887b0eae0d040db851d1ec9023600a8021135213e4122887b011a1d5a122c021048a245c2bc891081f30054010829b05ee13f44d4831910f6279424e87570ae206dc23080f90cd50c666a186df192e0c6416f840512f615944bb431990e221ac2ce884c85ef13f417b84f900422794430887b1dee0c1430a89cc85ef008427e829b05ee27943e5849d10f63bdc1a589cc85ef157427e82f7004215dc43d82ff85be260217bc021002a26a216fc6e10dd633b43298669008102360db887313020abc0db83050aba350c43484330dc20c3c1438603178209640ac808c856f121c3a3429d822a0afc26a8f60821302543b24021856e0a6c280868102120a7413d838702b622fc2bf80208213042415bc50104860b7c13d410985361404340829d04f60e1c3d88d4700460cfa029c5590842014c084429d8a021a0413d82430706043c345850104f60e1c78e88c28537005400d427f821e380a13dc3190a6214bc60542458a0a20e2121cf170a5e14ec6a24065842201920f2c5670d4d06b624084c282d309bc28a412781be0792038c533133101961ef8070805b239c14d4021867e351a00ac021002a01940108015005a141c14c87130f6609a419d841509e500b600a802d01722184093868109e205a2093c0b9024d05a63aa8d4881ff16e46a4405590ca169a016c02100aa005600a8021005a030619b834e805b008400a80c1005a017c3aa84f11ee103063c4802d804200540c4874919be030402f80ff0b6e1d6c016834f0b7215dc6a486e1094e33b42358f47035a33ca07fc71309e60d3a060c7130612030426c837e8183103c332405f86660d3a00ac02101fe0054430817b00be1d5434c8629112d017e4308680802b005407f88610d021a644498891113215fc79e4015802a00ac01081690672091400a805f048603fc060891909ad090e15182a5113d03064458891104a03044474169802a00ac0b4405f802a03fc0f0802b02d2008400a840f00be1694260405f881e09fc19d802b048602841b0822b187a30945df8c5f18b6127c02f826d00fa03540f28c5c8487103c38a852c82d300841218168848b379417784a1056d090e28c840f04860a7425084c084870da42c8852482d316b424f84a10456163c1b44015802a008207fc02101fe05a40bd88610b7215b443085b91a92161429a855f0c8e239448f417b860618aa0b4c0ff004205a4093c17b0cf622ac09388a082f705ec2b188eb0b32375c49a417b90c235243a5827a82d3218438b875b02d21d3c0bd854d1a8d05a62ac833305fe0c0c0b4848309a20da20bdc74f0aea1b8467687430f8503fe010835f0042005407f88ab08ce091207fc86108ce00ac031817b01fe0bdc0ee8ca50c8618c404a840f09320dfc121858d0b220a1c26c852c85ef2444060890684f7160447a4245905a231c06088ba82f7211c4a080c1129103fe41c885f10d6117c27a4063909a25bc77b8976805f1ccc0f0849d005e131c11f890c805f280405889d88043018c010802f0e76235424e817a805f00bc24e8680805f17644fc849d005d018e12280ff00c612241848299031231441a787a90d7e09ec1a88ddb0e6e269a122c0ff00c61cac0c48c51069e0bdc20640ff80c603fc12280210f1220cc46188e3022a3b3c27785e10d7909160318021048a12742ec89fb08ee2572206c48906121c946ed84090c420fcc7134245893a21fc07f85d90ea627420bdcf3d119900be79e89e880431034031861b08fe091420680630a0e1ecc0108189042e1c4c14c85071a861b843298ced0aba1ea41a7830f04f600bc6d7864f1b1614242ab817b0a5a07841da83b919e63ce2293ca39162e084c56e424588fe018c0c48217081a008414c85071a861b8432987a9069e0c3c35f8d8b0f0625ec455896f08c6091223fc40d00c6141c23f440d80c6103416e855d0afa3dc42ae857d1a92129e3ab84fd0b7e2732206c0630e921c4c14c8507069e0c3c32785090a5a23b4206809d081200742b740ff861203fa1fec2e507f90e2e33a84a6866b234405888be8043062414c8309004209a4187827b066a39ac195848d081a1f5a0f5c3090532343a010c489061206241a78c51061e1afc6ed802080c7018c0f5838b0d321a0444e41eb9ee6018e36486f90716236c49281dd03d6018c4f6845b0e21018e4e882e515a2149c03189f88a4f0c2c68785270e7907ae36486f90f2a1c3449288db03ba07ac1728bbe83d707ac37e868a8f2b21fc4e8879506b51cce46180b111a91b2639986c90f791cce37c87330d320784238838b13f623ca399c6f912ba1ccc49247c3920e20e427588ea8f7b227434c88da88870eb40a2844288ff059c38287b7091a1524735830f08fd1eee489861c848b09a418786cd0a1214b41da83b904fe09123dbc30b17e11ed62be857f13e11ec62c0857f12e11ebe20c87f886bf3a5419b852106bd031e3a08e0b0dea0ddc063471185ca0474388809f02ad1ea61858d0e8e23122c38847a38f6e0e3423c478f894e36dc459432d865a) (q (ReplayFast.packedGroup 6 0xc01b8039038a176c6958bdd187a31ac0ca80fd05ae305c1bc8473099d02de04b8c7304ce31bc1ef8187178a06ec63a8173170a30a40728c65006602dc1388073000605fc63585a5035a0a4a0bfc05b038a05fa138c09718e6099c63783df037631d40b98b851852173c32f8ebe84cf09341cc8c6c849b061c5e2809718e600cc12683c718e20df46c84187830e00ca0b9c09718e6038c5e2825d02e60e6c637417381c62f1461481bb18ea00cc04b8c73079231c423a8c1702e6065413881c902ba2f7407b826684e317fc32f820084cf04e45f941c381c6070c5e2425d879e31b20ddc03304ae2f140c3c09718e60f2463883cf071a31b2030cbc5170a025c0b280ef0bf6183c143879d00c217120afc50d0792061c60b406180fa025c63983df00c203341e483d118e211d460b8173032a06ec0af85db062636ca12bc033074609341d78c6c849b038c5c28c6f019a00ec03785c50b92025c6398c2901ca31941ef8061078e31c423a8c1700fe06540e2825718d62ed463c41c3812e0f3c63940338066025c6398c77095e30a20c9c19318e100ce04b8c7300662f140f58193812e31cc05b83cf134631b20b2c5c90f3900ce0b28c6f18ee00cc63b8c71010630a40728c6500c2025c639819308fe318a0c9c0e501c6025c63980b50386064c1248dd283272e1449e81931879070e2e7865f038500ce04b8c7307c2033401984068387025c63983e1019a101a019cc2901c62e1404b8c73019a08f40728c65016e2b9c130826304ba31ac63c8c63078a18cc1c08031006609342db85a109b505960b281c318e20df41338bc501ca09c2133cc7702ca070c638837d04ce2e14074827198ca098c25f8c7884cf025c63983e1019a36a43ce41c3812e31cc1cc875c82cb025c6398c7707c2070c5e280e301ca31940b28b851852025c63980cd047b016c34386830b92099c001806e82cb025c0b28c728387070c61441d1812e17f20e1c07d012e31cc63b81c303a2099a0f5c3c918e1074602d80791709070e04b8c73019a17141e78c6d0736112c5c241b381c605061e78bc482070f1c63840ed82822fca075c17301cd025e04b851f18f1039e23a8c1681a70f2c638409781da319413180eb170a016c0738bc5006a01f461480cd00e6171404b8c7707de066c2ed4097819a03b407580e7178a30a40818c6d170a00d403980d30b8e174c63280b50366305c0b9843d012e318c1168dd28367040c63680e7178a0f2c0c3c47518e1034e2e6863b0b8e174c2e48c6504c62e1402d893d187a363411a83cb02e60a346388c170366034c23a83ef18ed040e0768c6504c603ac5c2805b01ce2f1401a807d18520334573839518de0fb41d480730b8a171c2e681c50bb6174c31d8c6b033606540cb8c77182e2fcc0818c3d1b1a08d40d9893d0519040e08180eb016602bc69582d305ae070c23981d082ff1a0c75f416383d626c417b898702c6220c0bf818713aa0cbc4fe81b7058e0e440bc8159047a257c24f8ede847b2f2418c830f1ace21520c3c55902fe0bdc0c3898682ff249c0b18883047a2754163817f141613fc21b82f482ff07ac4d88163110615f42c185390a76283449f82bb0c8a1a4c217845b02fe06dc70f89fc82ff058c0bf8882847b237c4938163110607ac4d8823d1a9e06dc4fe846904e2387c506427183d626c40b18883124e0a2c0ee85e2847b249c0ee81eb13620a2c0b188830cc618b4138416385ee261c1978a0b02c6283429489d5140613ec70986b91d9d058e17b898708ee058c1978307102e02e4283844d0a8a000411e812f016e18fa226c32f05ee11344c34477865e0bdc4c3854908990cc622d80c6801316042c286571baa07646538d8b050e085c004432f890212620f5c2f7130e12841978817066211dc27082f7130e12840f5895f066628342b4857d061e142450584fd193112861a7847685ef280c28082f6893f15fc50544318d2610c223fc25d024d11de49381eb12be1414505857f0db2332433e88de872313f450541eb87fa261c0f589270a0a160465681eb124e0ff44c382a507210bde17b8dd4886f077446f439191ca237a009c03710dd00262838938800f0fb42728009176e004c003876b072110ce30685f90a151036425840591b2077449142a7854e16721eac68f19da0a7435040418cd2191c32b804086ff035c03a436d80c2020c1f285de86d716ec3ee81dd11f5089e05c822686bf008c00d404f86be122469a8307009e35721afc0b91a690d4608e8600868317ac336845107d61f8473d433b807601bc3af80d718590cde69282be829b368c0a640a3803a028a19ac15906330c1433f42f783c2237a170c45b086d0b26442811513ad0b1e4ea811511050a6e2be8f5a852f15f41704245883215ac36941fb86da283a0fac4891aed07ce39484b883b71a0419f41cd80623c12017cd390c3e0ca2011c023005e009600a815b181a0a64134862306720cec01285a109e500962838299025e0a5c0e68024805f00bc16e815a805f008c0ad8299002a09a40ec830f03b600bc2ae8d430c9e39ac37086df07de1ad467686491c660cd429e850105462f0c79c8ea71942137c16482c703ea07cc02180f30992144436585ef0b6a07ec04987d483b71f44011415b83d2005207cc1db1091023608a882e80c7078441740238a02) (ReplayFast.packedGroup 6 0xf45e280cf008e000c04e801f18ee31d463780cf000a2f740088c1701ea05bc05b83b318d9033e00f8c77077e2e1406a80d71851007e067801f1aa1033e1c68c6d007a2f14001809d014f05bc614800517ba31d40088c1701ea04642f480f6802300440538c7318ea12ac0678c290336037c3dd81bc819f00f45e283bf014e31cc067816f19bd033e5c280db01a9029e01e8bc500060fc4053816f01d5029e23a8c7707e231d461483c5095a00145ee836f06ee0df46368c6f08561114053403d9852033c63b80e7185200145ee8177009a03dc2f4803c819f0efc067800517ba31d4068819b02ee12b402681bd075a183c636867103f20392067cb85019e035663a8c71000a2f745c2803701aa067c63940d5800a2f745c2803700de1714336845918ea31b40fc83f718dd0136639825d01aa03f463a8c73185212c4026839b1709035607e8c7518e631bc61483c918e2035425882010d1218440de850d0336004460b40fd98e609741d88c73000a2f745c2879d0b8a173c1e485f70cbe31c407e8c7708ea305c0e48c2881fb187461440eb8da2027201ec00517ba05c407a8c7501d6046401e8b8481ef00145ee80f5032a17ec0ae40ed84ee0a0c63280d318d503ae00282cf17b903961d08c6e81a703746b940b783f2179c08c40af888a11440768c74812f040c6394061878e31ca028c03b00e5013e1d68b84809b033c3ce80e50b9631dc308890e807f0ea463a403d875a31b2019cc7904c63192008c47518ed0016008816f000a00f45e283b90a562e1463280330dc900f6008804d00090046002803f002220ec7b7401180222f1401f803d009e00140088bc5009b013471f818515ce060a027c0fd0265004600880d318d900f6638800500062fcc1da839f077231d46378b850892013c01e8050809f0044636803b07962f140c08c29182e067403940118756001663980af18ea01840278c6d015e31d46398c29000a0e6c09c8c6f17e611241ef819700221a0c10040118cda17ac1c78011025500166398c29012e31dc5c28005016e03945e24005970a31cc614809718ee03940028bc481cb1e742e5861102bd00160b78b85015e31d46398181182e065420f860f0c1a17242fc8073000a057204bc0af18ea31cc072816f012e2fcc09c8b8518521eec0dc409781ca05bc63980af18ea068c2238097170a03ac2f5812b1852001428d409781ca05bc639804f18da0e6c6378097185103960728c2881d7036c1f084ab1add039663980af009e31b40728bf302aa0e6c63783410381039663980af18ea12ac09c80b3970a18740cd80df0d0e1a2411e85c90c221e7403a8573017e2f141448c3d0c2e3192027cc29070602bc639804f17e604e41de83c707ee31c2027cc730166013a05bc0031b3d02ce0cb8c73015e31d40b7841f079e2f140c08433182d02be05783a318dd02be1d7813d17e630a46398147170a0f7c06f800315d231b401d875f06e2310c2e285c70b9217ac1e78bc5015e305c0c08d9e815f16f42278453032e016c06f807f01ee344c2d982ad099a1b54274864b048e0b1204bc0df095e0d0430585ae809f000c02740519b3e2f1201fc0510dea014463a803f18e6109c001843507660e645c28c6f012e2f1430c8d9e812f1e742e58611012e111463b8c290962057a04bc79d0b961a8c2328061896230a2028c43918da00fc6398003023a013e6cf8140807f2fe41d5845b0de900f60f3879c806708b4118823518c6013c61e4003807a2f140718b8501ca31940198c771852025c639803f18c6000c124893d04360dfa01fc05b010211fa001c03d178a038c5c2805b01ca31940198c771852066c04b8c73095e0f8400185530a9e155406680b515ce075411182f905e6305c635807f06aa124a01ec1d1032500ce001809718e630a401f803318da00f45c2833b007617142fb80b3182e01441e78e4d00c22f12028c0af178a30a40598c1702e22f740018101006601443a68132816700cc636809718e611d408140af806631b404b8c2918e603ac0814051806631b404b8c730366014460b816f006631b40018c29007e025c6398b85067600ec1e785c51c9a2f142fb806181ca31941aa8c6b05a6057407b8bf280a300cc6368003185200fc2a9854f0aaa025c63980cd016a2b9c01e8b8500b60cec1e785c9178a039404c8c6505f211d46318c7107ba213a01ec033038631b2019c051170a00cc1d88c74806701445c280e3178a30a404b8c73006603ac0f5403380a22e140718bc5012e31cc0198061007900ce04b8c731852000c01f84b100a22e140718bc501d231946c9803300c30f241bb8c70807f06640cb8c6b05a62fca01ec0e3178a000c2a78555015e2b9c01f803d187a2f7408085b080a301ac02883af02a90146035805b1852000c04b8c73019a02cc1698105026e31ac15880b717ba055c01b839700de31bc2e283df00c203940288c6518e2020c0e240b7800602cc082813705620abc1698c6b1852025c639813d176231d4638808307ba02dc0b7874102a502de0cc809718e6107c0bf860f18ca05940728bc48067000c05a80af045a08d41188c3d18c6073c02b82b30445000e1268c6d037631d40b98b85030e2f14614809718e612c40728c6500b600cc06680b3015e2b9c1338c6f07be02dc63c82630ba2093c437868317e6)))) (q (q (ReplayFast.packedGroup 6 0x191c2e0835706b2385465e80dd0336051a0bfc8b1132607847a4899682ef1b840a0417399a615045e640d5922a035449540d3833209840698611015905c61a38571019604bc3288d3a82d30d242528f6482cb07a401041298a5e14ec693402d805a04a201fc02d007d057e016816882bb00b40e24157805a091a093c02d024d055601682d882a700b43c34147805a1bca09bc02d0bc902b601680ac826700b431b412188021694149411f870e040208bc1dd05e102d6281853e816313ec2ea4097812e08cc11a8afe812f2b341188ace810707845024081822a045c71789371dd61a5203fc4a3094a08aa03ec3f30e7101ee05c8227045202d4520402d810201fc0a386e10cf200b404b87d4805b0204280808300fa19e4016838307ad00b621088a3010201fc08f807b06a6006c3fa80b102421f542bd86e10c06194c6e4872f084200b409b412180a6047a040c80500ff047c03f86c70dc6050203fc7ff0106020426584fd09ed01ee08f807b106a1ffa03dc1330dc218b403e808100f60b7403f876d10c20484120407f8d8a18b403e80811ba21ddc3b9407b8d8a194c301807b1ba201fc0a98dfb0f2d054e33c8097810601f42808e0680ff047c011807f00fa0ad43978ddd0fa901ee08f807b00fe020c03e808102a61f3c6ee8727090a059c3178823148a1c142a48aa915460fe432d8eb7012e09243d941539bf61e9209bcdfb0f5504ce09b81330f7104de3df81370f71051e08f814180a615ea09bce331c2e3742099c1e10e8904860ee8750803f007c33f411f8106020440e8ecb101904666b0825881cf29a42c940c783c20482059c25106d1014e22d813300a602cc063813300a602cc17780e71bca0fcc08c848701ee041c08f8559090e208c3c8802103d20734125841108590466029813301660464181879106c5046605980530266116c063c0e7018d02ce0a0813300a604dc6f181191e3a27c405989e8823304dc08c813300a6378c0a08137090e156427d84ff133e244443589e90442350c16f8976828338d40994137803604dc02981331bc604f60108c0d069504de029845b026e15840d4853b1082351209bc5610aee13f41e1813300a6121c2ac85011bc6281c43d886104420bfa029c13300a6117c09b813d0a0206a209ec13300a6117c09b89cd09fa06a2029c13d028213f402987591e9a090c21588b6828327944de850104f610ac121413d826638d43da41379c6a074a099c12b0e9e04ac0f984fb03b504ae3d3810f023a04cc09b80af025504de0878119048504ce3d3810f09fa090a095c561066d04860ee8910823314044f24105916a20bc0db88d0814f34dc0534103898a1e340f0873e8203078415f841b08621912069c19901a503f62be85c281ef052c22140f589021e8a076c30d065503ae1c3842481cf12240ff835081cb08d411b860881ab132c12240d192422552067c81f014d02de2bf8f508167048401040ab842a34da053c97f12fa157c2bb86e10d6a02ac0538012815725fc4c7897b015620d44be40af83b20082055c6e11b7e078445440a78bae25ea02ac47b00aa108c25f409f83c6375204ec21f0dc1025e204833d003501ce08a842480df240450240618b3222240f188a080a3397c46d81dd1249013e2068ad0809b286c51288451471010e0b3848504421b3c2a486410cb606341a1403f8ace124420c845d0afa3d6c70282970dee0e14377819901be1a741f1826f0252115a01ec1b7175a15ec18788750dd100ce0f9849a803f11bc7b44013938a15fc4e38c3b1a9215844dc401191362384457840d05e100162008264800730a400f8c73002231c43ae803318de007c01e8bc5002631cc257819b000a2f74001839b170a01440394033803e00f45e2801318e6066c0088c7100060dcc0198c6d075e31d422286fb0ce61844028841e806700446388061003f004c0cd801118e200145ee803f18da010c019801f076e0e745c28c6f01ae01bc2e4836c803f00446388083007e31b400983e7033600cc63a801f170a00145ee842b095a013c34f804d08c9013e0088c71010600fc636801307ce066c019801f170a1a9424b804d87420edc637844518e900ce295851f006500fe01f804d0026066c0028bdd095a013c039c03700e634b475e404d800a2f740b781770f262f12009c01118e2004c1f283dd18de31cc026839518d9013663b801118e2004c1ee8c7307d231e40028bdd009a2e1401b80730b9618442e2862501560f6c00183cb07822f141678085182e06ac00780cb043a318c0768c6502de38e468d8c3c809b0044638801307ca31bc1ee804c80a305bc6e1404d874231ca00fc05b01ae33dc0284013803e00140ab83b9003e31d40028bdd18e612c4026801317090136639801118e20ecc3ae403d800a2f740bb804c803f0ebc1da8c6d012e00460088bc5185200145ee8177007a0132008c01f170a027c66f8011000a11d4242841c803f00f4639801f18da0044614800517ba1d7c2e285f708ea072460b4011985200f463980df18ee066c2578011037a05bc66f80b28023007c63680110c1e17243af8b85013a0e94637409d803e31b430785c90ebe2e143388c77015e1e82023c3df1cf611442fa86771b2d00f61da8010803f0ebc008c0cf0022007c1cd8c6c803f029c01e8bc5019e011c001809c8023) (q (ReplayFast.packedGroup 6 0x12ac03586870d121724308875f0ae62fa404b809b14be04ec53e409b833602fa04bc559163e1de45684089952e162422d84bb01122ca40008b190b0e04ec1728a7706ea00dc0b68af88113116c2ac8ec51db101d6000835300ea2c6454b8b2905ce0b345638355166501d62c4845b097612ac03586870d12172430880850ab2004c03a85730ebe2fa415f81010c8e27dc70683d2810b15642558013143a28b409d8a231436066c08a841e80d712ac1f0840680cf16246bb4061807a1cb40fe890319de071a02fc45f07b1015e02b805f144a0844565405f8426026a02bc00114562b3c1078ae4805300042c58587039600a2026c001012e2934524822f149501160d283eb01da07e2015ca31146628942d18a26803300645188045144900a612a81e88047015c2ac8770803300ec01c8ad4800f0f1c51840018002162c2a48301010a00640448029179e02ec01582e5003202240148085179e02ec6068015009d0006011804d05ca001c2c583670c560ff416a814d0cb20054011804d05ca00040274023800e01841044007809a019c2c4849900460e8c00081e90a42017c516800316422cac568820f000d017e02680670b121264011800103d20d840a1801503d2103404e8acb15a60b0c53f4023800207a42958521050e15142ac806b00be16a406d8105014a1e2c5658aaf004612c40684067809a16241dc83bb1aee00040f4806b0156013400081e90a4216241dc8d7707760e9c2a28361027e051403385a900920144082840d0bda2b0a055c559009e2c9c011874e80d70b94593810515a1019e02683610a9204fc1d983b907760514016810500ce012408588e8805b2a545618b4b15ea2cc45a08a750586037c13583df0059019e03582870ab2151c220810500ce02ac2ee40a58e9e148a030c295009b1624354804d04e60184236820c80c3156402682730a560a1c000852103d2018414f8d59019a03a405a810506d61034674803d016e01444c58d47062a209c0f080a4816b2abc5688a2515b6292457082d10596016c3ce8a7f15a617240cb8156809b1564094852b009a00f405a80010a42018414f8d59081a2b8416080e9155e289456d8a4907c6027401a8add096221ba05ac00103d1013600081290a560a1c0f48061053e356407487070dfe1484026830f016a04141b58ce9081902d6512805b155e2b2c56f8adb15c209b4093404d8ab20b040f485890a8a15242c582db19720b8c09d8191009a035c0b281050a96148c50a80b4825316242a285490ab209d400081e900c20b0416d8cb90d660b8c24c813b009a035c08280530c7104162ac84410efa07843a789e6813b07a4206804f144a2abc0a48143013903e62a4858b163a2ca433a807681db19dc09b40d795862bd45988add01ae09ac67f404f83d2013a052c8f503ba22aa03bc07706be0292030c6a905ce15640f48ad1081a0dac030803d0cde014418d8b1c81b707a45a58b2715ba2bd451c8b5101b60f8c1b08061041e014401c826d02aa0c8c59840b78172059204eca7f02fa2982046c6a10b0a1c0c0a3402f862a00ba031c03d13ae018c2c1803d010227fc4d98885036e0f5433186ab06b20c3c2d5848d006637ba031c08d013a018c0f08bcb0ba9018e031882f020a14ec152814f02f222b419a8898811b023404ec64319921ae41c38512811b023408a80f8811b1c2c15f81e11149018e04682ba807b05043708ced0d1e04c401e8063022a0a74121406381da04c404e857f00c604a204ec09d026100f609881410dc203b401e80b710c504c60a086e101da04c401e805306b500f60128e350102004c0bf8053007904c67aa887a81db03b404c412f8b721a82076c16902620d1c040812f0c8203b204ec09d028104be098830d0d36056c283834701023434097800117e104be283830d10a204ba0adc30d008504c671a80cf82821b8405c86970163154434c85b8815311b41de40819c6a02042b88099804a006a040c0990162273c04089e7083215c44ad82a302c6156c0548a050afe132c2a1864709d6033a054c57112b60a8c4f3840d01521b3c43e40818ae2279c4fb80811306033c206812591fa3752067c87d0a8a141c15c8bf0816302c406788c11196026407fc163098a005a067c1630a02040a058c163098a02642b88945002e253a04cc053006615fc22080b10a45019e22d828700d6051421f833f01560f3202fc3610ee9015638780a6804b0154012806705ba017c2cf807f83de008202fc05300ce3a54011875b05ba017c71a807f0e1e033a03fc0551d2a008c3ad85750dd21abc02f80670f2201fc24684b3080614b42dc84f91b9d019e0128055091a017c71a802103b2056c06080230eb61d3c06785750dd20d3c35785a509a501563d680231c6a019c0ac812500aa00840ec872d12b2211c0ba8f631281019e02f80ff0f5a008c2dc80670a8a156c0298099004207640c68dce81331214089406780be03fc3d680230b56169c18781870a2e1e04242830f0046017c21480990262043c09a89350ac60a8c2bb86e119da019c15e41878042061c0ec818d8e5a13f44ac41878b72161432b89fb065224d207fc7ad00461d6c43087ad00be008c07f4055890a015423c405f80be056a0c2c56b0f5d060e2b8803c8303058c0a086e11eaa27aa0a3cf2d1d760fbc18d82a30cd2) (ReplayFast.packedGroup 6 0xf1c51b40059abe01d2001c0030a12001451a80110a3e008c0038a368023002c24680010b16161c512825300a100162c585490016000c00282fb004e0044043800b082601f412d80f10752103c0d5801d0002162c2ac85870046095402b8035172201341478893111e226c2318b168023009c2c5800b0b0e000c0028509091a00040118253002201445674011801606ac2c5854905f600d40088028806b00dc01a803914922ebc530401184be00042c5858704a6007402b879b02b2002c246855900da1714688805100c20042014c01d00ae2bac5718261159600e4117828e804f162c2a48017003a002c001800505f606ac0ac80010052016c3cd83bd00ba01640138aec80b300742a285490422097c3b78059045a173431d829106a6004465c801a80bb000458a805d161d016e00581ab0006021c209840f082a36da014c037007600d45368baf14a1000e00581ab010e005c00e80010ab2161c29683ab082601f41428029007a17cc19c8735100e0b9c01d804f1616000c116876e805300042c3852d081e36dc005401d80b600747b780310052081a00ec01d00b6103c00583f30b12151c358401d80520004035805b0a8a162c2c3820b191e007401881cb01e23dbc1298a31146a1c0403ac3cb143101ae2ac805b081e00042a2858b0b0e00a4035803d0416323c0b1801d0396094c380804d11e2242c491892b0a960a8c1c3857f01a901ae014805b00cb103c00583f3002e123400085490b1636dc1c58293035e06ac1b48077165a2a2c55c8aa700ca0b3c5988a6b029203e2032c55908920f64052835f0a0239742ee402980b6103c209800b000215142c5858700ca09e401482530dda01d406281b10b5201aa03ac1711b6d01ae02d840f00160fcc2c48547040a00c47b786b080cb147c02dc01700161234000858b0ab2161c2968d830a1236041ba827904a600740188051144a2b6c5678ad718aa2b34568805b07be0b441658a7f15a6068442785c907121fb2028c559081a00f40284017873e005a028c88100a101160008045161e1dbc576404580ca1dbc013caf1078e2bca00bc00107320e8c2c3852d0ab2204404883f7039a015c00b87850881005e59d8b4b078e2d1a005c00b076a002c2078017000215142ac808500ea16ac03580a501120eac22081050126009c5878b0d16222c6c1c384450b2e2702013c05b01b208440138aef15da2bac1308044804f000413c8029004e2b54569804515ad024e0008b1915be084457c82790051022628f800a80d7002c28f8b4f010a2d041f58075166206940008b1704c2005c06c805b00162d440af808909ca00ec57a815504f200a40354075810a002c205840f082601d400b805b0002024c28f8097169e2c5c5a08b5107de0364131809b152a11440d180ed1b2d026e2c48547059a069c23c40978ab202941a28105070e14040098dd5012e11842ee833d08120b9a04bc55903023a9c4df4093801601d400b8089081e00042ac83ab08820414587821115aa080c576408987562cea042c39f001501d60058b29156e103c1da8b27095a0e7c2ac8013164e2ca45908445014a0f6428080ea802f002c51d8017143a01d451c844707b2156420780a5144612b400989df023e0cfa03aca3b002e28740d1800b073a0ea45198a3108a20fac6cb8673196633943fb8a1a802f28b451d800b0b1215640a1813b1472288c25e8a1b095a0f640098445085628cc1ca8a308017005c0058075010a2a4c54b8a95075e2a3c3af85cf0cbe187453e408580ea02141d78143163e2ca45928ab704361d7a042c00100ea1e6c0058b4b164e2d3c1f0813b1d8a29d42038d6517d101d600b800b143a046c51c406580022c5402ec3c71625005e00580010b0e14b4284808503b2360c00b805d13ce16242a389ef08aa032202ec1230a1200042a285490ab200f402e89bb13d20d6c366886b061e0b8c134801a80bb156402e855d0cba024c4de405d8a02156401e86d71381005e00085870a5a02140e6881103d208b46c1800b0a12156402e8b4d14762c645a18af90422019403a84e30112005c46040758ab200f42b085750dc21ad444088c30bae236a02ec05d034611440008b3f162228cc577807507c2097c1088132810b002c00085870a5a14242c58559010a025c02b82790122094c04d840d007a014466084511622084c519409b95be114456b40978002161c29685090ab2022404b80ff1181025e00085870a5a14240448559007a1d9c2ba86e70d82025c45e88c3098a330422884e6812f00042ac803d0ece161c29685090f3202262ac88d9117600f446d835b10da20b40fa88ce810b002c2ac8085118e232c45b803d0ece024a042c00100ba002c2c3852d0b16015c13c809104a601ac1d780c7144a2b6c56f8acf159a2b5c56a879b03460f8442786710f4101ae0008526801700042c3852d0b12156422d84bb00d61104082808515a22b7c56780570346111c1ba8279059602440138adb07c203840058ad6810b116c03585590b1212ec0008441014a161c29681cd10220ef4356838303020f64496407580020212035c00100ea01ac042c79b01c228aa03ac58908b612ec00085870a5a2a4c5a6807514e60f642228b3f07fe0e4c42281cd15b501d609d8b2480d7162422d84bb00ea28ec03586890c22021203ac0750112))) (q (q (ReplayFast.packedGroup 6 0xa940008a09101e0c241b182e501ee256c083810f05760aac31e4029803a13e400889ab00320c2447e401d93ce27dc0068983002226ac01a887d003a0b7406189ce803b279c00089f7001a260c1528a090afa23f40f2803f139e120c210846b08750036000800c802300a4000c0351c6a00044d5801113061604016830f062200742b8895a805b000443e89f71356008e1928854803b21f400e8e3513ee00444c18581000226ac2d58325091a008c4144011800226ac71a89f7003a21f4502846b0afe123c24180051c16248c0878010803b007401a887c803b0c944e78115000226ac71a89f700e624fc78983cf1b4e279a008c03704761822000c01111fa00744c18219000200b443e400180220002016c2a51246236420288e50c8618c438d401d8022248c1a9859502f600c44ad8163181e21f40508e93012a236420281e903ed004614c8c0f0182256c4c18011140a279c0b184cb0906273c0408185003a18f4433401d8312085c1528581003a105c35b86550d0a0bb2006c03510fa0cbc504857d0076273c08a802d005226ac00688fc807711ac01489ab141215f4705810f140a0c947aa86db0e061b0c181857d19a60a840378162805300a4504832f05d20d4c01a887d101227dc247803b063e0c744f383250922159c2be86a1053633741c285850cc6116c05283e30c8e0d74705811101c2043c0568161106100ee01a8353091e27dc1ac8661192e1c72014c353141200d44c180fb13ce00a44fb848f054d00a62b3803510fa01043848cd9091a00ec3468159005100ee01a887d00821c242cd82a50afa105c2108543139e1f042768a04805300a409a827f139d00e671a8307008602e201ac7d1004e00d405c8982804f05bc013403784723c4c30286071992199c15f80e506b9003601b887d141215f419285850c8e0034196895b09d6120c4e740378a0e002e242800a806b23f42028dd4806328244d580019c6a281405c898300021634018830b1246047446c818b02b2045a018c0b90432260c1858a051246029404081f111b210140f48117189201a4627402d8db21a4418b402b9cba260a014c1150269009e15c80178a0e005a011c45b0256260c4208e5c800300043db401d8002075a00cc0010e41005e0008bf08027000403840118002044a007c001134d0036000834c8017000441140078a06023a002c0010441000e01e801b0ae200840008483044207ba000c003000a00042c3864c800b000c002813f0296051400583b9074e0ecc4108007001e2a545a58b3b169e03cc0234007800a000c0a58145027e002c1d388210772162425e80070ed2214c4ef400b800600142c3858b001607a402581ed028a000408c813f01c6303408685450a920944171800c8017000c1dd8003074e002c009801107b1004e003800b031e043c00280030002162c2c38add07720e9c1d98b4b16822cec206825904a6038c09f827d15862a540cb80f3008e2d3c128871f0059004608780050006162409f804909321df2005c0050016003e001814b0021002e002800307720514033810514c1001e37680070016043c0068005000601e409f84010a8a152412882e3021a0a0406581ab0be20082006c00300f2001409f814b0002162c0a8879f0165002e0058005001e29d4003848d0ab200f428480030b1222041dc84c3047d002e1dd8002800f001400180070016052c0064011828a29d2005c0050006052c00b810f02de001c2ac803d0a12000400c800b00222c5c5618b4f169603840cd83e11d8a004c0de860b070e1fbc4fc815d0d9900661dc8002802f000c1dc80050006052c002800f000e156401e85090002002c0068011162e2b0c5a78b4b01c20f847628013022a1c8c43b80d30d9900462ac842b0ed2004a006c00f0ab200f453a833f014a0aa411f400b8ab2002c3b48013001a017c536400f828a000a006c3b30005002e00183b31675001e00280030b12052c25e4005800a000c1d98b1f07762c9c1d38b2107722c940008b0b0b12162c2ac8587156e003425880130856039c09c8a890882093c22482891339001628f80668007151400280070006147c2d440038a92000c2c5800705fa0014207800b003a00042a28db7035e0da4171807700ca28ba003c00b000a103c376841307e6000c00085890a8a162c2ac85870a8e06c414986dd037e0fd401e847d1ede00c41738255009d001600185890a8e11f400080050b0e14b400585a50116100425285190196007400b85450a92162c0778369025a0ef465c880705ce2c7c5858b1d04ae2adc01d835502d9001604580010b0e14b4005800502421c1c1284005800a002c0008587003a12342a285490b161e3c1b481af05c60b9c07c4005802e000c2a380f50151000e0058475001606ac00085870006008c296800f01de00140118003000e0074008801900020114116800b0356161c296800f04fa1c1c112807b0145008e001800b0356151401140118006002c0d585450022008e1f98413081e147c25a85a91b6d00466af800b0002161c29680ef001d001e2ac8779003a015c1c18003042e002c00085590b0e0eac29685090802001c01e8d7a800b000c00e8217001600042ac8587000a0e0c1d5852d0a1210046bd803d000e1de402b400791c21c6446c4005802e007451a8a31000a015c0158a3d0a3e) (ReplayFast.packedGroup 5 0x201ac00302c500c600181fa805f000c164402d8006359a015c003110900a600189b2804f000c4eb402580062582011c00313fd0086001881a803f000c4f7401d800624aa00dc003131100660018a0e802f000c46040158006275c44280071ace0bd2009c481000900360018013001a22144eb80071ace00041928f7e801b000c013800c80270b74006c003125600040f1800d024a2622006c00302d60044000800d13fe119c00189d70592047a008c00311c10036001892b095202e4442800d174e085c4708003000e359c0ee8326801b000c4b088e10006001c4958d6711fa0baa003c00311c2020c000800b000e262469b86430d720d940b140078006001c4d9833302c60d3c081801312c1002e0018324800f000c00588851c6a27fc0db800d000e058c008892b0002077c4704011860a007c002400780060044001800b000e0d4c25480630001001e0018961001a38d44ff888d0006002c442892b0906000c151800111fa001c0f18e670a6e190c32284210d72181c35784dd07061a2c37a810f05c10036001800d002338d44ff400d801a000c0058885036e26244b08325106d0036001800b110a00041a984a900c606dc1fd800d061e008a006c00307f6002c7b2848d0662000c19287628017000c013800311fa24ac01c8989013e0002001c0110006005c005800d132a21ec6a186e90d5e00644fa801b139a00744c0801500a627942488def065a26a200ec00d13ea21ec6a186eb0cd220ac16e89a880372654006801900161dea00cc50700360c1400c401b801a265423389cd001621ec6a186e119da383c4c0401580361c4c00a85090cca102c2098409069d0056005802103b200346a186e119da21b470a8948801700442838015003a002c00d401d800600540a086df192e005c398848502ce0c3c70080bc802f00340a086e10bb23d4c5034015802e0044001800d002a0504370801d004a260200ec1410dc2003400e89a9004b13f4097401d82821b8400685d90d4212740a086e10ca633b41868485005d005e0a086e103b233b4006812f001a34dc27e8980802305043708003001a176434b4003807a05043708ced0022000c30d80170172015200bc03d1bc6000e04c803d027a0094001801102821b8467680af014d004601e801100a60504370861b1eaa0034012809910f6060c4d44011802212a40674011813215c403f803c801b05043708011001a0084186801680230764238821e801b05dc00680b1043d00360b58164800300d443e8001139e0454014800d0055000643e801112460074177840308d20004504857d0c25004600e801113560bbc243800d1306)) (q (ReplayFast.packedGroup 3 0x6dc42a80fd096e0d7418f85d502a5002e005802b003a00340148007005a0004190863502120042005c861003a003c0b5801a8007002c00a801d000e00b400680030b0a00a401580190082006c0098027000e00b4001802f006605ca00ac003002a07740084003801a00a400380190072009418d8003003a00b401b403980060074003800d005200b4007801b0e620c3c01bc6bb0021003e003800d005a00a435086630032221c0084003845a001c0068029003200b40108003004a0c6c2b4800f00461bc4653837b0dde189c046864901ba06d424a850f19a204ca001c00f0582009c0038019004600fc00f40018006) (ReplayFast.packedGroup 2 0x1857f006a000427d80050e9a1d841c38843002d00161c18760800700040058007001a00a400c8501001e00ac001801b062a0022001c003001e00ac24580050015003e00680290016000c0038019005a0c84020801b056e001c006802d0a0200a435086ab064219a400f800b045a006401080230062))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24914 : (runProg 6 (evenMask 217) (s24914,get4 s24914 0) p24914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6439 := (m.poolC false [18, 46] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h46 h64 h76 h80 h84 h90 h100 h102 h107 h109 h116 h117 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u100 Z2698 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2704 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2709 100) 116) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s24914 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4676 u114 114) u115 115),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z943,(R Z5849 u117 117),Z943,Z943⟩,⟨(R u71 Z2023 71),(R Z7254 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3451⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5047 u115 115) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1174 71),Z6182,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7627,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3679⟩,⟨⟨(R u65 Z421 65),(R Z5245 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1498 u125 125),(R Z6454 u28 28),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u62 (R u38 Z2789 38) 62),Z3881⟩,⟨⟨Z683,(R (R Z5573 u114 114) u117 117),Z683,Z683⟩,⟨(R u65 Z1704 65),Z6801,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u62 (R u57 Z3131 57) 62),Z4332⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4730 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1054,Z5966,Z1054,Z1054⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z7399 u80 80),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z3509⟩,⟨⟨(R Z297 u102 102),(R (R Z5096 u84 84) u114 114),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1235,Z6242,Z1235,Z1235⟩,Z2437,Z3727⟩,⟨⟨(R Z491 u90 90),(R (R Z5299 u114 114) u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1566,(R Z6542 u28 28),Z1566,Z1566⟩,(R u120 (R u116 Z2911 116) 120),(R Z4086 u107 107)⟩,⟨⟨(R u7 Z722 7),(R (R Z5621 u107 107) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1851 100),Z6887,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z3255,Z4396⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4936,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1101 u30 30),Z6031,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2187,Z7494,Z2187,Z2187⟩,Z3566⟩,⟨⟨(R u71 Z328 71),(R (R Z5155 u84 84) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1341,(R Z6330 u80 80),Z1341,Z1341⟩,(R (R Z2505 u80 80) u128 128),Z3789⟩,⟨⟨(R u76 Z581 76),(R Z5467 u114 114),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1592,Z6638,Z1592,Z1592⟩,(R u57 Z2947 57),(R Z4134 u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z5760 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u38 Z1874 38),Z6950,(R u38 Z1874 38),(R u38 Z1874 38)⟩,Z3339,(R Z4462 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5016 u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1137 7),Z6114,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2248,Z7561,Z2248,Z2248⟩,Z3614⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5188 u84 84) u117 117) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1392,Z6398,Z1392,Z1392⟩,Z2625,Z3859⟩,⟨⟨(R Z625 u45 45),(R (R Z5504 u117 117) u124 124),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1637,Z6735,Z1637,Z1637⟩,(R u57 Z3021 57),Z4194⟩,⟨⟨(R u26 Z879 26),(R Z5801 u107 107),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u7 Z1986 7),Z7104,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3386,(R Z4596 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4685 u114 114) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z968 u84 84) u115 115),(R (R Z5862 u114 114) u124 124),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨(R u100 Z2061 100),Z7291,(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3458⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5058 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1187,(R Z6194 u28 28),Z1187,Z1187⟩,⟨(R u126 Z2390 126),(R Z7751 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3692⟩,⟨⟨(R u65 Z430 65),(R Z5273 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1541 126),Z6490,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2825,Z3886⟩,⟨⟨(R Z700 u80 80),(R (R Z5582 u117 117) u124 124),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R (R Z1763 u102 102) u114 114),Z6813,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,(R u126 Z3205 126),(R Z4348 u114 114)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4911 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1074 u117 117),Z5982,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2140,(R (R Z7413 u28 28) u80 80),Z2140,Z2140⟩,Z3524⟩,⟨⟨(R u7 Z314 7),(R Z5108 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z6270,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,Z2454,Z3758⟩,⟨⟨(R Z514 u12 12),(R Z5306 u115 115),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1577,(R Z6558 u28 28),Z1577,Z1577⟩,(R u120 Z2920 120),(R Z4102 u115 115)⟩,⟨⟨(R u71 Z745 71),(R (R Z5639 u114 114) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1855 100),Z6892,(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R (R Z3259 u125 125) u128 128),(R Z4404 u115 115)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4962 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1108,Z6046,Z1108,Z1108⟩,⟨Z2198,(R Z7502 u28 28),Z2198,Z2198⟩,Z3572⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1365 u28 28),(R Z6346 u80 80),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u57 Z2515 57),Z3806⟩,⟨⟨(R u76 Z588 76),(R (R Z5475 u107 107) u114 114),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1598,Z6670,Z1598,Z1598⟩,(R u121 Z2953 121),(R Z4151 u84 84)⟩,⟨⟨(R u1 Z827 1),Z5773,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u38 Z1928 38),Z7056,(R u38 Z1928 38),(R u38 Z1928 38)⟩,Z3353,Z4562⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5022 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1145 7),(R Z6130 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u76 Z2281 76),Z7584,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3619⟩,⟨⟨(R u71 Z366 71),Z5215,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1447,(R Z6411 u28 28),Z1447,Z1447⟩,(R Z2635 u52 52),Z3863⟩,⟨⟨(R u109 Z641 109),(R Z5519 u124 124),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6753,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R u57 Z3031 57),Z4216⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5806 u107 107) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u7 Z1993 7),Z7174,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3415,(R (R Z4614 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4690 u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z976,Z5883,Z976,Z976⟩,⟨(R u100 Z2074 100),Z7308,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3472⟩,⟨⟨(R u38 Z265 38),(R (R Z5064 u84 84) u107 107),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R Z1207 u56 56),Z6206,(R Z1207 u56 56),(R Z1207 u56 56)⟩,Z2407,Z3710⟩,⟨⟨(R u26 Z446 26),(R (R Z5279 u107 107) u114 114),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1554,Z6506,Z1554,Z1554⟩,(R Z2848 u56 56),(R Z4050 u84 84)⟩,⟨⟨(R Z704 u80 80),Z5610,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1788 u36 36),(R Z6829 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u126 Z3209 126),(R Z4364 u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4919 u84 84) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1079,Z5998,Z1079,Z1079⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7420 u80 80),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3531⟩,⟨⟨(R u71 Z319 71),(R Z5117 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),(R Z6298 u80 80),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2472,Z3763⟩,⟨⟨(R u76 Z520 76),Z5421,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1582,Z6586,Z1582,Z1582⟩,(R u57 Z2939 57),(R Z4108 u117 117)⟩,⟨⟨(R u71 Z751 71),(R (R Z5645 u115 115) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1859 100),Z6921,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z3318,(R Z4416 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4982 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1118,Z6070,Z1118,Z1118⟩,⟨Z2207,(R Z7512 u28 28),Z2207,Z2207⟩,Z3589⟩,⟨⟨(R u7 Z336 7),(R (R Z5174 u84 84) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1375,(R Z6362 u28 28),Z1375,Z1375⟩,Z2567,Z3830⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5488 u114 114),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1605,Z6698,Z1605,Z1605⟩,(R u121 Z2961 121),(R (R Z4167 u84 84) u114 114)⟩,⟨⟨(R u65 Z847 65),(R Z5778 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u38 Z1940 38),(R (R Z7072 u28 28) u80 80),(R u38 Z1940 38),(R u38 Z1940 38)⟩,Z3372,(R Z4570 u115 115)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5036 u114 114),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u71 Z1158 71),Z6146,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u109 Z2330 109),(R Z7591 u28 28),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3645⟩,⟨⟨Z387,(R Z5220 u124 124),Z387,Z387⟩,⟨(R Z1472 u30 30),Z6426,(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2740,Z3873⟩,⟨⟨Z653,(R Z5547 u117 117),Z653,Z653⟩,⟨(R u1 Z1663 1),(R Z6779 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z3057 121),(R Z4234 u115 115)⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5813 u107 107) u117 117),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u71 Z2007 71),Z7203,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3427,(R Z4650 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4706 u115 115),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1032,Z5954,Z1032,Z1032⟩,⟨(R u57 Z2086 57),Z7332,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3501⟩,⟨⟨Z287,(R (R Z5069 u84 84) u117 117),Z287,Z287⟩,⟨(R u120 Z1223 120),Z6230,(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u109 Z2429 109),Z3718⟩,⟨⟨(R Z462 u12 12),(R Z5294 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1559,Z6522,Z1559,Z1559⟩,(R u120 Z2860 120),Z4062⟩,⟨⟨(R u7 Z713 7),(R Z5615 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6853,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R Z3232 u64 64),Z4384⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4931 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1092,Z6014,Z1092,Z1092⟩,⟨Z2177,(R Z7483 u80 80),Z2177,Z2177⟩,Z3547⟩,⟨⟨(R u71 Z324 71),(R Z5150 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z6314 u80 80),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R (R Z2480 u46 46) u64 64),Z3780⟩,⟨⟨(R u76 Z574 76),(R Z5437 u114 114),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1588,Z6610,Z1588,Z1588⟩,(R u57 Z2943 57),Z4120⟩,⟨⟨Z778,(R Z5754 u107 107),Z778,Z778⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z6937 u80 80),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,Z3324,(R Z4447 u114 114)⟩⟩,⟨⟨⟨Z88,(R Z4989 u124 124),Z88,Z88⟩,⟨Z1128,Z6086,Z1128,Z1128⟩,⟨Z2213,(R Z7523 u28 28),Z2213,Z2213⟩,Z3609⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5181 u84 84) u114 114) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1388,Z6378,Z1388,Z1388⟩,(R (R Z2582 u52 52) u58 58),Z3840⟩,⟨⟨Z599,(R (R Z5495 u114 114) u117 117),Z599,Z599⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6717,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4176 u84 84) u117 117)⟩,⟨⟨Z864,(R Z5785 u117 117),Z864,Z864⟩,⟨(R (R u38 Z1950 38) u46 46),Z7084,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,Z3378,(R Z4582 u124 124)⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R (R Z5042 u114 114) u115 115),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u71 Z1167 71),Z6166,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z7596 u28 28),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3672⟩,⟨⟨(R u1 Z402 1),(R Z5238 u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1490,Z6438,Z1490,Z1490⟩,Z2772,Z3877⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5557 u107 107) u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),Z6794,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4314⟩,⟨⟨Z932,(R Z5842 u114 114),Z932,Z932⟩,⟨(R u71 Z2018 71),Z7245,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3443,(R Z4666 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4678 u114 114) u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z964 u84 84),(R (R (R Z5855 u114 114) u115 115) u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2030,Z7262,Z2030,Z2030⟩,Z3452⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5049 u115 115) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1175 71),Z6183,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7629,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3689⟩,⟨⟨(R u65 Z424 65),(R Z5268 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1530 126),Z6462,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u62 Z2790 62),Z3882⟩,⟨⟨Z695,(R (R Z5575 u114 114) u124 124),Z695,Z695⟩,⟨Z1712,Z6802,Z1712,Z1712⟩,(R u62 Z3181 62),(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4732 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1070,(R Z5970 u80 80),Z1070,Z1070⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z7400 u80 80),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3512⟩,⟨⟨(R Z298 u102 102),(R (R Z5097 u84 84) u115 115),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z6246,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,(R u109 Z2441 109),Z3729⟩,⟨⟨Z493,(R (R Z5301 u114 114) u124 124),Z493,Z493⟩,⟨Z1572,(R Z6546 u28 28),Z1572,Z1572⟩,(R u120 Z2914 120),Z4093⟩,⟨⟨(R u7 Z723 7),(R Z5632 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6888,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,Z3256,(R Z4398 u114 114)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4953,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1102 u30 30),Z6034,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2188,Z7496,Z2188,Z2188⟩,Z3568⟩,⟨⟨(R u71 Z329 71),(R Z5156 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1358,(R Z6334 u80 80),Z1358,Z1358⟩,(R (R Z2506 u80 80) u128 128),Z3801⟩,⟨⟨(R u76 Z582 76),(R Z5469 u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1594,Z6642,Z1594,Z1594⟩,(R (R u57 Z2948 57) u58 58),(R Z4136 u84 84)⟩,⟨⟨(R u1 Z817 1),(R Z5768 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u38 Z1877 38),Z6956,(R u38 Z1877 38),(R u38 Z1877 38)⟩,Z3341,Z4466⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5017 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1139 7),Z6118,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2254,(R Z7568 u28 28),Z2254,Z2254⟩,Z3615⟩,⟨⟨(R u71 Z361 71),(R (R Z5189 u84 84) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1393,Z6402,Z1393,Z1393⟩,Z2629,Z3860⟩,⟨⟨Z628,(R Z5505 u117 117),Z628,Z628⟩,⟨Z1643,Z6737,Z1643,Z1643⟩,(R u57 Z3022 57),Z4196⟩,⟨⟨(R u26 Z882 26),(R (R (R Z5802 u107 107) u114 114) u115 115),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u7 Z1987 7),Z7106,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3388,(R (R Z4598 u107 107) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4686 u114 114) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z969 u115 115),(R (R (R Z5864 u115 115) u117 117) u124 124),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u120 (R u100 Z2062 100) 120),(R Z7295 u80 80),(R u120 (R u100 Z2062 100) 120),(R u120 (R u100 Z2062 100) 120)⟩,Z3469⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5059 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1193,Z6198,Z1193,Z1193⟩,⟨(R u126 Z2393 126),Z7779,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3696⟩,⟨⟨(R u65 Z431 65),(R Z5275 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1542 126),(R Z6494 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2836,Z3898⟩,⟨⟨(R Z701 u80 80),(R Z5583 u117 117),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1779,Z6814,Z1779,Z1779⟩,(R u126 Z3206 126),(R Z4350 u115 115)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4912 u84 84) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1075 u117 117),Z5986,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2151,(R Z7416 u80 80),Z2151,Z2151⟩,Z3525⟩,⟨⟨(R u7 Z315 7),(R (R Z5109 u84 84) u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1248 57),Z6274,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2459,Z3759⟩,⟨⟨(R Z515 u12 12),(R (R Z5308 u117 117) u124 124),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1578,(R Z6566 u28 28),Z1578,Z1578⟩,(R u120 (R u116 Z2923 116) 120),(R Z4104 u115 115)⟩,⟨⟨(R u71 Z746 71),(R (R Z5641 u114 114) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6898,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,(R (R Z3260 u125 125) u128 128),(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4964 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1109,Z6054,Z1109,Z1109⟩,⟨Z2200,Z7503,Z2200,Z2200⟩,Z3574⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5163 u84 84) u107 107) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1372,Z6350,Z1372,Z1372⟩,(R u57 Z2518 57),Z3821⟩,⟨⟨(R u76 Z592 76),(R (R Z5476 u107 107) u115 115),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1600,Z6674,Z1600,Z1600⟩,(R u121 Z2955 121),(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u65 Z840 65),(R (R Z5774 u114 114) u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u38 Z1931 38),(R Z7058 u28 28),(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z3355,Z4564⟩⟩,⟨⟨⟨Z141,(R (R Z5023 u107 107) u114 114),Z141,Z141⟩,⟨(R u7 Z1146 7),Z6134,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 (R u76 Z2283 76) 100),(R Z7588 u28 28),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3620⟩,⟨⟨(R u71 Z367 71),(R Z5216 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1461,Z6414,Z1461,Z1461⟩,(R Z2638 u52 52),Z3864⟩,⟨⟨(R u109 Z644 109),(R Z5542 u107 107),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6759,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R u57 Z3032 57),(R Z4230 u114 114)⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R (R Z5807 u107 107) u115 115) u117 117),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u7 Z1995 7),(R Z7198 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3422,(R (R Z4616 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4695 u115 115) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z982,(R Z5895 u80 80),Z982,Z982⟩,⟨(R u120 (R u100 Z2075 100) 120),Z7309,(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,Z3475⟩,⟨⟨(R u38 Z266 38),(R Z5066 u84 84),(R u38 Z266 38),(R u38 Z266 38)⟩,⟨(R u120 Z1212 120),Z6214,(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2408,Z3713⟩,⟨⟨(R u26 Z450 26),(R (R Z5281 u107 107) u117 117),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1555,Z6510,Z1555,Z1555⟩,(R Z2849 u56 56),(R Z4052 u84 84)⟩,⟨⟨Z705,(R Z5611 u114 114),Z705,Z705⟩,⟨(R (R Z1817 u107 107) u115 115),Z6834,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128),Z4366⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4920 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1082,Z6002,Z1082,Z1082⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z7446 u28 28) u80 80),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3533⟩,⟨⟨(R u71 Z320 71),(R (R Z5121 u84 84) u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1279 121),(R Z6299 u80 80),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2475 u46 46) u64 64),Z3764⟩,⟨⟨(R u76 Z522 76),Z5424,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1583,Z6590,Z1583,Z1583⟩,(R u57 Z2940 57),(R Z4114 u124 124)⟩,⟨⟨Z761,(R (R Z5648 u117 117) u124 124),Z761,Z761⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6923,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,Z3319,Z4418⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4984,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1124,Z6074,Z1124,Z1124⟩,⟨Z2209,Z7513,Z2209,Z2209⟩,Z3591⟩,⟨⟨(R u7 Z337 7),(R (R Z5176 u84 84) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1379,Z6366,Z1379,Z1379⟩,Z2570,Z3833⟩,⟨⟨(R u76 Z596 76),(R Z5490 u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1606,Z6706,Z1606,Z1606⟩,(R u121 Z2962 121),(R (R Z4168 u84 84) u114 114)⟩,⟨⟨(R u65 Z849 65),(R (R Z5779 u115 115) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u38 Z1945 38) u46 46),(R Z7073 u80 80),(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,Z3373,(R Z4574 u117 117)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z5038 u117 117),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u71 Z1161 71),Z6150,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u109 Z2334 109),(R Z7592 u28 28),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3647⟩,⟨⟨(R u1 Z389 1),Z5221,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1484,Z6430,Z1484,Z1484⟩,Z2741,Z3874⟩,⟨⟨Z654,(R Z5549 u124 124),Z654,Z654⟩,⟨(R u1 Z1672 1),(R Z6780 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z3069 u107 107) u115 115) u124 124),(R Z4239 u117 117)⟩,⟨⟨Z919,(R (R Z5838 u114 114) u115 115),Z919,Z919⟩,⟨(R u71 Z2012 71),(R Z7217 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3428,(R Z4654 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4713 u117 117) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1044,Z5958,Z1044,Z1044⟩,⟨(R u57 Z2091 57),Z7337,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3503⟩,⟨⟨Z294,(R (R Z5071 u84 84) u124 124),Z294,Z294⟩,⟨(R u120 Z1224 120),Z6231,(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R u109 Z2430 109),Z3719⟩,⟨⟨(R u76 Z467 76),(R Z5296 u124 124),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1560,Z6530,Z1560,Z1560⟩,(R (R Z2877 u115 115) u117 117),Z4064⟩,⟨⟨(R u7 Z714 7),Z5616,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1848 100),Z6866,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R Z3233 u64 64),(R Z4386 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4932 u115 115),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1095,Z6018,Z1095,Z1095⟩,⟨Z2183,Z7489,Z2183,Z2183⟩,Z3550⟩,⟨⟨(R u71 Z325 71),(R (R Z5151 u84 84) u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z6318 u80 80),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,(R Z2501 u128 128),Z3782⟩,⟨⟨(R u76 Z575 76),(R Z5441 u124 124),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1589,Z6614,Z1589,Z1589⟩,(R u57 Z2944 57),(R Z4122 u84 84)⟩,⟨⟨(R Z779 u12 12),(R (R Z5755 u107 107) u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6946,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,Z3325,(R Z4450 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5012 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1129,Z6090,Z1129,Z1129⟩,⟨Z2242,(R Z7526 u28 28),Z2242,Z2242⟩,Z3610⟩,⟨⟨(R u7 Z341 7),(R (R Z5182 u84 84) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1389,Z6382,Z1389,Z1389⟩,(R (R Z2584 u52 52) u58 58),Z3841⟩,⟨⟨Z620,(R (R Z5497 u114 114) u124 124),Z620,Z620⟩,⟨(R (R Z1630 u30 30) u64 64),Z6719,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z3018,(R (R Z4182 u84 84) u124 124)⟩,⟨⟨(R u26 Z873 26),(R (R Z5796 u107 107) u114 114),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1977,Z7096,Z1977,Z1977⟩,Z3382,(R Z4584 u124 124)⟩⟩,⟨⟨⟨Z194,(R (R Z5043 u114 114) u117 117),Z194,Z194⟩,⟨(R u71 Z1169 71),Z6170,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R u109 Z2345 109) u125 125),Z7602,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3674⟩,⟨⟨(R u1 Z404 1),(R Z5241 u114 114),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1495 u125 125),Z6439,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u62 Z2777 62),Z3878⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5566 u114 114),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1695 65),Z6795,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z4316⟩,⟨⟨Z935,(R (R Z5843 u115 115) u117 117),Z935,Z935⟩,⟨(R u71 Z2019 71),(R Z7248 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3445,(R Z4668 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4679 u114 114) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z966 u84 84) u115 115),(R (R (R Z5858 u114 114) u117 117) u124 124),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R u38 Z2045 38),Z7275,(R u38 Z2045 38),(R u38 Z2045 38)⟩,Z3454⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5052 u117 117) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1177,Z6186,Z1177,Z1177⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7727,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3690⟩,⟨⟨(R u65 Z427 65),Z5270,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1535 126),Z6474,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u62 (R u38 Z2792 38) 62),Z3883⟩,⟨⟨Z696,(R Z5576 u114 114),Z696,Z696⟩,⟨(R u38 Z1718 38),(R Z6808 u28 28),(R u38 Z1718 38),(R u38 Z1718 38)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R Z4336 u107 107)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4904 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1072 u117 117),Z5974,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z7401 u28 28) u80 80),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3517⟩,⟨⟨(R u7 Z304 7),(R (R Z5098 u84 84) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z6254 u28 28),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,(R u109 Z2443 109),Z3750⟩,⟨⟨Z509,(R Z5302 u114 114),Z509,Z509⟩,⟨Z1574,(R Z6550 u28 28),Z1574,Z1574⟩,(R u120 (R u116 Z2916 116) 120),(R Z4098 u114 114)⟩,⟨⟨(R u7 Z725 7),(R Z5634 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1853 100),Z6889,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z3257,(R Z4399 u114 114)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4959,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1103,Z6038,Z1103,Z1103⟩,⟨Z2194,Z7497,Z2194,Z2194⟩,Z3569⟩,⟨⟨(R u71 Z330 71),(R (R Z5158 u84 84) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1363 u28 28),(R Z6335 u80 80),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u57 Z2509 57),Z3803⟩,⟨⟨(R u76 Z586 76),(R Z5471 u124 124),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1595,Z6654,Z1595,Z1595⟩,(R u121 Z2949 121),(R Z4139 u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z5770 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z6961 u28 28),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,Z3351,(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5019 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1141 7),Z6119,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z7578 u28 28),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,Z3616⟩,⟨⟨(R u71 Z363 71),Z5209,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u76 Z1426 76),Z6406,(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2632,Z3861⟩,⟨⟨(R u109 Z629 109),(R Z5508 u124 124),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R Z1654 u128 128),Z6743,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u57 Z3029 57),Z4200⟩,⟨⟨Z887,(R (R (R Z5803 u107 107) u114 114) u117 117),Z887,Z887⟩,⟨(R u7 Z1990 7),Z7149,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3390,(R (R Z4602 u107 107) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4687 u114 114) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z971,(R (R Z5868 u115 115) u124 124),Z971,Z971⟩,⟨(R u120 Z2064 120),(R Z7298 u80 80),(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3470⟩,⟨⟨Z247,(R Z5060 u84 84),Z247,Z247⟩,⟨Z1203,Z6199,Z1203,Z1203⟩,⟨Z2401,Z7827,Z2401,Z2401⟩,Z3707⟩,⟨⟨Z436,Z5276,Z436,Z436⟩,⟨(R u126 Z1546 126),Z6498,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2840,Z3915⟩,⟨⟨(R Z702 u80 80),(R Z5586 u124 124),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1782,Z6815,Z1782,Z1782⟩,(R u126 Z3207 126),(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4915 u84 84) u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,(R Z5990 u28 28),Z1076,Z1076⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7418 u80 80),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3528⟩,⟨⟨(R u7 Z317 7),(R (R Z5111 u84 84) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1250 57),Z6278,(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2461,Z3760⟩,⟨⟨(R Z517 u12 12),(R Z5309 u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1580,Z6574,Z1580,Z1580⟩,(R (R u120 Z2928 120) u128 128),(R Z4106 u117 117)⟩,⟨⟨(R u71 Z748 71),(R Z5642 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1857 100),Z6918,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R (R Z3261 u125 125) u128 128),(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4973 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1110,Z6058,Z1110,Z1110⟩,⟨Z2202,Z7506,Z2202,Z2202⟩,Z3575⟩,⟨⟨Z334,(R (R Z5164 u84 84) u107 107),Z334,Z334⟩,⟨Z1373,Z6354,Z1373,Z1373⟩,(R u57 Z2522 57),Z3823⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z5477 u107 107) u117 117),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1603,Z6678,Z1603,Z1603⟩,(R u121 Z2956 121),(R Z4162 u84 84)⟩,⟨⟨(R u65 Z843 65),(R (R Z5775 u114 114) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u38 Z1936 38),Z7059,(R u38 Z1936 38),(R u38 Z1936 38)⟩,Z3357,(R Z4566 u114 114)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5025 u107 107) u117 117),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1148 7),Z6138,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z7589 u28 28),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3642⟩,⟨⟨(R u71 Z370 71),(R Z5217 u115 115),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1469 u30 30),Z6418,(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2720,Z3866⟩,⟨⟨Z646,Z5544,Z646,Z646⟩,⟨(R (R Z1658 u80 80) u128 128),Z6761,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R u57 Z3033 57),(R Z4231 u114 114)⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5810 u107 107) u115 115),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u7 Z1996 7),(R Z7199 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3424,(R Z4618 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4702 u115 115) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z996 u28 28) u52 52),Z5899,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u120 Z2076 120),Z7315,(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3489⟩,⟨⟨(R u38 Z267 38),(R (R Z5067 u84 84) u114 114),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u120 Z1217 120),Z6218,(R u120 Z1217 120),(R u120 Z1217 120)⟩,Z2409,Z3715⟩,⟨⟨(R u26 Z459 26),(R (R Z5283 u107 107) u124 124),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1557,Z6514,Z1557,Z1557⟩,(R Z2850 u56 56),Z4054⟩,⟨⟨(R u7 Z707 7),(R Z5612 u115 115),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1845 100),Z6835,(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z3211,Z4382⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4927,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1088,Z6006,Z1088,Z1088⟩,⟨Z2171,(R Z7470 u80 80),Z2171,Z2171⟩,Z3534⟩,⟨⟨(R u71 Z321 71),(R (R Z5123 u84 84) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1280 121),(R Z6302 u80 80),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2477 u46 46) u64 64),Z3776⟩,⟨⟨(R u76 Z525 76),(R Z5425 u114 114),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1585,Z6602,Z1585,Z1585⟩,(R u57 Z2941 57),(R Z4116 u124 124)⟩,⟨⟨Z768,(R Z5649 u117 117),Z768,Z768⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z6932 u80 80),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,Z3321,Z4430⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4986 u115 115),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1126,Z6078,Z1126,Z1126⟩,⟨Z2210,Z7517,Z2210,Z2210⟩,Z3593⟩,⟨⟨(R u7 Z338 7),(R Z5177 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1384,Z6370,Z1384,Z1384⟩,Z2579,Z3835⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5492 u124 124),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1614,Z6715,Z1614,Z1614⟩,(R u121 Z2963 121),(R (R Z4170 u84 84) u115 115)⟩,⟨⟨(R u65 Z854 65),(R (R Z5781 u115 115) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u38 Z1948 38) u46 46),(R Z7079 u80 80),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,Z3375,(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z5040 u124 124),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u71 Z1163 71),Z6154,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u109 Z2336 109),(R Z7593 u28 28),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3649⟩,⟨⟨(R u1 Z392 1),(R Z5229 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1485,Z6434,Z1485,Z1485⟩,Z2743,Z3875⟩,⟨⟨Z657,(R Z5552 u107 107),Z657,Z657⟩,⟨(R u1 Z1675 1),(R Z6782 u80 80),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4240 u117 117)⟩,⟨⟨Z922,(R (R Z5839 u114 114) u117 117),Z922,Z922⟩,⟨(R u71 Z2013 71),Z7220,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3430,(R Z4659 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4715 u117 117) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1046,Z5962,Z1046,Z1046⟩,⟨(R u57 Z2093 57),Z7338,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3505⟩,⟨⟨(R Z295 u102 102),(R Z5072 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u120 Z1228 120),(R Z6234 u80 80),(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R u109 Z2431 109),Z3722⟩,⟨⟨(R u76 Z479 76),Z5297,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1562,(R Z6534 u28 28),Z1562,Z1562⟩,(R u120 Z2908 120),Z4068⟩,⟨⟨(R u7 Z716 7),(R Z5618 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1849 100),Z6878,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R Z3234 u64 64),(R Z4388 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4933 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1098 u30 30),Z6026,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2185,(R Z7491 u28 28),Z2185,Z2185⟩,Z3563⟩,⟨⟨(R u71 Z326 71),(R (R Z5152 u84 84) u115 115),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z6322 u80 80),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,(R (R Z2503 u80 80) u128 128),Z3783⟩,⟨⟨(R u76 Z576 76),(R Z5464 u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1590,Z6626,Z1590,Z1590⟩,(R u57 Z2945 57),(R Z4130 u84 84)⟩,⟨⟨(R Z780 u12 12),(R (R Z5757 u107 107) u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u100 Z1866 100),Z6947,(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z3326,(R Z4454 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5014,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1132 7),Z6102,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2243,(R Z7528 u28 28),Z2243,Z2243⟩,Z3611⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5183 u84 84) u115 115) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1390,Z6386,Z1390,Z1390⟩,(R Z2585 u58 58),Z3854⟩,⟨⟨(R Z621 u45 45),(R Z5498 u114 114),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6720,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u57 Z3019 57),(R (R Z4184 u84 84) u124 124)⟩,⟨⟨(R u26 Z875 26),(R (R Z5798 u107 107) u117 117),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u7 Z1981 7),(R Z7097 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3384,Z4586⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5045 u114 114) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1171 71),(R Z6174 u80 80),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u109 Z2346 109) u125 125),Z7614,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3675⟩,⟨⟨(R u65 Z415 65),(R Z5242 u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1496 u125 125),Z6446,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u62 (R u38 Z2780 38) 62),Z3879⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5567 u115 115),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),(R Z6796 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u62 (R u57 Z3125 57) 62),Z4318⟩,⟨⟨Z938,(R (R Z5845 u115 115) u124 124),Z938,Z938⟩,⟨(R u71 Z2021 71),(R Z7250 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3446,(R (R Z4674 u114 114) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4680 u114 114) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z967 u84 84) u115 115),(R (R Z5859 u114 114) u117 117),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R (R Z2055 u36 36) u56 56),Z7287,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,Z3456⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5053 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,Z6190,Z1182,Z1182⟩,⟨(R u126 Z2386 126),(R Z7734 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3691⟩,⟨⟨(R u65 Z428 65),(R Z5271 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1536 126),Z6478,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u126 (R u120 Z2813 120) 126),Z3885⟩,⟨⟨(R Z699 u80 80),(R (R Z5579 u115 115) u124 124),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u38 Z1729 38),Z6811,(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R u126 Z3204 126),(R Z4346 u114 114)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4906 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1073 u117 117),Z5978,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2136,(R Z7412 u80 80),Z2136,Z2136⟩,Z3519⟩,⟨⟨(R u7 Z306 7),(R Z5105 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z6258,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,(R Z2452 u107 107),Z3756⟩,⟨⟨Z512,(R (R Z5305 u115 115) u124 124),Z512,Z512⟩,⟨Z1576,(R Z6554 u28 28),Z1576,Z1576⟩,(R u120 (R u116 Z2917 116) 120),(R Z4099 u114 114)⟩,⟨⟨(R u71 Z742 71),(R Z5636 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z6891 u28 28),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,(R (R Z3258 u125 125) u128 128),(R Z4402 u115 115)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4960 u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1105,(R Z6042 u80 80),Z1105,Z1105⟩,⟨Z2196,Z7501,Z2196,Z2196⟩,Z3570⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5159 u84 84) u107 107) u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1364 u28 28),(R Z6338 u80 80),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u57 Z2512 57),Z3805⟩,⟨⟨(R u76 Z587 76),(R Z5474 u107 107),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1597,Z6658,Z1597,Z1597⟩,(R u121 Z2952 121),(R Z4150 u84 84)⟩,⟨⟨(R u1 Z825 1),(R Z5772 u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u38 Z1925 38),Z7031,(R u38 Z1925 38),(R u38 Z1925 38)⟩,Z3352,(R Z4556 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5020,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1143 7),Z6122,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2279 100),Z7583,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3618⟩,⟨⟨(R u71 Z364 71),Z5212,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z6410 u28 28),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,(R Z2634 u52 52),Z3862⟩,⟨⟨(R u109 Z635 109),(R Z5515 u114 114),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6745,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u57 Z3030 57),Z4214⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5805 u107 107) u114 114) u124 124),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),Z7155,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3413,(R (R Z4606 u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4688 u114 114) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z973,(R (R Z5871 u117 117) u124 124),Z973,Z973⟩,⟨(R u120 (R u100 Z2073 100) 120),Z7307,(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,Z3471⟩,⟨⟨(R u38 Z263 38),(R Z5063 u84 84),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R Z1205 u56 56),Z6202,(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2406,Z3708⟩,⟨⟨Z440,(R Z5278 u107 107),Z440,Z440⟩,⟨Z1553,Z6502,Z1553,Z1553⟩,Z2843,(R Z3967 u124 124)⟩,⟨⟨Z703,(R Z5608 u107 107),Z703,Z703⟩,⟨(R Z1787 u36 36),Z6818,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u126 Z3208 126),(R Z4362 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4917 u84 84) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,Z5994,Z1077,Z1077⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7419 u80 80),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3530⟩,⟨⟨(R u71 Z318 71),(R (R Z5113 u84 84) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1274 121),(R Z6294 u80 80),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2463,Z3762⟩,⟨⟨(R Z518 u12 12),(R Z5312 u124 124),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1581,Z6582,Z1581,Z1581⟩,(R u57 Z2938 57),(R Z4107 u117 117)⟩,⟨⟨(R u71 Z749 71),(R (R Z5643 u115 115) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6920,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,Z3317,(R Z4414 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4977 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R Z6062 u28 28),Z1114,Z1114⟩,⟨Z2204,Z7508,Z2204,Z2204⟩,Z3579⟩,⟨⟨(R u7 Z335 7),(R (R Z5172 u84 84) u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1374,Z6358,Z1374,Z1374⟩,(R (R (R Z2556 u114 114) u115 115) u117 117),Z3824⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z5479 u107 107) u124 124),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1604,Z6690,Z1604,Z1604⟩,(R u121 Z2957 121),(R (R Z4166 u84 84) u114 114)⟩,⟨⟨(R u65 Z845 65),(R (R Z5777 u114 114) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u38 Z1937 38),(R Z7070 u80 80),(R u38 Z1937 38),(R u38 Z1937 38)⟩,Z3359,(R Z4567 u114 114)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z5027 u107 107) u124 124),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u7 Z1149 7),Z6142,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u109 Z2325 109),(R Z7590 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3644⟩,⟨⟨(R Z386 u80 80),(R Z5218 u117 117),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1470 u30 30),Z6422,(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2735,Z3868⟩,⟨⟨Z652,(R Z5545 u114 114),Z652,Z652⟩,⟨Z1659,(R Z6764 u80 80),Z1659,Z1659⟩,(R u57 Z3034 57),(R Z4233 u115 115)⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R (R Z5812 u107 107) u117 117) u124 124),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u7 Z1997 7),Z7202,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3425,(R Z4649 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4704 u115 115) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R Z5915 u28 28),Z1023,Z1023⟩,⟨Z2083,(R Z7322 u28 28),Z2083,Z2083⟩,Z3498⟩,⟨⟨Z268,(R (R Z5068 u84 84) u115 115),Z268,Z268⟩,⟨Z1222,Z6222,Z1222,Z1222⟩,(R Z2423 u45 45),Z3716⟩,⟨⟨(R u26 Z460 26),(R Z5292 u114 114),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1558,Z6518,Z1558,Z1558⟩,(R u120 Z2859 120),Z4056⟩,⟨⟨(R u7 Z710 7),(R Z5613 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1846 100),Z6851,(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z3231,Z4383⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4928 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1089,Z6010,Z1089,Z1089⟩,⟨Z2175,(R Z7471 u80 80),Z2175,Z2175⟩,Z3545⟩,⟨⟨(R u71 Z322 71),(R (R Z5148 u84 84) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1282 u90 90),(R (R Z6310 u28 28) u80 80),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R (R Z2478 u46 46) u64 64),Z3778⟩,⟨⟨(R Z545 u107 107),(R Z5429 u124 124),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1586,Z6606,Z1586,Z1586⟩,(R u57 Z2942 57),Z4118⟩,⟨⟨Z774,(R Z5652 u124 124),Z774,Z774⟩,⟨(R u100 Z1862 100),(R Z6934 u80 80),(R u100 Z1862 100),(R u100 Z1862 100)⟩,Z3323,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4987 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1127,Z6082,Z1127,Z1127⟩,⟨Z2212,Z7518,Z2212,Z2212⟩,Z3596⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5179 u84 84) u114 114) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1386,Z6374,Z1386,Z1386⟩,(R (R Z2581 u52 52) u58 58),Z3837⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z5494 u114 114) u115 115),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6716 u80 80),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R u121 Z2964 121) u125 125),(R (R Z4174 u84 84) u117 117)⟩,⟨⟨(R u65 Z856 65),(R (R Z5784 u117 117) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u38 Z1949 38) u46 46),Z7082,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,Z3376,(R Z4576 u117 117)⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z5041,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u71 Z1165 71),Z6158,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z7594 u28 28),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3651⟩,⟨⟨(R u1 Z398 1),(R Z5231 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1487,Z6435,Z1487,Z1487⟩,Z2744,Z3876⟩,⟨⟨Z663,(R (R Z5553 u107 107) u114 114),Z663,Z663⟩,⟨(R u65 Z1692 65),(R Z6790 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4248 u124 124)⟩,⟨⟨Z926,(R (R Z5841 u114 114) u124 124),Z926,Z926⟩,⟨(R u71 Z2016 71),Z7224,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3441,(R Z4660 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4720 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1051,Z5963,Z1051,Z1051⟩,⟨(R u57 Z2099 57),(R Z7398 u80 80),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3506⟩,⟨⟨(R Z296 u102 102),(R Z5088 u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1229 u84 84),Z6238,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2435,Z3725⟩,⟨⟨(R u76 Z481 76),(R (R Z5298 u114 114) u115 115),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1563,(R Z6538 u28 28),Z1563,Z1563⟩,(R u120 (R u116 Z2910 116) 120),Z4082⟩,⟨⟨(R u7 Z719 7),(R (R Z5619 u107 107) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6882,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,Z3254,Z4394⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4935 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1100 u30 30),Z6030,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2186,Z7492,Z2186,Z2186⟩,Z3564⟩,⟨⟨(R u71 Z327 71),(R (R Z5153 u84 84) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z6326 u80 80),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R (R Z2504 u80 80) u128 128),Z3786⟩,⟨⟨(R u76 Z580 76),Z5466,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1591,Z6634,Z1591,Z1591⟩,(R u57 Z2946 57),(R Z4132 u84 84)⟩,⟨⟨(R Z783 u12 12),(R (R Z5759 u107 107) u124 124),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1871,(R Z6949 u28 28),Z1871,Z1871⟩,Z3333,(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5015 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1135 7),(R Z6110 u80 80),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2245,(R Z7530 u28 28),Z2245,Z2245⟩,Z3613⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5185 u84 84) u115 115) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1391,Z6390,Z1391,Z1391⟩,(R (R Z2586 u52 52) u58 58),Z3858⟩,⟨⟨(R Z623 u45 45),(R (R Z5501 u115 115) u124 124),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1633,Z6734,Z1633,Z1633⟩,(R u57 Z3020 57),(R Z4186 u84 84)⟩,⟨⟨Z877,(R (R Z5800 u107 107) u124 124),Z877,Z877⟩,⟨(R u7 Z1984 7),Z7100,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3385,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5046 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1172 71),Z6178,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u109 Z2347 109) u125 125),Z7615,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3677⟩,⟨⟨(R u65 Z418 65),(R Z5243 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1497 u125 125),Z6450,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u62 Z2781 62),Z3880⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5570 u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),Z6797,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u62 (R u57 Z3129 57) 62),Z4330⟩,⟨⟨Z940,(R (R Z5848 u117 117) u124 124),Z940,Z940⟩,⟨(R u71 Z2022 71),(R Z7253 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3449,(R (R Z4675 u114 114) u115 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24914 ok24914)
