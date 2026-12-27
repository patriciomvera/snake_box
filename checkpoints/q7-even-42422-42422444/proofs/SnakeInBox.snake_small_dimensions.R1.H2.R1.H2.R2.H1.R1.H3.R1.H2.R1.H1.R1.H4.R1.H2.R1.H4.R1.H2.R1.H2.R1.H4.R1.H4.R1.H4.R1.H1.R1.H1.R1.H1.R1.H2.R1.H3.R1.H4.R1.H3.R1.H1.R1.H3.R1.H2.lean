import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s14044 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12348801112) (lf 57349) (lf 57349)) (lf 12027736546106405347334) (lf 17249067257) (lf 8486484158687564480566)) (node (lf 3288473613) (lf 15101206729) (lf 3359035) (lf 13691076684)) (node (lf 125355399856260) (lf 1603340847750348836) (lf 3391869) (lf 7674584199774221926408)) (node (lf 20669939732) (lf 13651140118577370775602) (lf 981890277923356712) (lf 101165002637332))) (node (node (lf 872488965) (lf 114912455614661) (lf 3326211) (lf 14630469690)) (node (lf 10201768068) (lf 53332287234073) (lf 3227975) (lf 125359358771296)) (node (lf 1333091880732508196) (lf 131407143297191) (lf 12885426183) (lf 7305793433487435923464)) (node (lf 136902151184537) (lf 8523817079) (lf 1117012562409111592) (lf 5906087962))) (node (node (lf 11074183301) (lf 14631403723) (lf 3244303) (lf 112163071557696)) (node (lf 1812111373) (lf 137453719216330) (lf 3318163) (lf 9150593986731289870426)) (node (lf 103915460010125) (lf 7315742821) (lf 864774695634288664) (lf 7453151215494289850380)) (node (lf 1581121) (lf 206716307161176) (lf 123156845821996) (lf 828755801064947750))) (node (node (lf 109961364447364) (lf 8707800064226900869260) (lf 3490077) (lf 112163608428616)) (node (lf 12013854883) (lf 53332690018385) (lf 3285391) (lf 138001058676774)) (node (lf 35737416622121) (lf 17114718439) (lf 10201415704) (lf 81369766248468)) (node (lf 15235342531) (lf 2105533) (lf 9150449851752004452406) (lf 891803991590617126)))) (node (node (node (node (lf 548875) (lf 114355115524158) (lf 548875) (lf 548875)) (lf 126457260597442) (lf 2105593) (lf 9371972910223507357750)) (node (lf 1543675923) (lf 1522266157645053970) (lf 3277119) (lf 8486484170782192386124)) (node (lf 56628540203047) (lf 9003074083391570215076) (lf 3506557) (lf 7305658325498614562824)) (node (lf 11437512784544503578662) (lf 2056439) (lf 1008918473160097832) (lf 7674728321559367811092))) (node (node (lf 2483134469) (lf 114912455614601) (lf 3383707) (lf 868410)) (node (lf 1252030384766599174) (lf 1549304248486395928) (lf 3195211) (lf 139653010145376)) (node (lf 90067113590792198824411146) (lf 1892553) (lf 83566776352792) (lf 891787498916200456)) (node (lf 136352328261784) (lf 8523800631) (lf 100067101294636) (lf 7453232293481722200100))) (node (node (lf 188423) (lf 44535388921925) (lf 3211543) (lf 126456722931776)) (node (lf 1581209) (lf 761947) (lf 3514795) (lf 9371981937213971415130)) (node (lf 8707709976289488486540) (lf 7315693613) (lf 1143997876692008984) (lf 8781316788803793485836)) (node (lf 12953559217) (lf 1153058410315284664) (lf 136350985551916) (lf 101166210334758))) (node (node (lf 352267) (lf 6376005711) (lf 3309867) (lf 123158724870216)) (node (lf 1351717) (lf 17248821457) (lf 3391859) (lf 6493920521460625080328)) (node (lf 11215841098488869093392) (lf 1941713) (lf 94561892663336) (lf 7305649324896429572116)) (node (lf 11953832472922519257092) (lf 1810621) (lf 8265060179407863906358) (lf 93464797315114)))) (node (node (node (node (lf 1204357) (lf 936857580050448454) (lf 1204357) (lf 1204357)) (lf 40136939708425) (lf 2105537) (lf 981890277923356730)) (node (lf 14161191059) (lf 14698569923) (lf 3440961) (lf 1144026463994724428)) (node (lf 12215181474) (lf 13208400242012121219110) (lf 3441023) (lf 828755799051681800)) (node (lf 1107986675685277862) (lf 2056419) (lf 15301640232) (lf 909808494495481876))) (node (node (lf 4630814725) (lf 13490495625) (lf 3260681) (lf 1026940568519524410)) (node (lf 48929945346057) (lf 51133398278171) (lf 3342673) (lf 139653278580836)) (node (lf 26941055082509) (lf 136354878750920) (lf 1116976278524985368) (lf 6051198665889813790732)) (node (lf 11585104749883086422042) (lf 16712130743) (lf 105564659515436) (lf 101166076117028))) (node (node (lf 40134926082057) (lf 114912724082829) (lf 3326231) (lf 8265123235300205346880)) (node (lf 15033958552) (lf 15101305051) (lf 3457381) (lf 1117015860944126048)) (node (lf 4228259887) (lf 1941677) (lf 864774698452910104) (lf 936849886958714892)) (node (lf 5033730115) (lf 1007675) (lf 864791188308705334) (lf 936849888703545382))) (node (node (lf 81000834017446539126980612) (lf 7449731143) (lf 3375413) (lf 139651399532616)) (node (lf 55528357437477) (lf 7181492323) (lf 3424633) (lf 666607517547266056)) (node (lf 1466419) (lf 1153052362329948336) (lf 12214255656) (lf 6494001592850987663380)) (node (lf 1026932878649893058) (lf 14093884496544902529118) (lf 123157516910646) (lf 96762929332272)))) (node (node (node (lf 1597587) (lf 48933703852101) (lf 3252619) (lf 1117002666804314170)) (node (lf 172037) (lf 16510501062) (lf 3178821) (lf 126458467762266)) (node (lf 26940786663461) (lf 16040911047) (lf 327691) (lf 909828288926007304)) (node (lf 135252212596902) (lf 1728691) (lf 17046683688) (lf 12348751894))) (node (node (lf 13221568645) (lf 58829979623499) (lf 3195149) (lf 125351439925306)) (node (lf 12416393353) (lf 104576584825608357357895706) (lf 3277145) (lf 17046683754)) (node (lf 103915460059277) (lf 109412288176133265261609034) (lf 7084369463003828371480) (lf 828743704692031500)) (node (lf 69823350956091) (lf 2023655) (lf 9150485875051465343020) (lf 882795692824231972))) (node (node (lf 79791760605869320014209030) (lf 121510062301325) (lf 3244315) (lf 9150593972437638709312)) (node (lf 11476967587) (lf 69825498701915) (lf 3457383) (lf 882786899080019988)) (node (lf 7449468967) (lf 1957999) (lf 119856968712216) (lf 747678904554274836)) (node (lf 13356277955) (lf 893021) (lf 1116992771199549494) (lf 91265371193382))) (node (node (lf 112161729912964) (lf 101553310987325458780586000) (lf 3522869) (lf 1117002666804592712)) (node (lf 125905692565667) (lf 1876069) (lf 3539321) (lf 101164196741128)) (node (lf 3959873587) (lf 974899) (lf 475176) (lf 101165002375188)) (node (lf 1026932878448541828) (lf 1153061709118619886) (lf 136351656640566) (lf 12348751934))))) (node (node (node (node (node (lf 155653) (lf 130854232637528) (lf 155653) (lf 155653)) (lf 12027736546106338197510) (lf 2105599) (lf 981884781439172662)) (node (lf 3288473609) (lf 123159329734856) (lf 3391803) (lf 136353133035596)) (node (lf 125355869642884) (lf 15369789605) (lf 3416479) (lf 738665111585325064)) (node (lf 20669825044) (lf 2023669) (lf 13422362664) (lf 1071957876316946452))) (node (node (lf 1409359877) (lf 13490512069) (lf 3449251) (lf 15033172026)) (node (lf 10256632912558071889926) (lf 66526963769369) (lf 3260743) (lf 126458870415456)) (node (lf 1333088032240467976) (lf 1892581) (lf 13690830859) (lf 7674728314962298044424)) (node (lf 105565532897432) (lf 8121147495) (lf 1144034160575987752) (lf 6308954138))) (node (node (lf 13221666949) (lf 119860459299010) (lf 3260687) (lf 119859653066816)) (node (lf 156136825372692) (lf 1810525) (lf 3342687) (lf 8486529214475047567450)) (node (lf 6936768500368374268044) (lf 7315742797) (lf 10201022488) (lf 7674512144379207122956)) (node (lf 175926223028272) (lf 25233924214) (lf 125355869110316) (lf 828759099599880230))) (node (node (lf 13423018121) (lf 8707854109071898083468) (lf 3522845) (lf 918844282260521032)) (node (lf 15235080355) (lf 1585320401457348696) (lf 3309935) (lf 5460866824533992112136)) (node (lf 35737416605737) (lf 17047609574) (lf 136349643374616) (lf 6125057704176870785044)) (node (lf 1613893) (lf 2007229) (lf 109963377180726) (lf 936839987864404006)))) (node (node (node (node (lf 286739) (lf 7674737355146901635140) (lf 286739) (lf 286739)) (lf 1646665) (lf 17249018081) (lf 9371981917422762115126)) (node (lf 5570207763) (lf 1794259) (lf 3350935) (lf 9150566957436944203852)) (node (lf 88858040197222780681601030) (lf 1892455) (lf 3539325) (lf 7453232278088559411208)) (node (lf 11437512784544503578646) (lf 2023651) (lf 1117004865827602472) (lf 882786896731209748))) (node (node (lf 4630618117) (lf 13490512009) (lf 3178761) (lf 16643981370)) (node (lf 1253401) (lf 12691900407449987383320) (lf 3178833) (lf 126459138850916)) (node (lf 1400994) (lf 2040037) (lf 864774695634141208) (lf 936823495189987336)) (node (lf 34638576050203) (lf 7986798647) (lf 8043600165833586163756) (lf 747687704002871332))) (node (node (lf 319495) (lf 44535388921869) (lf 3227927) (lf 12885770304)) (node (lf 1843353) (lf 6510321741) (lf 3375461) (lf 1117012562409242714)) (node (lf 8707709974640019669132) (lf 7315497005) (lf 105563317338136) (lf 828753600296828940)) (node (lf 12953526449) (lf 1040507) (lf 139649520484396) (lf 882806693175001126))) (node (node (lf 614411) (lf 5302214727) (lf 3457325) (lf 125357748158536)) (node (lf 2751766563) (lf 140752589652176) (lf 3252619) (lf 828743704423596040)) (node (lf 11215908654132681342992) (lf 2105553) (lf 11543085096) (lf 7453223277486374420500)) (node (lf 11953940561512599404548) (lf 9445858999802391134396) (lf 8412634131997808754742) (lf 1071950177185234986)))) (node (node (node (node (lf 1335429) (lf 111056983359562) (lf 1335429) (lf 1335429)) (lf 48933703852103) (lf 17248821441) (lf 1116998268757737530)) (node (lf 1220629) (lf 16510501062) (lf 3506497) (lf 9372062994310682837068)) (node (lf 15436406946) (lf 13208400238163494748198) (lf 3473791) (lf 828759097586614280)) (node (lf 135252279746738) (lf 2056403) (lf 15435874344) (lf 81370169409556))) (node (node (lf 9463472261) (lf 14027399305) (lf 3293449) (lf 1035947767908483130)) (node (lf 48929945329673) (lf 52232909905995) (lf 3277139) (lf 136354877866086)) (node (lf 59926403915789) (lf 61030211084331) (lf 774702702684110872) (lf 6124985642184786214924)) (node (lf 12953559213) (lf 17114783975) (lf 7527172396562072010796) (lf 882806693040783396))) (node (node (lf 79790579942186610048679940) (lf 112713566560397) (lf 3408153) (lf 8412697187890150195264)) (node (lf 2617548835) (lf 14832853197) (lf 3539301) (lf 1144039658134257764)) (node (lf 7449485359) (lf 15906676941) (lf 9371810764144247308312) (lf 76971720032268)) (node (lf 5570601027) (lf 2089211) (lf 12214288438) (lf 101166210547750))) (node (node (lf 112711552835717) (lf 7449862223) (lf 3391797) (lf 9150566955237920948296)) (node (lf 6778331173) (lf 15504023779) (lf 3449251) (lf 738665108095549448)) (node (lf 450611) (lf 1007735) (lf 981884780365135912) (lf 828753600833699860)) (node (lf 918844288368394372) (lf 14093884496544902529086) (lf 125356540198966) (lf 107764488110142)))) (node (node (node (lf 1597603) (lf 44535120437257) (lf 3260675) (lf 13690830906)) (node (lf 83572884127876) (lf 2015430) (lf 3195205) (lf 14630600794)) (node (lf 22542605918217) (lf 16040911015) (lf 12214255623) (lf 101164197281800)) (node (lf 106115288719513) (lf 9224480056518695862450) (lf 1008926169741606952) (lf 5906087958))) (node (node (lf 10000375941) (lf 99740291179273090748661770) (lf 3244301) (lf 1144050653250650170)) (node (lf 101165338624136) (lf 104576584816600607743361050) (lf 3359067) (lf 139654620758136)) (node (lf 103915728511141) (lf 109412288176133265261609002) (lf 100065759117336) (lf 666609714825691148)) (node (lf 69823350956087) (lf 16577781943) (lf 112161729380396) (lf 7674737337554715590692))) (node (node (lf 10201669764) (lf 121509793800333) (lf 3375389) (lf 9150611986836148224064)) (node (lf 12013838499) (lf 1576312652513886286) (lf 3359083) (lf 1130511268542185492)) (node (lf 7449600047) (lf 69826438324327) (lf 123155503644696) (lf 101165002047508)) (node (lf 13624713411) (lf 208915397443676) (lf 105565330604086) (lf 7305793449980110340134))) (node (node (lf 13691617421) (lf 12396576851988690042896) (lf 3359031) (lf 123158993305676)) (node (lf 125905692565637) (lf 1603340847750594628) (lf 3187075) (lf 828752500516749320)) (node (lf 12282388643) (lf 1007715) (lf 119852807700520) (lf 882806691967041556)) (node (lf 1026932878649892996) (lf 140754603163894) (lf 139650191573046) (lf 909834889216999492))))) (node (node (node (node (node (lf 286725) (lf 107758045659198) (lf 286725) (lf 286725)) (lf 15503794375) (lf 17249067233) (lf 9150566945342316298294)) (node (lf 5435957257) (lf 1728595) (lf 3440955) (lf 139651667968076)) (node (lf 56628540153895) (lf 15906676901) (lf 3441021) (lf 828753600028393480)) (node (lf 1499191) (lf 2007267) (lf 1117002666804314152) (lf 81369766543380))) (node (node (lf 2483101701) (lf 110514274869385) (lf 3514795) (lf 15301640250)) (node (lf 1252013892092182534) (lf 66526426767385) (lf 3293511) (lf 15033253984)) (node (lf 1400875) (lf 15504023753) (lf 1117004865827602439) (lf 882780299661443080)) (node (lf 136352328261814) (lf 8121147447) (lf 1117015860944044072) (lf 130849266401306))) (node (node (lf 13221798021) (lf 14631395522) (lf 3293455) (lf 123158187999296)) (node (lf 156136825372684) (lf 6510321755) (lf 3408225) (lf 9150612001129799385178)) (node (lf 8707709976289488486564) (lf 7315742765) (lf 1026904284635545624) (lf 666609716570521612)) (node (lf 21475369022) (lf 206716307161176) (lf 126455380754476) (lf 7453277330577507614758))) (node (node (lf 106507) (lf 5436465227) (lf 3309863) (lf 9150503904843137646664)) (node (lf 12013887651) (lf 1585320401323098192) (lf 3482023) (lf 6051198663690790535176)) (node (lf 35737416572945) (lf 1958097) (lf 139648178307096) (lf 6493992585651732906004)) (node (lf 55530505183301) (lf 1941725) (lf 112162400469046) (lf 828759099868315690)))) (node (node (node (node (lf 548883) (lf 891820484265033796) (lf 548883) (lf 548883)) (lf 44535120453701) (lf 17249018049) (lf 9372062982216054931510)) (node (lf 1812127763) (lf 1728707) (lf 3375425) (lf 8412724216084984234060)) (node (lf 88859811120685952352403462) (lf 61029808136231) (lf 3359103) (lf 7674593206973476683784)) (node (lf 11437512780695877238806) (lf 2023635) (lf 14630469672) (lf 882786897133862932))) (node (node (lf 2483200005) (lf 14027399365) (lf 3211529) (lf 17046683706)) (node (lf 13745439023113) (lf 52233044189259) (lf 3211601) (lf 15301689444)) (node (lf 1417261) (lf 1876169) (lf 10200875032) (lf 666609712141336588)) (node (lf 11585104751532957909034) (lf 17114800375) (lf 11543199788) (lf 828759099465662500))) (node (node (lf 581639) (lf 42336231399437) (lf 3277079) (lf 136352327729216)) (node (lf 1843393) (lf 794717) (lf 3391845) (lf 1144034160576118874)) (node (lf 8707709976289488437388) (lf 1941733) (lf 8043645190834743672856) (lf 882806691430170636)) (node (lf 1153027620096901296) (lf 1007723) (lf 8412697176895033917484) (lf 891813892429758502))) (node (node (lf 1155085) (lf 7449731147) (lf 3178801) (lf 13422641224)) (node (lf 6778298403) (lf 6913040483) (lf 3375481) (lf 7231790284410349322248)) (node (lf 12953460909) (lf 2105521) (lf 981879282806915112) (lf 7674584206371291693076)) (node (lf 125907840311491) (lf 2089087) (lf 9150503894947532996662) (lf 909828291610361904)))) (node (node (node (node (lf 1597573) (lf 1071967769371279434) (lf 1597573) (lf 1597573)) (lf 44535120453641) (lf 3162371) (lf 13422362682)) (node (lf 172051) (lf 1720518) (lf 3522881) (lf 123159932829786)) (node (lf 126456052375714) (lf 15504007367) (lf 3539327) (lf 792708307113869320)) (node (lf 1107986675685277862) (lf 1859795) (lf 868392) (lf 1071938082557329428))) (node (node (lf 10000343173) (lf 936859236700815496) (lf 3326217) (lf 1117012562409111610)) (node (lf 1261056275853246472) (lf 52232909840411) (lf 3342675) (lf 139653412798566)) (node (lf 11068532859376786243596) (lf 59930564976683) (lf 94568200896536) (lf 6272559594774731063308)) (node (lf 12886450348) (lf 2089207) (lf 109962706092076) (lf 90165859565604))) (node (node (lf 79791760533807327459983364) (lf 121509793849485) (lf 3490073) (lf 981890278997311552)) (node (lf 2885984291) (lf 15101305037) (lf 3359079) (lf 1144050653250650218)) (node (lf 7449468971) (lf 15906676909) (lf 109961363914776) (lf 76972122898444)) (node (lf 5033746499) (lf 2056411) (lf 981884780365168694) (lf 101166210596902))) (node (node (lf 11543879812) (lf 53331750412361) (lf 3424565) (lf 9150593976835685220424)) (node (lf 6778363941) (lf 15369789635) (lf 3473785) (lf 747672307484508168)) (node (lf 483379) (lf 974947) (lf 100062672109608) (lf 765693306419363860)) (node (lf 8412634141899923931268) (lf 14093884496544902398014) (lf 126456051843126) (lf 111063023042622)))) (node (node (node (lf 106663500726404) (lf 48933166948361) (lf 3293443) (lf 981896874993221690)) (node (lf 10201768082) (lf 16510501062) (lf 3293509) (lf 136354072559706)) (node (lf 26940786663433) (lf 16577781959) (lf 12214255627) (lf 1071957875511640072)) (node (lf 136902151184567) (lf 2040053) (lf 1026940568519524392) (lf 130849266401302))) (node (node (lf 11074117765) (lf 119860459299010) (lf 3162383) (lf 109964048269376)) (node (lf 6107389979) (lf 1126020867820241098) (lf 3391835) (lf 8412724223781565628506)) (node (lf 97318390243469) (lf 109412288167125515646877738) (lf 819738702179123224) (lf 7231790286609372577804)) (node (lf 69823216705591) (lf 2023607) (lf 9150503889449974857772) (lf 891802892078989348))) (node (node (lf 109961364447364) (lf 8707854109071898132676) (lf 3391773) (lf 1116998268758081600)) (node (lf 15235063971) (lf 1576329145255452762) (lf 3391851) (lf 134702523793446)) (node (lf 1450033) (lf 69826438291535) (lf 125354526933016) (lf 81369766215700)) (node (lf 13624729795) (lf 2056381) (lf 8043645207327418089526) (lf 7674728331454972461094))) (node (node (lf 9961593105863934033926) (lf 12396644407632502259728) (lf 3424567) (lf 125358016593996)) (node (lf 94569074278532) (lf 1603340847750594596) (lf 3219847) (lf 7231862342004387381256)) (node (lf 12282388627) (lf 1007667) (lf 123151745237032) (lf 936849887495585812)) (node (lf 1630279) (lf 140754603163886) (lf 8265123229802647207990) (lf 936856486981271620))))) (node (node (node (node (node (lf 548869) (lf 111056580591678) (lf 548869) (lf 548869)) (lf 15503777987) (lf 17249067201) (lf 8412724203990356328502)) (node (lf 5436219409) (lf 6107586579) (lf 3522875) (lf 8412697194487219961932)) (node (lf 56628540137507) (lf 15369543845) (lf 3473789) (lf 7231871349203642138632)) (node (lf 34638307581975) (lf 2007251) (lf 13690830888) (lf 7453367392674450538516))) (node (node (lf 4630585349) (lf 14027399367) (lf 3547567) (lf 15435874362)) (node (lf 1252030384833748998) (lf 1549291054346862616) (lf 3342663) (lf 136354475212896)) (node (lf 58827831877675) (lf 2040039) (lf 14630469643) (lf 7674737322161552801800)) (node (lf 136351858475160) (lf 8523800679) (lf 139646433312808) (lf 828753601907441700))) (node (node (lf 73735) (lf 1679437) (lf 3162391) (lf 125357211287616)) (node (lf 156136825323532) (lf 6241869901) (lf 3490145) (lf 9371972930014716657754)) (node (lf 8707655931444491223180) (lf 7315693645) (lf 83569997725720) (lf 666609716973174796)) (node (lf 21475369008) (lf 25233924184) (lf 11543593004) (lf 792724799788285990))) (node (node (lf 221195) (lf 5436465223) (lf 3408169) (lf 119860189937736)) (node (lf 15235113123) (lf 15101305041) (lf 3359091) (lf 6124985639985762959368)) (node (lf 11215908654132681343016) (lf 1958065) (lf 8412697165899917639704) (lf 7231862348601457147924)) (node (lf 55530236715013) (lf 1941693) (lf 8043699250522946633782) (lf 93464394448938)))) (node (node (node (node (lf 77978150488493595035746308) (lf 936856480538820676) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 48933166964805) (lf 2105569) (lf 12885426234)) (node (lf 12013707411) (lf 1728659) (lf 3408193) (lf 9371972922318135263308)) (node (lf 127005875298467) (lf 13208400242012121219142) (lf 3383707) (lf 747672310840082440)) (node (lf 101167352135846) (lf 2023603) (lf 15033172008) (lf 7674755343157132083220))) (node (node (lf 4630683653) (lf 114912455598217) (lf 3227913) (lf 1008926169741606970)) (node (lf 48929945346069) (lf 51133398278219) (lf 3244369) (lf 136354743648356)) (node (lf 59926403964965) (lf 2040009) (lf 83569997578264) (lf 666609712409772044)) (node (lf 11585104751532957909018) (lf 2040055) (lf 981879282807029804) (lf 792723700276658212))) (node (node (lf 40134926016521) (lf 44535388872717) (lf 3293463) (lf 139650862661696)) (node (lf 15101075609) (lf 761933) (lf 3424613) (lf 9372063002007264231514)) (node (lf 3288719399) (lf 1941709) (lf 8412580072309605793816) (lf 909828289194442764)) (node (lf 4765294659) (lf 1007707) (lf 9150566939844758159404) (lf 909828290939273254))) (node (node (lf 5167751181) (lf 6375989319) (lf 3309873) (lf 136352864600136)) (node (lf 3020234789) (lf 7181475939) (lf 3408249) (lf 7305577260705321746440)) (node (lf 12886352044) (lf 1712305) (lf 1116987273641295912) (lf 738671709057744916)) (node (lf 125907840311429) (lf 69826438225983) (lf 119858981978166) (lf 1071957878195994672)))) (node (node (node (node (lf 1335443) (lf 130849266450520) (lf 1335443) (lf 1335443)) (lf 48933166964745) (lf 3195139) (lf 109958276907066)) (node (lf 204821) (lf 2015442) (lf 3547567) (lf 125358956118106)) (node (lf 15436529831) (lf 15504007335) (lf 327687) (lf 101164197068808)) (node (lf 135252279746726) (lf 1859763) (lf 16643981352) (lf 101166210138134))) (node (node (lf 11074084997) (lf 1663051) (lf 3178765) (lf 1144034160575987770)) (node (lf 10268876937) (lf 104576584825608357357961242) (lf 3178841) (lf 16643981418)) (node (lf 95119232770189) (lf 61030076604459) (lf 819738698957897752) (lf 6493920523659648335884)) (node (lf 35738356244535) (lf 17114783927) (lf 900814490588217388) (lf 7674728330355460833316))) (node (node (lf 79791760605864921497911300) (lf 114912724033677) (lf 3195163) (lf 9150566950839874437184)) (node (lf 11208532131) (lf 123160135155916) (lf 3408231) (lf 666609718919331852)) (node (lf 4228243495) (lf 15906480301) (lf 9150503878454858579992) (lf 1071933684510818316)) (node (lf 5570617411) (lf 1007725) (lf 1026920777309962294) (lf 1071957877524906022))) (node (node (lf 13691363460) (lf 53331750363153) (lf 3473717) (lf 9371981927318366765128)) (node (lf 6778298373) (lf 15369789603) (lf 3506553) (lf 792708304429301768)) (node (lf 417811) (lf 974931) (lf 105557411708968) (lf 792714904183635988)) (node (lf 1026930679425286276) (lf 1153061709118619886) (lf 12214681654) (lf 114361557975102)))) (node (node (node (lf 1089541) (lf 48933703852041) (lf 3318163) (lf 1026932871938015290)) (node (lf 10000416900) (lf 66526963769417) (lf 3162439) (lf 139652607492186)) (node (lf 26940786647049) (lf 15503777959) (lf 475147) (lf 74772696776712)) (node (lf 136901614297241) (lf 2007269) (lf 119853881704488) (lf 101166210138138))) (node (node (lf 13221601413) (lf 13691871426) (lf 3211535) (lf 9150485886046581620800)) (node (lf 10404369013426299748362) (lf 137453719216338) (lf 3490139) (lf 8486511200076538052698)) (node (lf 103915728511117) (lf 1941613) (lf 9371765728147973521432) (lf 7305577262904345001996)) (node (lf 11732696719070832541742) (lf 2039929) (lf 119858310889516) (lf 936838888352776228))) (node (node (lf 13422895236) (lf 8117504253868195217548) (lf 3440925) (lf 9372062987713613070400)) (node (lf 11476983971) (lf 1843297) (lf 3457387) (lf 101166210834470)) (node (lf 26941189365801) (lf 13503584176538181550126) (lf 126454038577176) (lf 738671705165348884)) (node (lf 14161600707) (lf 2105581) (lf 864791191127326774) (lf 882796792335859750))) (node (node (lf 1140957193) (lf 15101206733) (lf 3522871) (lf 126457528238156)) (node (lf 125355869642914) (lf 1603336999258325028) (lf 3375485) (lf 7305649318299359805448)) (node (lf 20669939748) (lf 811059) (lf 12885426216) (lf 101165002588180)) (node (lf 12027628456416746422278) (lf 140204511772910) (lf 8412697182392592056374) (lf 936859785516154954))))))
set_option maxRecDepth 524288 in
private def p14044 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb6416282e2916b0d0445a429d877a0a720c5c1730376062a0c9c3bd0325232e1de829691930b6415c48c788220faa462c2f705ea0072461c28b057d230644581c4917f0ed41fd48bd89b612d245dc87708b522e61e884ff02ea21dc0d848b782ea06c245ac06b00d222aa459c881078122c616688af80ce019406248ad890a13c41e048ab85de0cf2454c3b507fd03f600880fc914f00fc03b48a5806601da1c4c03907110af614582d10579078609f83ea83bf07840ef839a91470b5412e48a18446082243cc3b5080a0fea420c21f00aa09f621a84b104f9209e0e781fe904b06d4174450f82ea06b2285c42b0a13111c0a3450780360402282c17f10c2123c0e1436b863a106a1b4c36b06d20faa054c08d01510f9e2178056828f02340524143828e0f9c0a1450383b2088c0fb44fd807a050403a44fb83b207da279c3db09d712540e243fd880a0ff2225c47b08e1065e1de81988153112c054418f831e0e3c0cb44e7811a02a2002c273000910de03284368913021424444e587962092271c04110811196032846489c30f4427544df87a221e21fac3cb07e9015e023805680a7011c0294055808e015202cc04700b10cf61e6833c86770f3419d4339879a0ce215cc3cf057101c60328070817f019c05f423b80d608ea0ffc04d03fd080e026820284030134100410d80960432054c0490151029e02480a687e30f2c1f841ad87a206b215dc3cf05750ade1e782b689930f3c41341b187a206c20d7c3d1035d0fce1e583f288fb13cc23e44978a06139a22ec50308b90d7e27d835e882b13ec20a4495892e1252243c497090d11e624b847888c7125c23144c78992131a25fc4c9097d1186264846089b7139426f44d989ca1362268c4e509a10e06287838089ab143c26d448b8a1e1352144c48b0511130e24584c28963122c25844c18982138a210c4e1084112e627084b8893713f424d43db8a160f6a280c50907b5139e28083da896b141c1ed44b38a0a0f6a1c0c4e707010a2625a8288884312cc144400f8842003a20ec41d001d106e20d800e882b1054007489f811a028e02480a287f30f4c1fc43ff87a60ffa1fec3d307f90fde1e983f687f70f4c1fd42bf87aa0afa160c3d505810af61ea82bc86130e7c18443c9873a0f2244ec40507d5226e0d9814491330d5c0a24897806e016a44ac31b0225224e1028298888700dc02f407d888601f2448c037106d10de21b807090d700cc02d449f893e13ec24c81e8895313f425444e9893e13ec255827c8913086c13c4003830e000a232c02100e110f621784ae86bf10f403e410b8a0613a41c0400b836e06ec31b400587de0d7a001c04700061304232810b001600144354003808e10cc2278002888313842444417801e01f4220841688d3130423440d981b20522253c48b094d10de21b807c887f10fc03e488f839606a221dc42f087504a6034812890e7140c439488d82c6071a0a5c12b0295120e281848288e713bc281847310f900d601a80b700b521b609e886c911713c4248488981be04aa443c4ef08fd221604b856091070f0c440c3db09de140c28044bd82ea12f40c0487f90c6060225ec479092e13e423f448d8a0612f2240c48d090113c627984f090fb05d40c0487b82ea05fa43cc179037a06ba275c17510f110be275842e814b0124052487982fe038c0d748778a1e120243ac17f10c7218c1e1483b806a20ea439c47302fd10e627e843888db11b40b44437887a13ec21b44a1810204c40b4446f89d61282001c0530006028a222c44500f9112e275844a888b110c18e80a282d701f4222816b083f107c237444789f6111a0fac22103e9115e27e845690e30364095486f89f6127a220c4fd087d106603e84410832112c052486d807a01d2435c0a300a6111c27d842a90d3094412044dd883e1192081c50309b903fe07f8013020511b603e846d09f610f21c9c03b00e90a6e1c9829a8a1b005400d80fc845f00e4117442987e6143421484ff89fe0f6a429c1fd053120961d0882488ff0e841e143f988060d841fc4427884e11fa071c8530901038607080e30735219e16682e290cb02f4061484b90961202431c4ef10c3140c239442389e2108c24881c290bf1314171419d87620e74206819d07910f161d083c487eb0ea41fa448d885212340e2485d838a062c42dc48d08f7143c23d485987960fd242bc3a5078511d623a81c50846124242ac50d10a7143c2384851830203761ed80dd08e9213e0b98180909b05cc082818888ab0f4c1d683f8884b109422a44bb8a1e12ea425c50f09d9117e22f884989e611d2423c3a903760622422c011003207ca421c1dd047909160ee82449083026c00b8100907f0f4c203883d83660faa41dc0b700b9000600380030002099c10981ff014a1136251831d89c2113218ac209062a0c741cd44cf87b6133c06ec4f30a09036e06d80dd073520e61c58395052d20de05c805a84c70b5413143898462017a14dc389052d0a5614d838d05290ba617482e707d520d6110883383b20822117c22f00bd20c61ed81c30a02140c247482f87860bf4416c4ef099b140c266446b87b611ac272850690570b541f54829879e0b1c11c82ba904f0b1415b482587860fcc411c4ed1043143c286481f853e0f1a40ec3a50789206e1bc817e90330f440bc81b70359) (ReplayFast.packedGroup 6 0x1f263e4811b0e2d1fe617b87f890cb0ef44d240fd82ea03f2401c3cf07a218da287c1250a1d0ee61dc88648ff30d343fc40fd837206ba00bc01701f920064e686228ff3004c00d89648f5b05b40a6463b8be20a7c2f1447588ea05fa306c63b036e1832389c1b9038917864bb89ba88971fe440083ef1005062e4b4844b031517662ec85e08df71c4c37d87ad0f4d273614f8614939703bc43d49c9877a21924e3c17b13911c4e4e38712939305f400e46698aaa0a8c33445e18c2606f42f049a78ac6269c35349c7823e0464382439b877a0a3c0be839a933f267c35d49c591960a54146820893870ef40ca499b933619322a4c1b70a911c4e3e187ad0e25270630781bd0bb517660dd81b90bb126fe471847e90ab215448745118a22247a4dec5b5054a14d24ddc66d054a15824c9c0f513250ce6177833893730f2c1e686b892f703d44bd49b792220fca275c1bb09d6243a4dac69d058e1a0a414c3cd058e20a2489c91305f926ce20183fa9363100c4834925874a24924d7c3490682171a264c3770991215642a896886770bbc19d497381e625ca4d6c19f0791133e1e684ce892312440c049ab8306114e43084529353041418849a7854219ba22ac35908a92696146839a84bb08dc0f1825c8dab0f2c1e686d49347268c1a583430b8d268e34083450b7507ce009801b03e526861d283a30be9267e354829f0ce126760b983a50311266e322829f0c79182e1d083a50746182a414c4ff097620a2499c39f069a24ca4ccc0ef02fd265e0778968932b125c24781c6932725f423f491386f2244a4c8c921078d1b0616682c90d81263e02880b4924f0e94493468d859a0b3c346498d8d42170449b858e93171a7c163868493130d0c1a0867c91930d44464498785920b3434a442388460f0a4c2c3a3110514160dd850488cb0b34232482d868220b448144cf899e240a40dc4791035260e1ad83a707e124960b9892492eb0b544ba482f85da0e8c417498188ee1344050497f82e60eac1c0497d89de21840bf837f105d25ee079856a92f3025c2ad497787960d14232494b929620724bac27f05d525ce0b9897192e211dc0bf497185de134417e496f879a220a4b6c173108d25ae07a896982e605fa494c92907b5136e25a84db12cf0bc41ad833892cb0c2419681f292c70b34167867a92c300f403b495f859e19024aec34108c9256e0ae814492b30e8c1e1495781e602824aac0f30b29254e0ee823e89d713ac28a49518682125a005c00b0bdd253e079894d879a0bbc1a084cf05f9252e0b9887291770d941fb48b1927222ec458494987a60ed41cd4945928a121204ec1b30139100620188be875b10041d6409b8032026a1cec39d08160faa4a3c15d038d22ae1a088aa921f0ea40dd83f285270ee414948fd879a0bc41d1810b11f9212e0dc847f1096143a288c90f0a210e561ca838b0525251627883c4928721cc1e34941879611923bdc77b0dd524fe238817e924324842774865851e0e6a368c6d105b21b2a3c1c01502011e061028864813b0e7404e40e3916e038c43d47798ef21e0c1f78780921f13c423f48c982da105a424c4b31092213a232c497110d0eb61d683fa80e302144874029805201c2162c2c511910fd60dd83f4862f01fc23240e1862e038249ec40b11c124ee019805e88ab100422a493980ce01a445b493781e20d24050493581ae0452432c3b505160a4a020c041013d1d4e3a987a0893f0b24432441788220dc21c2c3190411026e00a809a81c30e2c1c28391072a0384089402b8432093c0158267039e127c485423180ce023420b405d807208c402e493388060faa1c6c38d07320662498c08901490da612c8368925f0d144594071826201c216dc2db0987130c228492d89f20f1a495c127103124a623c818286030d2407a818311e60c02493c863109d24961e0838109d9248e177834105f9000e0ab8002924321840c141fb873e07ea0f0c25b03c1247e1d083f0923b0f1c27b84c710cd246e1e38345110121ce43984ee923303cc43d447388e60f1a48bc34f047d24561aa83ea8a0b05cc28247158232046c38a491391e605fa37bc11d01661d9224dc6f7015e1ba20f4c49b03d1244624a85148f5b047408d87ac921f10c4251821503fe001c02a490d90b60712485c1cf041e07fa1f3c3e7095d24260ed823c920f0edc1fb4905856a02fa41ec0970ab9104e209883c92070bbc17d4407876e101a3e0c1bb03890fe63e087cf066e1f5a1d9c3b307f1234e46982e29203125c27783c691ff0e9444148fd89de0f0a47dc18111f311e427c83c091ef0d641fb48f585fa23ce268847691e305cc04b818091270ee444948ef837a139206ec0dd10f5238e47184ee91db00840294407880e0fea475c40911c123a625a84d105f522f645e833a91cf0f4424b48e5891e0712471c86110f51d4e3c280c10ea5109e21384f890bb0e940bc81b710b923861d783c891bf0ebc20683c891bb037c089403f807e01e2073c5910b0e07942c140e581ca039c1cd48db81ae044a450c1d91141236616988c28ef71df410d877a905b20b41e148d78496092439e48d58e8a02c439648d3898e1402468c089011a1cba20cc04908311246424849081430bb417e409d881a0faa008c0a100220272467c1dd041107ee1a683ea83e307c400a81fa919b)) (q (ReplayFast.packedGroup 6 0x91615a82450f210b760db80bd09ce130c16e40c3818621f2294c0970ac513760db88c08983025c2b244b582ba050a253c20d01a1129635083410d49124e2ae83410ac111ae324835b0c950b6e4a280fc84e709cc16d4461861a0f12228c0970a85113e196863a888b17cc1a085f687cf0d0432543c987d2230a17ec3a705f9031616680c4809b099c02643b1869e228a0d7c07f035d0e660b68398872f02bc498437986a20de21bfc35102950dee1a0897086f306cc3d642db85b624c2088c1110aa6085c109820f0e4504460888379043a086439343799016087c3904111822220321afc40f12e907d60ec81f486370a8c48e40d986a205b406c87ac86230e7c48a430d91161c4a088c1111021055e0d9841102ad028607a80a0861702f436742fd85e20d6c188413580de0b3c2358134802f005c020419f8762067c20483c88313216c0c4412388ce048a17dc0f3096a0f6c268847906fe0bf214cc4950e2509f647183c4846319342a5820d833e238206cc0ff02020d4406c4207874621d2101c0970abd08061138282839b12cc1bd82fa83230d1c1a186d2807700ec03b406181e606440c14037806e01820adc34f081e20aa0acc15902b60e8c1d986be82b3056c0ac83fc832323cc17f4187851a081c14c415982b2056e1d083a30d921b3419183a10d8e0e842d1834106f203cc4b8415986c20e8c34c40ad815a05643ad80b30df1056605880af0dd5055e0b681cc8223154c10d8728821b05cc3cc40e586aa0c22069c39707160642053c26906bd021e29b853f037606f42a04057804e086c1f3401f843e0b8413e8056801b0764306400585c2275a001c0030e86021c0018743001a0014399801f0dc61cb439788d10e76019c0ab818711aa1112006c0850019013610688268007003439d872d11aa00143998003023a0132001c0050e66000c041804c80d30394095402581060092006c01f0dc5001600f800480130c7c08940058e5a1b8c46a873b0e8e1cbc00481130222225418581850e92227c22784c10009002639d872f00121b5c06b80df0e621cd40d58529019603242be8577059a031c231846107b6124c0978569128e050a004c01f0dc62354371800911b6237408b873101a61cd40c2811f0e9201a40aa87370e5a0dbc3a18087010a234422240098e5a0c6c3a4831f0e7e09c437180090222035c3988739001a0c9c0d2400d8dc61ce408f81cb0e6d002639f8749061606140538451094e0804101804f00120034222815b0e75034e398811f01a5007e0ac873f021a1d24069801f0e590566115872a81a70d9c39b408784d21d1a026c36f0e6d007e0ac8733029e01341c4873d039e1ce405c8891106e018c398801f0466034c3a18267010e08c43974159821a1d2418d8113002619a2086c72d0e4a0e2439e82710e8a242c25284dd112e018c02d8731002627543998159061a034c08681870e75015e04280568e57018c392c0b90e7119a641b87388073089401c460d84460e122a9c5530e4a08544074553841a08443954549934e19a4152829f0ab514fe29b85490aa514de29b853e8bb3176430649dd938206e40dd85d293b70bb418949d784d2210246bc0970a691e3e46b87888e831d043c7824d0e851d0612782490e810f9e04283e713ad027e021809e93b300ec04f49d7849209ea4eac3290225210604288408a7300340ff45378a6e14e2414c5fb0c5a06dc32740398072017a1fac3431051014e02983f4892305d42484995859a0f444ca446f88de0752490c0f3124211fa4e9c3cd06860b3c24b4973868225ca4dbc2cd0c8922761e9889c8c5f0b24166862e8ca30b34164865082ef06e44db8712812b05dc04a818088bf0b3424b443b8372117c389431788760c5a489c3471225028e04480a28a0f0e94431896883ef141c0fb437f86fe05fa44dc89b00a91eee43784b685130d243dd400f83a60a2400749bb84ae229a4d6c2ed11d125de0428976899f0d0426748c1874a23024d4c5c901ea1aba1c3c29f0d410e0e1c18387052d0eee1dd819892b703cc4df4819875626a20e1c1b71032070c092895a8f7703d448947018e02085c3dd499381e6244a22cc4590039109e0de83a51326109c23f4993820a26ea48fc3a10692264a488c2d9123d06b60de81790359228e13f88a289930eac08289ac87e30b6441084bb09920fc2029c9110f810096012805292fb009402a4053823e014a44dc43109720a9a0d7c02100a906360bc81ae81c3038446d830880970124025818c87330d4444d436b831a0e64024836a922725f41ba891292fb25f41e1427b84ca09ea1ccc0a503190e3e1cc838f052d144e26c851293a30b2424b418b8752062a4e6c1d10062106a135c26f1215075613581d503fd117e4e6848e8187117c06149cf836e27224e6c483139305d40d749bb82f206221c0c3d102ea0e024d6c179036e06224d2c399053124ce190811280e3099c038433986820ce219dc3410675240e1e9893281030d044814029810200a237bc2d11185102e1d8840b135900160ad8004888b0124222426182361bda12fc26107ca097a4bbc21b004e015224fc49f08be21f2460c8c1078525960ba8799812e23ea248c4910e251c6e336829f0d4902b63bf871b015a1e6222cc9c7139102a605484588a6f06e429b463b8c7617e2306c60d0cbd) (q (ReplayFast.packedGroup 6 0x36e0a480db020103c6078882e858b05cc10342bb859a220a15cc4cb09aa0cea127c2b9049e092c124874c849f1fec127874e85731d443ff824d0ff90ade1ac881885670d5c04e429d81d20de2139c0f305da05cc4bf893e84c7185433581750b0603cc1bd866c848b0f441e6861683eb0d3c131410d874a04320efc09710fd046e3b886e902361d920dec7a90f8a047c38541b18dea046437941ab8686220a0d1c11f0e1d064e26c8818831b0cdc3f6418990ca11620c0c091008105e614583af052d050612d88a6820300f408040fd903a208c48740c3889a051a033c0f313022462029c18100ce0f2402983e10d3a18ac05e843b117e1aea029c05303660f840bc80c30a8615e410685d3065618944b9862881bf06240e240c387c206cc1e480530302030c0a0898702f202f406f80fd041a0cac24940fd817a03f4195844482f302ac0684141818605040c083c90c421a6419786670b1a0f840718559041a05e42f740c38792014c0a0898703021a5431183e1017a1a8c06180970ab608342f889cf090a163c23e84c883030f240d9864300ce06040d9864c830306cc1e78053079219442bf832b0c8e0f9c17d4179836e24342644143865620f20a0c1b300ce0c9c0a086130792195c05e80530cb21b041d9865f028606cc30983d11172140427f84bf07e20b1419b865c828719741a083230cb5050603383c9064e18ac0c9843b07661aea07ec1b70902273a071c09710fa114c06ac2a1131d02fe30f83430c7101b614281fd0539019e0718053079206cc036865101aa05d41e88067077e0f8432286430bb602f41de814113360c9432483a3078613bc241848d13a206c405f80fd0571050606a806d00a60f240d986510c8a190c0a0814300ce176c1de83e1017a03f415c848d10bd050e1bb81b3017a05d41e882b30c9622b40d8833511a505060d9806d00ce176c1de80d50792190c05e80530c8a19441f08141098a03f41714141891a0adc07ec2d907f6193a071c1b300da191c1f389930afd01b606a80530792261c036814101c6037c05e869713261632071c06700da111403680e30b220d042ca40e38792035403680e30d2e0d0434d40e3877a0f2402983e1017a10ec07180f3117e1ac2071c87b08f213e407183770785038e43d847110ee12ec05e80e3130e0aec19a83fb01f905061e886a10b1e129417d406d865a01b207ec6b90d3602f407e406d82860f2406a806707c2118403685ef02ee1a7a036c14301aa05e405e8175078e250c27784f901d211742418495018a06c40e3806d028105e606a8053079205e405e869482f30354029814305b6019c1f085f10d5205de1de83fa8287035402983c902861a5405e817709c2272424284f10b1e03cc1e186a107460c8c351417780a6035403383bf0c760ef40dc899f07c20fea0a1c067077e014c31d83bd079203541f0829f0cce02f421d83fb133d037e1e8899501ba0f6c45c815d01d2118c092814300da031206ac0d500ce174c0bb83c90c420f3c02986230c5e0f8448080df103e13dc26388cd120e18b20bbc359079218841e780530c46019c2e983bd01aa18bc1f0890102ee037e30a832d01bd05de40f84ed104224441fd862c81ab014c400857901aa264c196862481ab035406fc625068218a206ac053065a2002033c3a50786019c1f081b30c1e13d427c84d9092a1f0431683b507ee0d641d986270c5215e4178881880cf014c1e481b309ba19441e883a5077e019c4cd83c309de192c24b8341065a191a033c3c9036613741f083a5078213bc2418067017a190a033c4df117e193a029c3c905be019c06f80d5035606dc0bc818100a606041f088bf036e068c277885680a72394241818d074a02f404b817700a609cc42e418187c222fc35d8193087505e606a8067035606dc0bc83e1117e037c1e481bd030211c443b818d09220c2a0dec92701a906ae03383e1117e037c06a862d0c5606ec46040d581aa019c1e485d307c222fc2fd85ef017a10ea0d1c483031a02f434f40df83660fa41f183dd07c2032c06f4199864607d20c9c0bd0d39050609284b481ab0f841ee83e307d206cc06a820d01bf0bac1c780df0529035606a81b30273032c0d440d5871e064a033c3e907c60f741f082eb00ce0ebc06a40678366019c1f483e105d61934140863d054a032c2a540df875e24f40ef822704120c7c1dd81a281ab0a541c7822703be0c9c10440bf866a192a033c0cb00cd02a602283070a05028e422809e80ff01fc476408d812e1562043c0970a95019e00882dd079206cc1f483e307ba0f8417580a901be019c043879b0ea60124046814710d204e40a089bb063a201c3f387b5100a03544e6408787ba0f8c0d982dd07c20fa417583c90152037c41c838f052a00441f68087030a0ef40cc8865017e028c40b879301821d54434813910261fa419b888481470f241f787950f3a030404480a30eae1124434813908ae20543f581ab1209037e41c838f052a0fb43d187a107de021c3d283bd0332219405fc32105020822054c0110152025c3b040a9871e0a5400880a9017a025c3c28793037206f40d583ef0bba1dd43ca83bd0332037c49940a9812e1e143ae8245011a184405f81bb01510916122879285bb0b7c1e481b307c222fc14a8565012e004432787610f0a1d743c982dd0c6e) (ReplayFast.packedGroup 6 0xd0c0aa83ed0b26163c1788277067a08e42c643ed82da04540d143e1820a1ad21efc16d0346161a1e9c16d034616521b5c32313420dac16783c109de268c27883d286d7161c1b585ba87a712cc4738387879a18a21b5c3a511f2265a19cc3c309de21844cb899907f60df4441431790c6265a03fc31700fd09de2078276866f0f8433842bf85a20afa192c7c90f610c7e1b2811080df162c037856e85730ae44914127824e23dc2244079807a01e2177c3d300d10b964d0888285970b242c642a3854619ba15ec8ff0be509c633583870d5d07fe13881fe85470a8c35742b785921a72156c9dd10510a8e0f2868284ef0f5418f41cd869a0c22086c10d07f106360e6818c84bb1d043c7878682331b9408c86e684370d3417b8308842b1f4c058879684231c241078706839b0734386821d0fb9073610f82190e0d068e0d187150e0604743d741a38f8e068c3d541c58e061efc10a87bc831b1c3c3ef821b0fc504360c6811d021906363f2818d0fdd06fe38787df04221f820a8c2cf0b75031e26681030102097419c4095876e26ca007c54b05461912005c00f001617da014c2bd0516025200fc269003d002e00580cb0052003c1fb40c5859217f204cc87b0ba901f64c985708053003c2f881cd001e0f341df802900fa2404441863b064a268203ec00f068a16a2014c1cd001e0efc227800f037e07342ed83c709f2125427b84c709de117409682470a36147419681c510ce178c17281c702a209a413b807d087e110421c8029013210dc06288d9018e17ba0e6c00f079a17cc1a081de837f003c1fd81cd079a003c2f28343001e220c1d183230be9031e05e88cd037d00a61e384ef08ba264401480c6839b003c1fd800f039a0f342f981df85f615c20e6c341068617aa025c3c309de13c426681cc805b0a2c1da8296801f00b400783a5078613e424a81c5036e18a2016c64b001f00b400783a5078613e424a804b038a1f04414404b874a0f0c27a84d9064623040db88a90c4e012c2bc400f8016032c016800f03bd0a4e074850683bf0e941e184f9092a0f3447f83410f82075e20086b0801f003c1f6419391de0ccc0d6402d805a064c0eb832d06be0efc4cd89b7079a246c2d84193805a0d7c0eb83a50526064c32783c309da2084321864503be24420c9c323055a0e94324857f07860bc40c942ad86b222a2149c1d700a600b41698903074a0f0c27688210c9e077c4e083f283bf193c191846a83af00b41af89b7079a0e9444183410c8d03f6178835b103100b60eb802d074a0f0c276847b09de218443c89d30d0a03f42c34193832613d20ebc95f079a0e9444183430c8102564a98292805b0f341d2800b01560f0c27784f509da218426c8963012a23fc1a1802c812b025400786a0812b0f344c488ff001e0b2a025c2f1056d00b6283884f005a0c8c0b9847b079a148c2c3867f0096025407582f112fe0c4c0eb836a81fb06ec07e41c38b96265c2cc410d8e321c7419b8710816b021402a404b8cfe04142c34031879a1012005c00b0bee002c05a85608017002c025853a8017012c01882a50bb610ec2f1800b06820cb42f9400b821a0f7c43c828b0bf6224c00585f4821b250443c85fa801711fc276882109de040c1ad89671306139411b82ad057a002a025c3a5009602d408683c309de14d4241892b0a85043605a854a82170e944b7404b816a152c1d283c309f21254277848310c2141c42780e9001e20f41aa80530386150a007c3a5078613bc430884f0a0e00b4276847b02e6012c08183cd06820bbc45a882d01da23fc08580950592003a05ac3a502e6077a018c031021a14f42ba80b50bbd0436018810d0aa214bc1d283c109da11ec27788610a8e06dc07e42b190c20abe0798968806300c4157853a816b0f1c27c849509ee10942778861038e025c05a8182855f0abc1e384f9092a13dc21280310ae2071c04b8991016b047c05a42af8062025c23985d081fb0e944b4842302322672018c03101a20abc1d283c109ea13642778861109e0c8c158820305e2206407e835911e20ff42b242b190c223c429642af874a0f042778861010e213a094c367115100c61d283c109de2184018883d109d00c6018812882ab0b344804031874a0f0427784cd12460204081834109da11ec2418861079a22cc4b5803082530e941e084ef10c213340aa812912450556478854e825303cc42780970a5500c601888b505de0f341d28173109e03b4492804b03a6022c20e841b08d2108415782b1067222ac4e78155025110161a2845e83eb09fc0fa4177880a05da224c3cd1179007e042801e81bb0f4406e44458b9216d414f85c087c30a942b243df859217ba09ec3df07c2051207ec35b01f901e609e807887cf0b3c1f3443b8be20a8c29d43b387960eca1fdc2cd059e17a21fbc2cd0be10fd616782cd0b110fc64d785c3068a1ab21f7c2cf0bc90fb616686a086970d2c2d983430b6d0d2e1a2834b0cc50f9e164868687c711c423d8846866b0cd40a2428f851e232a1eec35508250f26167858687670f342d3433b85920b3c344433592c20522190c3430472136a18fc2d107d50c2e46e88db02890b8e167867c8583272c2ce40d983660362148c0bd07e908fe148823f058104d61a5813485970b2c33e42dd87960f3436942db859e1982080c1250731)))) (q (q (ReplayFast.packedGroup 6 0x5c128803a802f010438280010466005a020c0410e9502961b783650f861f5c0a984a0808301043e580170002089c3e681cf041600ac0d7842b10de0d940ff87d6813f1f3c0008017041600ac3cb82270f9a0754026c4a3063a0552020c001045a005a000c0410f961f4400b87970002099c11187cc8003013400087cc80e3092c3a5404d80821f2c111801680031f4c3e88017041600ac000804d085600d405a8704809b21bc22380a480831e7c3e88797002e00ac0a38041063a1f34218897704561c12020c0c30099009e0b983e3109d005e03887cb0fa620ec382821d04c6024c47587d30dbe027c0138445002e0e4c3d381330e95009e19f80710fa623ac013899b02161f4c47580930dba03a40c1847108f601040c0808f02fa20e44a4863b12da267a013c0710f961f4c41d8705043a009c015816d0f86020c3cb8055085614243cf409f81ee21444248171138618ea038c071013d07160d789d90e9501c60e287cd005621143cb879f028e0c743e981a9086200ac10b8071035e1f4412b874a838b010c36e86e109f6027c047883305e60ee20d4c83b0e09057e4bb824903a207a421641318f760aa203fc7a700561c141b787c30df604c403f4155828e1e7a015c15f00561f441198154805700ac055886b02bd00ae0af802b0f9602ac02e402b8056057e10a8704805700ac3a541558156018a015c0ab00c608ac3e9802b0f99053613487d4818303043cf411184ca1f3a07bc2c31186261a05cc0970aa9029e04b852c80df0a6c1f540658656098a00fc32d06460b1c1a58880802b007c001835f002a012c032835f002a000c0258443063e0c6402dc87906c5007e00a8155081e0bac001801506be19843368343012a0b0c4a08670802b000c20782eb07d20f941af8359002a03a400f844300b60cac1b380ff066a049433582b90cd9016e02d8065860e07c202dc05b063d007e20782eb05a21a7400f80cb0a51007e24f862a802b005403286af06be000c00a80650cde0a8c0f8801f0b2e03cc3d987b70f720cc40d48213043e0c6405c86fe803f033c008852900c61d9c3c687890f161bb407980f7003d01960018263081e000c02d835f03e2044403180b911c1016e1c283af051a0a5a00ac32b06be103c191800305d60fa41f283670cde00544538833071205342cb81c501de172200ac40f05d60f94001830905ea0e141ca400381960d7c20782eb05c609bc008804b05a20fa41f2801500060d9c19a832f065208ac46e80cd035202b41624003881e0bac168835f05c609bc00a884306ce01ec196801100960b7c197822b0a5226a4001825d0eca1db43b786e50ed61d9c032806f0a4a16f404180b302be029c2554015865a004402583e907ca0cbc11a8529114a016c1b38015029a08f44d4875f04ba1dbc3b582b50d1509be1af840f05d60b4448488a700220b8c025820b07d20f9416f8367065a0534197805d001a14a44d487690eca1db43b786e50ed609bc04184e903a90b8e1b3840f05d60fa41f2835f065a03fc438833485af004422584c10efd0b3e1ed881b110507160e28701043e084c37f4135826a18fa163c3c308fe0e8c33b42c58df614c2148c1b3066909c616382c4818f09fc20782d5069e031c1b84261873e09c2059c26504921222052c539014902c6059826101621d62138c3531055058e3e6826f0fa904d62dc81630269097e1aa82f701f20c2211cc93b04bd07be1ea82d3056505f61de817c83db0f2c1e786c6832b07b40f789c682fb05f40ca41e583ca190200dc01b0f0501f603e800a818f0d64063407d84720d041e680cd00fa0e9415d89730b1d01f611c834100f908e62fb89550a0d031616680c4840b0f2c1e785a2809708e4025811505c60efc16786ad079a2404441827107461aac1028294847308e4005804b022a0b8c167817705210b3e025811505ad0a464a086b082a3014c0da404b809605444c9858682a30d04340404b859e0d1c4c982f9009607cc0a88579110626141bb85950b261e04148858c85f30b3c1a38993068e25042cc404b80960dd41b988e883e70be40f942c5879a0c8211cc401062e0b142cc82390d090c5e16281150d610b161628339062e25044c983f4862f0ce41a3831686730b1408a868d12820b5e4c486ac858b0b1416b83178c36256c2c342d7858a0d1c4c983c912810b160678115107a12f43124239868e264a0f9c1e504c506f607982c4822b0c8c08a40e58ff2014c41c80e5114e0dfa0a8c3d1070d0456196811503e600b408988a102a106ae450829482a30ef44d28196822b0d34085c839061100b619189a1005a0fbc2f285f7079a06aa016c34d00160e7c0a8802d0586258c081c29b082500b618b810b062e002c0a88379065a22940b681b302060c8c3fc8115069a0e7c1df86fb034e00b44a081bd0d0900b641f80cf005a0b5a0dec323069a0e7c35a86b9133e041413b869f048208e40de4317864626841e184ef062e161c4e98594862f0c8c005815106f20cb4452816d02061fe408a83bf0df6069c18b83430cc20a7c066867a862f033c38d41518646268419c83c9062e054219cc9a30672042e085859486730cb41918103134626841df8155067211120aac0cd0015040e005836b073204941bc88a503660c8c4d083c109de040c3fc8115069a0e7c1e983df079a) (q (ReplayFast.packedGroup 6 0x5041bc40238d8a03cc2d0401f86b603f4289890e802b17d42c989970b8900361a6839f081e0034183801505aa07d427e806e802b00541958139002a0d34191800d060e007c17380e112c20b4419684430656032c0088241049e02b40c7800b0aad0056207801f05ce0d3400a8371001a0cb422183070656033c46481cb002222a416b80230cde14a43bd402385860cdc2f089bc803f03341cf834d003e008c14d882480470e7c00f834d0536014c174401f801a0d34012801f01f204ac0298334803f0d341cf801f036a227200fc40f069a00941b8800d065a110c183832b01d214341c2831f048a0cb400f8022804b0034207829b03f604ec0da401f85b6007a006c32b001a033c1a6840f004a00ac175835f07d21fe401688390612229c0a5402d869a05bc1b8402b802a009601283b5081e22ea012c00d04fe0454191802505ce09fc11f82be804b0a0413f86bb0d6e033c35986d50c9a0d6c4da8025138a13ac2f6402586b60e9c1a18271085206e431a400d804a223c015802502de014c1cf840f069a0cb4031829b07d6003400880ad0ac500ae196802d004a01740e4802b069a0e7c207829b07d6098400680a30a5219bc3bf877d043e1baa016c025039200ac1cf834d04ee05b4191840f061203841c8838b05ea0d9c069826107fe090c03d802d002214a412e87790d250096066802480570e7c1a6840f05ce01ba012c40f069a00941b8839f0536054417440258646016a011c585048a04d43324021873e0f7200cc2d50739005e00c80170d4100662c780f301ee253435240178656005c35380190be20e941e184f509b203dc35489410d4a008435180fd0b1d005e35380190be20e9400b85c100460cfc01286a1073e188c0158507078603a4277848309ba191441f82d30d2a02f408088b68057009435080190be21a9c1498114804b1a9c03e80198c46006432286a50d4e03dc01586a91282212c1998024805700ac4d840238d4a0f3435380f711060e8c3518323004500ae00c86450d4a0f3435380f706b20094354802b11060e8c1b086a2805705d401286a9076e1a9400b85c1094a0d0c1cf867b06461a8c1d188fd07860a1427782ef10c2014c094887b01d22262012c1b909c9008e35089930b1d006631186a7080e1aa400c847e80430c8c252401989de218400b85c110fa055c0cd8978802f188c09680170b1e05d44cc847709a20c9c195898d0d45005e35382890d420c8c35183a3078613bc43089cb0b1d003616a804a800f16641f085fa800b11440c140018002091c00687cb052a001c11087d1000a00843e74001805600643828007041600043b98023052a00343e582210fa2021402a84350962001413d87ce801b001c10580010ee600643828023052a00143e7802b02be089c3e8400780321c1400387cb001a08743e9400d8032000401580bb0aa9001e00b87d1000a1f3c14a800d0fae09b400c87050fa6087c3ea82e1000d005e00c8025002e0a0a012c29513761d2c12380a900fe006614a8039052a08ac3e580050f9e00643e882490fa6086411c8660803308bc3cb87cb052a08a422187a7003200043b98089009200143e781d1005e01ac126802503d600cc20e841f01e60292019c0050f9e074412680010ee600bc01280ed03d5009600087730112012400287cf03a200bc035849d0932107c20a80eb0149001e00287cf00021dcc0158023010a001c02a87cb086a12c413c82470043092c453874a803324ec3a5400580421d2c00280330faa1f4c015807704a2094c3e887cb04320b8415380010ee612dc22383970f2d00163ea80210e961f4c11b8705000a009404187d10f86094400c80790f9a085c01589bb00961f2c098826a804b1c14042800480430004060877280331b74113825110860774141891704ee014c03d40058fa61f3c00087730e0a008c0158019000a1f4200cc0010ee61c14011802b00320084141820b00aa10ac437822d0fa61f2c13582010f990086000877304a203043a540198e0a005c16f87d300021dcc011802b0f96087444d40178e0a005c3d3802b06de09fc1b287c30df61f5c0418153004a10cc20f84a102d21d2c096803e802f08b4183827f03e1001e4bb843d016500063cb80070f9a1b7437080170032023c04880010fa2089c18a4001806a1c143cf80010f9600ac2858976802f00043e587d3002e082c10e81a8802f1e7c0158147063a10c401d802b0389001e0fe879702c61f4c00087cb041e00ac0268826800300043e880070f9a1f4c1178705042e00043e8822f0e0a26ec3a5802b035e10ac22381550f2d000600387cd0fa600ac1098001095e10bc01087cf002e1d2c0d7803b806a1c1200bc2530075000600387cd00821f4c10982670086000416f802b006a1c14042801704f21d2c12381af03f210c425c830700960aaa020c7d30426099c0ed809b0f9e00842578041016e1c12020c00105be021400b807104f100863e9821308dd001e00380410e09001e00080070fa209fc41a80430331001e003874b00421f4c00082df0056053442040078fa600ac1c9803b1376094c12387d10f9e09940208705010a087c00b84af095a10bc254897d00aa01643d3800710da04dc11d800d02190106021822500bd005e4dd87d100761f4c00082df010a087c1238253022209e2000c09f0002) (ReplayFast.packedGroup 6 0xc0c07c80fb073e010c0b88188808721cc0144037865618ac191832b0d660004012801f01d221ec23b847109b200dc32e82f100860e9c1ad8381008f01b41874043812a197a01bc32b003e03a443d8861091e100438986ba80030cac012801f064624d40d2800b0001007e00f83230356086a00fc01f00a60dfa00fc0e500e600dc0e688c5051e007a01bc05301ca096c00f819505360c8c0fd836d027a23740cb401f81ca0a6c1cf801f00a60da200fc32b0802009400585d9065a24ec072829b06460d541cf801f022e0db409f81e107d609540d287f50fee0c943f980570e2d007e191811706561004012800b0bb20c8c359800d065a04b40058037133e18ec4cd8597003e1ada01bc71f03461fc43ec8809008e160c2d2814f010609d4024400180021acc2cb81050bf100962088355073e06cc14d83eb008605b401b8417004a097c44a804f871a232a01bc04f04be04ac01b404f860e26ec1bc40438656055c06481a6806f05b41aa829108020c8c1aa81b302da05241cf829b06d20d8c20b401b882206cc1aa839f0732012c1bc829b07d6096c12f812a801f15fc00786470656006c005864c8037025401b864d0c9e006c07489bf0c1d006e00d80170c9e010c16c8643006e1934027864711b20452027c06b0c9e192c01b864d0796006c07b864912b225442774043806e1934327806b08d6144201bc57f0656191c007c0f300d6192400785db00fa193401b896908e211ec2bf83ab055a213201bc06b0c92017c2bf400f806e1934204801b001e08c201bc02909de218443d860e803715fc006864701e6006c32680370bb600a427784cd001a191c491864a806f006c326800d0c8e01ac0de86488037017400686470afe01ac037801b081619242ed810501e604b4176852100be00dc158864f009e119c26b81211032054c1ae804280370cbc031854b0afe18f4028800d0c8e01ac32482ed01e601d400d8071041e021c0304071801a1bfc27180870ddd006e00688cf0412006c0ec807080eb003438184e3010e1bc2038c3b100e101be00686470b6203d4037864d00d619242bf893709a611e44cb81830bb6102c043407183ca1bf2037c6470b620d24035864901e215fa035c3230c8e01bc30783270c9a00a4277886100d621ea037c3230c8e01f4193864c80d703cc2bf405f85da0ac426b845510310176197863c801f183c0ba80ab00be1934007805d065219241d1808711f501762bf805d002d017e2bf860f002e0cbc02ec0e30c79008616a829b0041016601484ef092e25044014055853e005a014c05506be017c035805908fe017402a802913161a1435c81f3099d01ae02c8055001a11fc358405f8652017602c805b87860e8c23f86b480b305dc02ac095078e0f0c1d1847f077e267c19486b4809b0b3c1b9837d10e900b60168418809300b42364043805a05aa020c4d112ad00e623883d70085000e34f80390082098c19786cb0d8a168400186c1129d010619680650ce500fe1a2812680070a0400183fc807300fc13180410c620ca431983a3007200ea022c0f30b0101060ba86970b1a0ca407982070d3100fe1968666807b25a404c403b878613bc430887b0c4100e6079857a806f041415880f3024500b601b802d0592149a016c8af08b621dc01640378a3e22c437b8016805b24e428f402b81b6051200cc9bf0c39004601b832b11be068401c819d0022029c01583270b2615c42c8884f08ee11c426880190ad60d24050401991be06742b885910b260bb428c8517075e068429681c1025a014c0f783570b1a0f3c4bf804303a60a1c0838109065e160c0f3816d0536107400c841f005a059c3bb402b91be068401c80110a5a029c01d86db0f161644180856b00a60d5c00c802d005500ee46f81a10072067405381e305360c9c2c985710b22213c176830108ee15ac26882b305fe096c14e403986560cbc46f81a1033a004405383c90ae2161c2c881f101ce0d1c36c8848806f0c9c19788df0342067401f8055007200dc01e8045040602e401d810500920102022c307008a036407f403d807200f4026830703ed013646f8039009a068401b8055033a080c05c803b020a0a6c0c6803d12c201d412c809c807301640b680388077025c29d403980b2014c20688df0342016c43580550126067401d853b053600e426b82b1107a0d5441c831102820c2201cc8df0342024c101819d00b621ac02a803b0a760eac08288df0342080c46f81a106560a5401c883c80b3237c0d0805b10d60154049819d00ba235c01d805880bb072c46f405b91be072c1bc80550126237c0d0819d00b6018c01d405b91ae016602c8477132e14ea02cc4d1040624dc0a14055833a045a01fc19d022e00fc14a404d860a0d4407f403f91be0684008806311be072c01f804984120cac00d403b8076068a021c3ab091625fc189828510a501060df8211043a085c3ed403b807e02c401d80af036100fe08d8119023e04743b1403b8162126a01cc1fd13b500d617682af01e623d2002c035068200142a2883d097900164438861006200e416f80d10a5a0efc01d80e9137e001201dc16d065a0e6403185491112068a01cc53311ae12f201ac3cd08c900ce29680f30a8605d41bd8560805f20c406e83db02ba03a4243850f028900b6150801680570cbc2c14025860e))) (q (ReplayFast.packedGroup 6 0xc1a88037000a0024025400581d2100400280098536009a002c47f09de133400983e7003a0132001c01708fe13bc2418013059a000c2f980210c49000e002800307aa0a2c004847f0026191c186862480130ef4029835102da00bc015400585b20c6c00480048043064c473401d802601b44df80be8037004c2c880210af2008c13e80e9003a0f1427c84ef0532003c2ca8031003615aa011c4010b310086039801d802e00340098590802b0cb400a401380fa00a4277802101d22184009891300390086009804a803b21ec30d4013802601f401484ef10c21334491887b0c51004e200807d005213bc26684f100260d5c07983b30b2a0d0404084b303c603dc165803703ea04fc0634013851225ec03e802909de218443d85ac801300fc010838f0536007400983bb00120a5200ec3bd030e271c01183bb021e007201fc03f0226013c010403f804205ec01f80d7032d00fe010817b019200fc029802909f212540258357032e0c2c0ae81c7001d00fe2008021007e0a242e5856b12b616b201fc02909de21842e18591007b272c312402180fa17cc03e803d0652008201ec59108021ac435584270c4900ee0bc800280570e0c0154037870609da017c38300d1009e1c1815a80470e0c41c839a802b0084191805f0042003402a8017000210044dc860b0782003407b82e5008613bc4308015004617dc01885a8804713d426c84ef10c2100408281c3132e0bf42e34021801600841f8840100fa0b740668050804301f402f80210046012c0748027053e141c3034027809603a4200807d004e252c3044027809603a403e83c509de218401b40238042017c00b838300aa100403e86b106ae06cc01380230005009e1e284f7098e2332011c3d505a6231a010c38300420d5c16a8102804301f4017401987960182001c023000621e434f40038046003401080030d8a00f4205805d064e1b0c1d5859d020a05cc031803e8007008c01f8003007a008400c85a108160eb42b9869f040a0b2c03040198032008434e4019807e000c01e802308160eb4193869f07960064300806106be0cea00cc023007a102c001803500ce1752001c0210032000c32b806b00320d0432a40038042000c02c803a80070cac0118003064e1b0c1a3835f0d11000e02d80030b3a0d042cf4003807a008c2058003008a1754013863080b70eb434f4045804600f4205835f008a01741a385e6808b0e9c0dc81750089009e0798026808b041406f403d8042000c2b18071000600ca010c401004200fc014869f061a1882010c023001a0082001c04500b600f4001809712421632035c32b0ca5017619585fe80b700f402f832f007a000c00c8657012e124431a4059801a008a01ec03d0d3a008c16f8159054a259431040458046003434b403d812e006400783ad0d3e1244310402380b21a7c01e80450046023424885428047005c011804500b21a7c04b849100b6017402f857b012e03cc4d580d480bb0cbc011405b812e124403b4059875a008a01ec04500460cac01e819f0bfe05cc195859d064e1b0c1d5810501be06dc03b403d80461024106803d10c2123c01183ad0d3e01143e0869f008a1c4c2ea403d80b200f4079857280b30abc2c640458032011402c854c808b0064011832b0ca60eb434f83cb0ca219541a08097008a24a202cc01900460cac32983ad0d3e0f2c328865506820f6c23c8409041a160415785dc8047008c01fc019001d008e3108175004621ec23c84f9007e00a4010832d00b900fe01186c1007e037401dc0750d89008e01d8023007f1b0419186b300b21a7c20186cb05e20ed401f80010b9d016614c81b9074e14541f9885906b61b4201dc03b0646100402d830d0d3d00ee0108029061a025434f4021803201ac03e85fe803301e400b801900221a7403784010d3e003403f802909de218448f82c10c610066008869d08021a7c010803b009603a448980188043008402c80110d3a100434f863100f612f201dc35f00b10086008869d00b2008402580e908021a7c1d0803a80ff17342d7895b0ad901e616f805980221a74200806f00f203dc02c407987b2004434e84010d3e0f2c34d895d068a1a5c01285be80ef0cac318407586821b2a037c06f00ea01f42ff807f0d7a100434f850708fe01e407484ef0732120c092807680ff01d4037807d0bfe249c03dc097019e159a03cc5cd08021a7c1d081ed0a0e11fc15d84ef025e120c03bc1ad0c6101d603780110c0a1b142d089730d9501be03780110d3901be200869f07420f2c012800d065a017c03a850708fe16fc077806f09dd01d606285fd0b56180c14f892e80e70a7c196805e80e30cac2b3406f8ada167c00680310b3501b60c8868f12461a42035c185001501260dc84f2805b05cc0dd80f308e9009e082850510aa01240c5802702c205941ae808b005901961d3810502e6018e0dd80de80c306ec279405f80ca098c00680f700c2017c1228063005213bc24b866d068a16d2031c0610bc60e941e184ef10c216d44cb858280c3098c0068675059a017c2dc858301de186406e83450cf1017e000826280bb0efc0bf850708f218ec496405787ae0132028c07d01ee0af2024c27307ae00d2021c56b068a165201bc87b1296175a017c04b01d2141c2f9401f8372014c0174001806e007c07480010536) (q (ReplayFast.packedGroup 4 0x1c15782ed007200d2005c00500160f2c0078595068201242bc400b800a003c16f802d00160004002800d8812129a005c94f0bed00261958000800b00440004003868e07cc4d64001800600240128015000203bc00240018802000c00e800d004a008c00d80010051001607b800101ba002a001c00f0006008400a80010802004c1e58497091e223400440038016100400d83510042000400f80128003000401380028003000400a8345000900ae0b983a901bd00760678011003900a6494802181ee1bdc010402786820012012c02500060024079802709a611e443d800a804f0094001800901e6248c002400380061aba011c0031351008600182b6803b000c294401b80061b5200ac0030b91004e00186ba8017000c31540098006165a002c6b70007001400a8002800b0024001802909de218400280f70036004c4e580ef00ae009401484ef01ee002a009c0030012009401484ef000a03dc20085c7079a002c0ba8323005213d426c85cb0b8a0e84178835b008e23f2005c013092d002620080030012006c000800b005213bc43080131396003c18685ca802716b41a2862880131004005802909de00244dc8496801303dc002c00d0007100400d800300261ac423f801309de218401e85c28007100400180130d61000e00986ad00a6) (ReplayFast.packedGroup 3 0x10592004a000c003000e002400580050002075c00785f303760c9c35581050055002e00080050812075c007820d107a1244312400780060004195859080070004005801710f2001c20580030022166426080f303060c9c23b80410d69000e000840b000a004c1e7800f001a0d7c00182fb068e124430d40038002161c19783270006164a006c0970065001e0068006802700ec000401190f20d0435c400d8016005c0028001001e00341a3835f0bca161c19380650cfd0036002800f079600640ef400b8002001400582df001a001e00083af08020c9c2fd85990d6a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14044 : (runProg 6 (evenMask 217) (s14044,get4 s14044 0) p14044).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h14 h26 h28 h30 h42 h64 h78 h79 h80 h84 h90 h93 h106 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u77 := (R u80 (R u79 (R u71 Z733 71) 79) 80)
  have u75 := (R u80 (R u79 (R u71 Z736 71) 79) 80)
  have u95 := (R u80 (R u79 (R u71 Z739 71) 79) 80)
  have u111 := (R u80 (R u79 (R u71 Z740 71) 79) 80)
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s14044 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z7763 u28 28) u108 108) u111 111),(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1790 u43 43),(R u126 Z3291 126),Z5483⟩,⟨(R u7 Z337 7),(R u120 Z2073 120),Z3589,(R (R (R Z5713 u42 42) u106 106) u117 117)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z2586 u52 52) u58 58),Z3874,Z6801⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R u57 Z2948 57) u58 58),(R Z5119 u84 84),(R (R Z7134 u28 28) u111 111)⟩⟩,⟨⟨(R u1 Z36 1),Z1845,Z3327,(R (R (R Z5543 u42 42) u93 93) u106 106)⟩,⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z2260,Z3645,(R (R Z5768 u42 42) u106 106)⟩,⟨(R (R Z992 u28 28) u52 52),Z2658,(R (R Z4429 u42 42) u106 106),Z6856⟩,⟨Z1439,(R u57 Z3019 57),(R Z5170 u84 84),(R (R (R Z7366 u77 77) u95 95) u108 108)⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1921 u69 69) u103 103) u117 117),Z3385,(R (R Z5598 u42 42) u106 106)⟩,⟨(R u14 Z657 14),(R (R Z2345 u77 77) u111 111),Z3756,Z5821⟩,⟨Z1119,(R u62 Z2777 62),(R Z4813 u93 93),Z6895⟩,⟨Z1606,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z5270 u42 42) u106 106),(R Z7568 u28 28)⟩⟩,⟨⟨(R (R Z191 u67 67) u84 84),Z1973,Z3456,(R (R Z5653 u42 42) u106 106)⟩,⟨(R u65 Z851 65),Z2459,Z3823,(R Z6412 u28 28)⟩,⟨Z1187,(R u120 Z2856 120),(R (R (R Z4864 u42 42) u106 106) u117 117),(R (R Z7064 u77 77) u108 108)⟩,⟨(R u65 Z1701 65),(R u126 Z3203 126),Z5441,(R Z7614 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z7787 u95 95) u108 108),(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R Z1814 u67 67) u103 103),(R u126 (R u120 Z3301 120) 126),Z5498⟩,⟨(R u1 Z389 1),(R (R Z2105 u42 42) u43 43),Z3610,Z5727⟩,⟨Z935,Z2611,Z3878,Z6811⟩,⟨(R Z1363 u28 28),(R u121 Z2954 121),(R Z5141 u84 84),Z7147⟩⟩,⟨⟨(R u1 Z41 1),Z1851,Z3341,(R (R (R (R Z5547 u42 42) u93 93) u106 106) u117 117)⟩,⟨(R (R Z519 u15 15) u43 43),(R (R Z2266 u42 42) u43 43),Z3663,(R (R Z5773 u42 42) u106 106)⟩,⟨Z1044,(R u120 (R u116 Z2698 116) 120),(R (R Z4754 u84 84) u93 93),(R Z6865 u108 108)⟩,⟨(R (R Z1446 u84 84) u90 90),(R u57 Z3031 57),(R (R Z5212 u42 42) u106 106),Z7495⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1925,Z3424,(R (R Z5612 u42 42) u106 106)⟩,⟨(R u80 (R u79 Z790 79) 80),(R u62 (R u14 Z2358 14) 62),Z3763,Z5831⟩,⟨Z1126,(R u62 Z2790 62),(R Z4825 u93 93),Z6900⟩,⟨(R u80 Z1646 80),(R Z3120 u108 108),(R (R Z5275 u42 42) u106 106),(R (R Z7588 u28 28) u95 95)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u7 Z1986 7),Z3524,(R (R Z5665 u42 42) u106 106)⟩,⟨Z864,(R u80 Z2500 80),Z3835,Z6737⟩,⟨(R Z1205 u56 56),(R u120 (R u116 Z2916 116) 120),(R (R Z5059 u84 84) u93 93),Z7088⟩,⟨(R Z1734 u42 42),(R u126 Z3209 126),Z5457,(R (R Z7682 u108 108) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7823 u108 108),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1822,(R u126 (R u120 Z3305 120) 126),(R Z5513 u93 93)⟩,⟨(R u65 Z422 65),(R u121 Z2126 121),Z3616,(R Z5749 u117 117)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z2635 u52 52),Z3883,(R Z6819 u28 28)⟩,⟨(R Z1389 u95 95),(R u121 Z2958 121),(R (R (R Z5151 u42 42) u84 84) u106 106),(R Z7159 u108 108)⟩⟩,⟨⟨(R u1 Z45 1),(R u116 Z1860 116),Z3355,(R Z5560 u93 93)⟩,⟨Z555,Z2302,Z3696,(R (R Z5778 u42 42) u106 106)⟩,⟨Z1088,(R u116 (R Z2716 u84 84) 116),(R Z4766 u84 84),Z6887⟩,⟨(R Z1472 u30 30),(R u121 Z3048 121),(R (R Z5237 u42 42) u106 106),(R (R Z7522 u28 28) u95 95)⟩⟩,⟨⟨Z161,Z1954,Z3430,Z5625⟩,⟨(R u80 (R (R Z810 u72 72) u78 78) 80),(R u126 Z2377 126),Z3780,(R Z5848 u117 117)⟩,⟨(R u7 Z1137 7),(R u126 (R u120 Z2813 120) 126),(R Z4834 u117 117),(R Z6996 u28 28)⟩,⟨(R u1 Z1666 1),(R u62 (R u57 Z3131 57) 62),(R Z5418 u93 93),(R Z7592 u28 28)⟩⟩,⟨⟨Z270,(R u7 Z1996 7),Z3563,(R (R Z5671 u42 42) u106 106)⟩,⟨Z877,(R u57 Z2518 57),Z3860,(R Z6744 u108 108)⟩,⟨Z1235,(R u120 Z2928 120),(R (R (R Z5092 u42 42) u84 84) u106 106),Z7096⟩,⟨(R Z1759 u106 106),(R Z3232 u64 64),(R (R Z5466 u42 42) u106 106),(R (R Z7701 u95 95) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1829,Z3322,(R Z5530 u93 93)⟩,⟨(R u26 (R u14 Z457 14) 26),(R (R u107 (R Z2239 u75 75) 107) u108 108),Z3632,(R (R Z5763 u42 42) u106 106)⟩,⟨Z971,(R u116 Z2645 116),(R (R (R Z4151 u42 42) u84 84) u106 106),(R Z6842 u28 28)⟩,⟨(R (R Z1393 u75 75) u95 95),(R u121 Z2963 121),(R (R (R Z5156 u42 42) u84 84) u106 106),(R (R (R Z7253 u28 28) u75 75) u108 108)⟩⟩,⟨⟨(R u65 Z65 65),Z1879,Z3373,(R (R Z5573 u93 93) u117 117)⟩,⟨(R u80 Z589 80),Z2319,Z3729,(R (R (R Z5785 u42 42) u106 106) u117 117)⟩,⟨Z1110,Z2740,Z4800,(R Z6891 u28 28)⟩,⟨Z1557,(R u121 (R u107 Z3058 107) 121),Z5256,(R Z7542 u108 108)⟩⟩,⟨⟨Z166,Z1965,Z3445,Z5636⟩,⟨(R u65 Z843 65),Z2404,Z3789,Z6139⟩,⟨(R u7 Z1148 7),Z2825,(R (R Z4860 u42 42) u106 106),(R Z7040 u75 75)⟩,⟨(R u65 Z1689 65),(R u62 Z3191 62),(R Z5429 u93 93),(R (R Z7601 u95 95) u108 108)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z2052,Z3570,(R Z5703 u117 117)⟩,⟨Z897,Z2560,Z3864,(R (R Z6754 u28 28) u75 75)⟩,⟨(R u57 Z1248 57),(R u57 Z2941 57),(R (R (R (R Z5105 u42 42) u84 84) u93 93) u106 106),(R (R Z7128 u28 28) u95 95)⟩,⟨(R Z1763 u106 106),(R Z3259 u95 95),(R (R Z5471 u42 42) u106 106),(R (R (R Z7737 u28 28) u95 95) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z7765 u28 28) u108 108),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1791 u43 43),(R u126 (R u120 Z3292 120) 126),(R Z5484 u117 117)⟩,⟨(R u7 Z340 7),(R (R Z2078 u72 72) u103 103),Z3591,(R (R Z5715 u42 42) u106 106)⟩,⟨(R (R Z916 u84 84) u90 90),(R u116 Z2590 116),Z3875,(R Z6802 u108 108)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u121 Z2949 121),(R (R (R Z5128 u42 42) u84 84) u106 106),(R Z7136 u28 28)⟩⟩,⟨⟨(R u1 Z37 1),(R u116 Z1847 116),Z3333,(R (R (R Z5544 u42 42) u93 93) u106 106)⟩,⟨(R Z514 u15 15),Z2261,Z3647,(R (R Z5769 u42 42) u106 106)⟩,⟨(R (R Z994 u28 28) u52 52),(R u120 (R u116 Z2693 116) 120),(R (R Z4515 u42 42) u106 106),Z6858⟩,⟨(R (R Z1441 u84 84) u90 90),(R u57 Z3020 57),(R Z5171 u84 84),(R (R (R Z7392 u77 77) u108 108) u111 111)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1922 u69 69) u117 117),Z3386,(R (R Z5609 u42 42) u106 106)⟩,⟨(R (R (R u14 Z675 14) u16 16) u30 30),Z2348,Z3757,Z5823⟩,⟨Z1123,(R u62 Z2780 62),(R (R (R Z4816 u42 42) u93 93) u106 106),Z6896⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z5271 u42 42) u106 106),(R Z7578 u28 28)⟩⟩,⟨⟨(R (R (R Z192 u67 67) u72 72) u84 84),Z1976,Z3458,(R Z5659 u117 117)⟩,⟨(R u65 Z853 65),(R (R Z2477 u16 16) u64 64),Z3824,Z6713⟩,⟨Z1193,(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R Z4866 u42 42) u106 106),Z7082⟩,⟨Z1712,(R u126 Z3206 126),(R (R Z5444 u42 42) u106 106),(R Z7623 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z7798,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1818,(R u126 Z3302 126),Z5502⟩,⟨(R u1 Z396 1),(R u121 (R u107 Z2121 107) 121),Z3613,Z5730⟩,⟨Z938,Z2613,Z3879,Z6812⟩,⟨(R Z1364 u28 28),(R u121 Z2955 121),(R Z5146 u84 84),(R Z7148 u108 108)⟩⟩,⟨⟨(R u1 Z42 1),(R u116 Z1854 116),Z3351,(R (R (R Z5549 u42 42) u93 93) u106 106)⟩,⟨Z546,(R Z2267 u43 43),Z3689,(R (R Z5774 u42 42) u106 106)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R u120 (R u116 Z2703 116) 120),(R Z4755 u84 84),(R Z6874 u108 108)⟩,⟨Z1461,(R u57 Z3033 57),Z5214,(R Z7497 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1928,Z3425,(R (R (R Z5613 u42 42) u106 106) u117 117)⟩,⟨(R u80 (R u79 Z791 79) 80),(R u62 Z2362 62),Z3775,(R Z5833 u117 117)⟩,⟨Z1127,(R u62 Z2792 62),(R (R Z4828 u42 42) u106 106),(R Z6961 u28 28)⟩,⟨(R u80 Z1649 80),(R u62 (R u57 Z3125 57) 62),(R (R Z5276 u42 42) u106 106),(R Z7589 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u7 Z1990 7),Z3531,(R (R Z5666 u42 42) u106 106)⟩,⟨(R u26 Z866 26),(R (R Z2501 u108 108) u111 111),Z3854,(R Z6738 u28 28)⟩,⟨(R Z1206 u56 56),(R u120 (R u116 Z2921 116) 120),(R (R (R Z5063 u42 42) u84 84) u106 106),Z7089⟩,⟨(R Z1737 u42 42),(R u126 Z3210 126),Z5458,(R Z7684 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7837 u108 108) u111 111),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1823,(R u126 Z3306 126),(R Z5519 u93 93)⟩,⟨Z440,(R (R (R u107 Z2236 107) u108 108) u111 111),Z3618,Z5752⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z2637 u52 52),Z3884,(R Z6829 u28 28)⟩,⟨(R (R Z1390 u75 75) u95 95),(R u121 Z2959 121),(R (R (R Z5152 u42 42) u84 84) u106 106),(R (R Z7167 u108 108) u111 111)⟩⟩,⟨⟨(R u65 Z62 65),(R u116 Z1863 116),Z3357,(R Z5561 u93 93)⟩,⟨Z561,Z2306,Z3703,(R (R Z5781 u42 42) u106 106)⟩,⟨Z1095,Z2723,(R Z4770 u93 93),Z6888⟩,⟨(R u126 Z1541 126),(R u121 Z3055 121),Z5247,(R Z7523 u28 28)⟩⟩,⟨⟨Z162,Z1957,Z3433,Z5626⟩,⟨(R u1 Z814 1),(R u126 Z2382 126),Z3783,(R Z5859 u117 117)⟩,⟨(R u7 Z1139 7),(R u126 Z2815 126),Z4837,(R (R Z7005 u95 95) u108 108)⟩,⟨(R u1 Z1668 1),(R u126 (R u121 Z3151 121) 126),(R (R (R Z5421 u42 42) u93 93) u106 106),(R (R Z7593 u28 28) u108 108)⟩⟩,⟨⟨Z292,(R u7 Z1997 7),Z3564,Z5685⟩,⟨(R u26 Z879 26),(R u121 Z2535 121),Z3861,(R Z6750 u75 75)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R u57 Z2938 57),(R Z5094 u84 84),(R Z7097 u28 28)⟩,⟨(R Z1760 u106 106),(R Z3233 u64 64),(R (R Z5467 u42 42) u106 106),(R (R Z7733 u28 28) u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1831,Z3323,(R (R (R Z5532 u42 42) u93 93) u106 106)⟩,⟨(R (R Z487 u78 78) u90 90),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u111 111),Z3633,(R (R (R Z5764 u42 42) u106 106) u117 117)⟩,⟨Z973,(R u116 Z2646 116),(R (R Z4329 u42 42) u106 106),(R (R Z6844 u28 28) u108 108)⟩,⟨Z1426,(R u121 Z2964 121),(R Z5165 u84 84),(R (R (R Z7261 u75 75) u95 95) u108 108)⟩⟩,⟨⟨(R u65 Z66 65),Z1894,Z3375,(R Z5586 u93 93)⟩,⟨(R (R Z596 u75 75) u108 108),Z2320,Z3733,(R (R Z5788 u42 42) u106 106)⟩,⟨Z1113,Z2741,(R (R Z4803 u42 42) u106 106),(R Z6892 u95 95)⟩,⟨Z1560,(R u121 Z3059 121),(R (R Z5258 u42 42) u106 106),Z7547⟩⟩,⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),Z1968,Z3451,Z5641⟩,⟨(R u65 Z845 65),(R (R Z2423 u15 15) u43 43),Z3801,Z6140⟩,⟨(R u7 Z1149 7),Z2836,(R (R Z4861 u42 42) u106 106),(R (R Z7043 u28 28) u75 75)⟩,⟨(R u65 Z1692 65),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z5433 u42 42) u106 106),Z7605⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),(R Z2053 u56 56),Z3572,(R (R Z5710 u42 42) u106 106)⟩,⟨Z909,(R (R Z2581 u52 52) u58 58),Z3866,(R Z6796 u28 28)⟩,⟨(R u121 Z1276 121),(R u57 Z2942 57),(R (R Z5107 u84 84) u93 93),(R Z7129 u28 28)⟩,⟨(R Z1764 u106 106),(R (R Z3260 u95 95) u111 111),(R (R Z5472 u42 42) u106 106),(R Z7742 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z7772 u95 95) u108 108),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u107 Z1799 107),(R u126 Z3293 126),Z5486⟩,⟨(R u7 Z341 7),Z2083,Z3593,(R (R Z5716 u42 42) u106 106)⟩,⟨Z926,(R u116 Z2599 116),Z3876,(R Z6808 u28 28)⟩,⟨Z1341,(R u121 Z2951 121),(R Z5136 u84 84),(R (R Z7141 u95 95) u108 108)⟩⟩,⟨⟨(R u1 Z38 1),Z1848,Z3337,(R (R (R Z5545 u42 42) u93 93) u106 106)⟩,⟨(R (R Z515 u15 15) u43 43),Z2262,Z3649,(R (R (R Z5770 u42 42) u106 106) u117 117)⟩,⟨Z1023,(R u116 Z2695 116),Z4545,(R Z6859 u108 108)⟩,⟨(R (R Z1442 u84 84) u90 90),(R u57 Z3022 57),(R Z5176 u84 84),(R (R Z7394 u77 77) u108 108)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1923 u69 69) u103 103) u117 117),Z3388,(R (R Z5610 u42 42) u106 106)⟩,⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R u62 Z2351 62),Z3759,Z5826⟩,⟨Z1124,(R u62 Z2781 62),(R Z4820 u93 93),(R Z6897 u108 108)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5272 u42 42) u106 106),Z7582⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u7 Z1981 7),Z3505,Z5661⟩,⟨(R u65 Z854 65),(R (R Z2480 u16 16) u64 64),Z3830,Z6734⟩,⟨Z1199,(R u120 (R u116 Z2910 116) 120),(R (R Z4867 u42 42) u106 106),Z7084⟩,⟨Z1724,(R u126 Z3207 126),(R (R Z5454 u42 42) u106 106),(R Z7633 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z7799 u108 108),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1819,(R u126 Z3303 126),Z5508⟩,⟨(R u1 Z398 1),(R u121 (R u107 Z2123 107) 121),Z3614,Z5732⟩,⟨Z943,Z2632,Z3880,Z6813⟩,⟨(R Z1365 u28 28),(R u121 Z2956 121),(R (R (R Z5149 u42 42) u84 84) u106 106),(R Z7149 u111 111)⟩⟩,⟨⟨(R u1 Z43 1),(R u116 Z1856 116),Z3352,(R (R (R Z5550 u42 42) u93 93) u106 106)⟩,⟨Z548,Z2297,Z3690,(R (R (R Z5775 u42 42) u106 106) u117 117)⟩,⟨Z1076,(R u120 (R u116 Z2704 116) 120),(R (R (R Z4758 u42 42) u84 84) u106 106),(R Z6884 u75 75)⟩,⟨(R Z1469 u30 30),(R u121 Z3045 121),(R (R (R Z5225 u42 42) u93 93) u106 106),(R Z7512 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1931,Z3427,(R (R Z5615 u42 42) u106 106)⟩,⟨(R u80 (R u79 Z794 79) 80),(R u62 (R u14 Z2364 14) 62),Z3776,(R Z5834 u117 117)⟩,⟨Z1128,(R u126 (R u120 Z2809 120) 126),Z4830,(R Z6993 u28 28)⟩,⟨(R Z1654 u95 95),(R u62 (R u57 Z3129 57) 62),Z5286,(R Z7590 u28 28)⟩⟩,⟨⟨Z247,(R u7 Z1993 7),Z3545,(R (R (R Z5668 u42 42) u106 106) u117 117)⟩,⟨(R u26 Z873 26),(R u57 Z2509 57),Z3858,Z6740⟩,⟨(R u120 Z1223 120),(R u120 (R u116 Z2922 116) 120),(R Z5065 u84 84),Z7090⟩,⟨Z1744,Z3211,Z5462,(R Z7691 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7839 u108 108),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1825,Z3317,(R (R (R Z5522 u42 42) u93 93) u106 106)⟩,⟨(R u26 (R u14 Z446 14) 26),(R (R (R u107 (R Z2237 u75 75) 107) u108 108) u111 111),Z3619,(R (R Z5761 u42 42) u106 106)⟩,⟨(R (R Z967 u67 67) u84 84),(R u116 Z2642 116),Z3886,(R Z6835 u108 108)⟩,⟨(R Z1391 u75 75),(R u121 Z2961 121),(R (R (R (R Z5153 u42 42) u84 84) u106 106) u117 117),(R Z7169 u108 108)⟩⟩,⟨⟨(R u65 Z63 65),(R Z1866 u108 108),Z3359,(R Z5564 u93 93)⟩,⟨(R (R Z572 u16 16) u28 28),Z2310,Z3706,(R (R Z5782 u42 42) u106 106)⟩,⟨(R Z1102 u30 30),Z2729,(R (R Z4774 u42 42) u106 106),Z6889⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),(R u121 (R u107 Z3056 107) 121),(R (R Z5248 u42 42) u106 106),(R (R Z7535 u95 95) u108 108)⟩⟩,⟨⟨Z163,Z1959,Z3437,(R Z5628 u117 117)⟩,⟨(R u1 Z817 1),(R u126 Z2388 126),Z3784,(R Z5871 u117 117)⟩,⟨(R u7 Z1145 7),(R u126 Z2816 126),(R (R Z4839 u42 42) u106 106),(R (R Z7031 u108 108) u111 111)⟩,⟨(R u1 Z1672 1),(R u126 (R u121 Z3156 121) 126),(R Z5423 u93 93),(R (R Z7594 u28 28) u111 111)⟩⟩,⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),Z2035,Z3566,Z5691⟩,⟨(R u26 Z882 26),(R u121 Z2541 121),Z3862,(R Z6751 u75 75)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R u57 Z2939 57),(R (R Z5098 u84 84) u117 117),(R Z7114 u108 108)⟩,⟨Z1761,(R Z3234 u64 64),(R (R Z5468 u42 42) u106 106),(R (R Z7735 u28 28) u95 95)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z1833,Z3325,(R Z5534 u93 93)⟩,⟨(R (R (R Z489 u78 78) u90 90) u106 106),(R (R u107 (R Z2241 u75 75) 107) u111 111),Z3639,(R (R Z5766 u42 42) u106 106)⟩,⟨Z976,(R u116 Z2647 116),(R (R Z4331 u42 42) u106 106),(R Z6847 u28 28)⟩,⟨Z1427,(R u126 (R u121 Z2992 121) 126),(R Z5166 u84 84),(R (R Z7289 u75 75) u108 108)⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1919 u69 69) u103 103),Z3382,(R (R Z5588 u42 42) u106 106)⟩,⟨(R u14 Z609 14),(R Z2342 u111 111),Z3735,Z5817⟩,⟨Z1114,Z2744,(R Z4809 u117 117),Z6893⟩,⟨Z1566,(R u121 (R u107 Z3060 107) 121),Z5266,(R Z7548 u108 108)⟩⟩,⟨⟨(R (R Z189 u67 67) u72 72),Z1971,Z3452,(R Z5648 u117 117)⟩,⟨(R u65 Z847 65),(R (R Z2424 u15 15) u43 43),Z3803,(R Z6410 u28 28)⟩,⟨Z1182,Z2842,(R (R Z4862 u42 42) u106 106),(R (R Z7049 u75 75) u108 108)⟩,⟨(R u65 Z1698 65),(R u126 Z3199 126),Z5435,Z7607⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z2055 u56 56),Z3575,(R (R Z5711 u42 42) u106 106)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z2582 u52 52) u58 58),Z3868,Z6798⟩,⟨(R u121 Z1277 121),(R u57 Z2944 57),(R (R Z5108 u84 84) u93 93),(R Z7132 u28 28)⟩,⟨Z1765,(R (R Z3261 u95 95) u111 111),Z5481,(R Z7743 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z7783 u95 95) u108 108),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u107 Z1805 107),(R u126 Z3294 126),Z5488⟩,⟨(R u7 Z344 7),(R u57 Z2102 57),Z3596,Z5726⟩,⟨Z932,(R u116 Z2602 116),Z3877,Z6810⟩,⟨Z1358,(R u121 Z2952 121),(R (R (R Z5138 u42 42) u84 84) u106 106),Z7146⟩⟩,⟨⟨(R u1 Z39 1),(R u116 Z1850 116),Z3339,(R (R (R Z5546 u42 42) u93 93) u106 106)⟩,⟨(R (R Z518 u15 15) u43 43),(R (R Z2264 u42 42) u43 43),Z3651,(R (R Z5772 u42 42) u106 106)⟩,⟨Z1032,(R u120 (R u116 Z2697 116) 120),(R (R Z4559 u42 42) u106 106),Z6864⟩,⟨(R (R Z1444 u84 84) u90 90),(R u57 Z3029 57),(R (R Z5189 u84 84) u117 117),(R Z7491 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1924,Z3422,(R (R Z5611 u42 42) u106 106)⟩,⟨(R (R (R u14 Z678 14) u16 16) u30 30),(R u62 Z2356 62),Z3762,Z5827⟩,⟨Z1125,(R u62 Z2789 62),(R (R Z4822 u93 93) u117 117),(R Z6898 u111 111)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R Z5273 u42 42) u106 106) u117 117),(R Z7584 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u7 Z1984 7),Z3509,(R (R Z5664 u42 42) u106 106)⟩,⟨(R u65 Z856 65),(R u80 Z2495 80),Z3833,Z6735⟩,⟨(R Z1204 u56 56),(R u120 (R u116 Z2911 116) 120),Z4877,Z7087⟩,⟨Z1728,(R u126 Z3208 126),Z5456,(R (R Z7656 u95 95) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z7808 u108 108),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1820,(R u126 (R u120 Z3304 120) 126),(R (R (R Z5511 u42 42) u93 93) u106 106)⟩,⟨(R u65 Z421 65),(R u121 (R u107 Z2125 107) 121),Z3615,Z5742⟩,⟨Z958,(R Z2634 u52 52),Z3881,(R Z6814 u108 108)⟩,⟨(R (R Z1388 u75 75) u95 95),(R u121 Z2957 121),(R (R (R Z5150 u42 42) u84 84) u106 106),Z7158⟩⟩,⟨⟨(R u1 Z44 1),Z1857,Z3353,(R Z5559 u93 93)⟩,⟨Z550,Z2300,Z3691,(R (R Z5777 u42 42) u106 106)⟩,⟨Z1083,(R u120 (R u116 Z2709 116) 120),(R (R Z4764 u84 84) u117 117),(R Z6885 u77 77)⟩,⟨(R Z1470 u30 30),(R u121 (R u107 Z3047 107) 121),(R Z5227 u93 93),(R Z7518 u108 108)⟩⟩,⟨⟨Z160,Z1937,Z3428,(R (R Z5616 u42 42) u106 106)⟩,⟨(R u80 Z803 80),(R u62 (R u14 Z2368 14) 62),Z3778,Z5837⟩,⟨(R u7 Z1135 7),(R u126 (R u120 Z2812 120) 126),Z4832,(R Z6995 u28 28)⟩,⟨(R u1 Z1663 1),(R u62 (R u57 Z3130 57) 62),Z5290,(R Z7591 u28 28)⟩⟩,⟨⟨(R u14 Z267 14),(R u7 Z1995 7),Z3550,(R (R Z5670 u42 42) u106 106)⟩,⟨(R u26 Z875 26),(R u57 Z2512 57),Z3859,Z6741⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R u120 (R u116 Z2923 116) 120),(R Z5071 u84 84),(R Z7092 u111 111)⟩,⟨Z1757,Z3231,(R (R Z5465 u42 42) u106 106),(R Z7696 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7850 u108 108) u111 111),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1827,Z3319,(R (R Z5528 u93 93) u117 117)⟩,⟨(R u26 (R u14 Z452 14) 26),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u111 111),Z3620,(R (R Z5762 u42 42) u106 106)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R u116 Z2643 116),(R (R (R Z4149 u42 42) u84 84) u106 106),(R (R Z6839 u28 28) u95 95)⟩,⟨(R (R Z1392 u75 75) u95 95),(R u121 Z2962 121),(R (R (R Z5155 u42 42) u84 84) u106 106),(R (R Z7217 u28 28) u75 75)⟩⟩,⟨⟨(R u65 Z64 65),Z1871,Z3372,(R Z5565 u93 93)⟩,⟨(R u80 Z583 80),Z2318,Z3725,(R (R (R Z5784 u42 42) u106 106) u117 117)⟩,⟨Z1108,Z2735,(R Z4799 u93 93),Z6890⟩,⟨Z1554,(R u121 Z3057 121),(R Z5254 u117 117),Z7541⟩⟩,⟨⟨Z164,Z1963,Z3443,Z5630⟩,⟨(R u65 Z840 65),(R (R Z2396 u78 78) u106 106),Z3786,Z6031⟩,⟨(R u7 Z1146 7),(R u126 Z2818 126),Z4857,(R Z7033 u108 108)⟩,⟨(R u1 Z1674 1),(R u62 Z3181 62),(R Z5425 u93 93),(R Z7596 u28 28)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),Z2048,Z3568,Z5701⟩,⟨(R u26 Z884 26),(R u121 Z2542 121),Z3863,(R Z6753 u75 75)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R u57 Z2940 57),(R (R Z5102 u84 84) u93 93),(R Z7124 u108 108)⟩,⟨(R Z1762 u106 106),(R Z3258 u111 111),(R (R (R Z5469 u42 42) u106 106) u117 117),(R (R Z7736 u28 28) u95 95)⟩⟩⟩,⟨⟨⟨Z35,Z1836,Z3326,(R Z5536 u93 93)⟩,⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z2259,Z3642,(R (R Z5767 u42 42) u106 106)⟩,⟨Z982,(R u116 Z2649 116),(R (R (R Z4383 u42 42) u93 93) u106 106),(R (R Z6852 u95 95) u108 108)⟩,⟨Z1430,(R u126 (R u121 Z2996 121) 126),(R (R Z5168 u84 84) u117 117),(R (R Z7322 u28 28) u77 77)⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R Z1920 u69 69) u103 103) u117 117),Z3384,Z5596⟩,⟨(R Z625 u15 15),(R (R Z2344 u77 77) u111 111),Z3739,Z5818⟩,⟨Z1116,Z2772,Z4812,Z6894⟩,⟨(R Z1579 u15 15),Z3071,(R (R Z5269 u42 42) u106 106),(R Z7557 u108 108)⟩⟩,⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z1972,Z3454,Z5652⟩,⟨(R u65 Z849 65),Z2454,Z3806,(R Z6411 u28 28)⟩,⟨Z1183,(R Z2850 u56 56),(R (R Z4863 u42 42) u106 106),(R Z7054 u77 77)⟩,⟨(R u65 Z1700 65),(R u126 Z3201 126),(R Z5439 u117 117),(R Z7608 u108 108)⟩⟩,⟨⟨(R u7 Z335 7),(R u120 Z2070 120),Z3579,(R (R Z5712 u42 42) u106 106)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z2584 u52 52) u58 58),Z3873,Z6799⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R u57 Z2946 57),(R (R (R Z5117 u42 42) u84 84) u106 106),(R (R Z7133 u28 28) u108 108)⟩,⟨(R Z1787 u43 43),(R (R Z3263 u95 95) u111 111),Z5482,(R Z7754 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14044 ok14044)
