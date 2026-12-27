import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s24695 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963870381587218456) (lf 57349) (lf 57349)) (node (lf 16040583343) (lf 136353133035596) (lf 16040583343) (lf 16040583343)) (node (lf 66526426882073) (lf 1130514570432561222) (lf 66526426882073) (lf 66526426882073)) (lf 3244331)) (node (node (lf 221195) (lf 126455381196902) (lf 221195) (lf 221195)) (node (lf 15235342531) (lf 963882476483821644) (lf 15235342531) (lf 15235342531)) (node (lf 15369789635) (lf 7969732111551181389844) (lf 15369789635) (lf 15369789635)) (lf 3457383)) (node (node (lf 30238650343447) (lf 125355869110312) (lf 30238650343447) (lf 30238650343447)) (node (lf 99740291179273090748661770) (lf 1130485978969063432) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407076245678) (lf 8781650087062056714310) (lf 131407076245678) (lf 131407076245678)) (lf 117658214260822)) (node (node (lf 6778331173) (lf 136352328155256) (lf 6778331173) (lf 6778331173)) (node (lf 15101206735) (lf 1130507970409906202) (lf 15101206735) (lf 15101206735)) (lf 2056413) (lf 116557292978260))) (node (node (node (lf 1335431) (lf 16643981336) (lf 1335431) (lf 1335431)) (node (lf 417813) (lf 15301640282) (lf 417813) (lf 417813)) (node (lf 16711885013) (lf 5460866824533992112136) (lf 16711885013) (lf 16711885013)) (lf 3227973)) (node (node (lf 918820095354028164) (lf 1278042) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 13758931077) (lf 1080980466318393428) (lf 13758931077) (lf 13758931077)) (node (lf 65428391780423) (lf 936849887629803542) (lf 65428391780423) (lf 65428391780423)) (lf 3359091)) (node (node (lf 48929945329673) (lf 116561118134312) (lf 48929945329673) (lf 48929945329673)) (node (lf 114912724082829) (lf 1130488178260787212) (lf 114912724082829) (lf 114912724082829)) (lf 679987) (lf 126452897726504)) (node (node (lf 56628540153895) (lf 131953610063926) (lf 56628540153895) (lf 56628540153895)) (node (lf 14295916691) (lf 1130496976098770982) (lf 14295916691) (lf 14295916691)) (lf 3482023) (lf 9329000538))) (node (node (node (lf 4630683653) (lf 1008922871206674456) (lf 4630683653) (lf 4630683653)) (node (lf 9076653869361651925142) (lf 16107044970) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338139) (lf 8191327221019652587528) (lf 6510338139) (lf 6510338139)) (lf 3375445)) (node (node (lf 5435957257) (lf 963886878959517780) (lf 5435957257) (lf 5435957257)) (node (lf 14430101703) (lf 1117010363385856086) (lf 14430101703) (lf 14430101703)) (node (lf 1974503) (lf 936849888569327652) (lf 1974503) (lf 1974503)) (lf 3408255)) (node (node (lf 14832345229) (lf 1117009263874179112) (lf 14832345229) (lf 14832345229)) (node (lf 8707854109071898083468) (lf 1130494775867523092) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1728691) (lf 963870384875814966)) (node (node (lf 10994736874783047434250) (lf 8855392018564662329398) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 9002984002601856041108) (lf 1130507971483648042) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3162383) (lf 1117019160485757030))) (node (node (node (lf 319495) (lf 1035953265466703896) (lf 319495) (lf 319495)) (node (lf 105565935550638) (lf 123158187999322) (lf 105565935550638) (lf 105565935550638)) (node (lf 15101321437) (lf 828744804203675660) (lf 15101321437) (lf 15101321437)) (lf 3277151)) (node (node (lf 46730922074131) (lf 131951865233498) (lf 46730922074131) (lf 46730922074131)) (node (lf 14027366537) (lf 126450951569498) (lf 14027366537) (lf 14027366537)) (node (lf 62129856929895) (lf 1071957877524906022) (lf 62129856929895) (lf 62129856929895)) (lf 116557292929048)) (node (node (lf 2617548835) (lf 1573036) (lf 2617548835) (lf 2617548835)) (node (lf 13893198023) (lf 138001058545686) (lf 13893198023) (lf 13893198023)) (lf 16712130791) (lf 15436144742)) (node (node (lf 1433647) (lf 1080963973644107830) (lf 1433647) (lf 1433647)) (node (lf 119311441649815) (lf 138002669437008) (lf 119311441649815) (lf 119311441649815)) (lf 3490073) (lf 131951865233432)))) (node (node (node (node (lf 155659) (lf 100062672109592) (lf 155659) (lf 155659)) (node (lf 16174817453) (lf 126458065109076) (lf 16174817453) (lf 16174817453)) (node (lf 66526963769369) (lf 1130517869235929162) (lf 66526963769369) (lf 66526963769369)) (lf 3391797)) (node (node (lf 1269899) (lf 918834390011314230) (lf 1269899) (lf 1269899)) (node (lf 55530505150531) (lf 8855446073854818779212) (lf 55530505150531) (lf 55530505150531)) (node (lf 1035953273856082082) (lf 8191102047635353419796) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3506539)) (node (node (lf 84023517438318590189256710) (lf 963870381587218472) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 927853687049044106) (lf 1130496974085505032) (lf 927853687049044106) (lf 927853687049044106)) (lf 24696987728) (lf 100064618266664)) (node (node (lf 125905692565637) (lf 1035953270164340836) (lf 125905692565637) (lf 125905692565637)) (node (lf 16175079633) (lf 1130517866014703642) (lf 16175079633) (lf 16175079633)) (lf 137455329968348) (lf 1117009264881107028))) (node (node (node (lf 1597579) (lf 123158187999256) (lf 1597579) (lf 1597579)) (node (lf 34638307680295) (lf 16643981402) (lf 34638307680295) (lf 34638307680295)) (node (lf 1558297154224275530) (lf 6124994647185017716744) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3227975)) (node (node (lf 385041) (lf 1278058) (lf 385041) (lf 385041)) (node (lf 125908377247941) (lf 8855446078252865290324) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007367) (lf 8191246163922941165590) (lf 15504007367) (lf 15504007367)) (lf 3375481)) (node (node (lf 1270031589404983306) (lf 126456722931752) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 130305886871693) (lf 1130496974353940492) (lf 130305886871693) (lf 130305886871693)) (lf 2007267) (lf 136348502523944)) (node (node (lf 88859811084653856798556166) (lf 105565330817078) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734814781461) (lf 1103489671985922086) (lf 46734814781461) (lf 46734814781461)) (lf 3178761) (lf 1035951068658057312))) (node (node (node (lf 11074084997) (lf 1117009263874179096) (lf 11074084997) (lf 11074084997)) (node (lf 136902151184567) (lf 112163071803468) (lf 136902151184567) (lf 136902151184567)) (node (lf 123710025162959) (lf 6051198665889813790732) (lf 123710025162959) (lf 123710025162959)) (lf 3490133)) (node (node (lf 1812127763) (lf 116558702395476) (lf 1812127763) (lf 1812127763)) (node (lf 14027382981) (lf 8855446079352376918102) (lf 14027382981) (lf 14027382981)) (node (lf 2040049) (lf 8191246171619522560036) (lf 2040049) (lf 2040049)) (lf 9060024331)) (node (node (lf 4228112411) (lf 1117010363385823272) (lf 4228112411) (lf 4228112411)) (node (lf 6376005711) (lf 1130507970007253012) (lf 6376005711) (lf 6376005711)) (lf 2007253) (lf 1035927978913873974)) (node (node (lf 95669055742090) (lf 8855401025763917086774) (lf 95669055742090) (lf 95669055742090)) (node (lf 52232775721031) (lf 1130517867088445482) (lf 52232775721031) (lf 52232775721031)) (lf 3293455) (lf 10469310488))) (node (node (node (lf 1368199) (lf 100066027552808) (lf 1368199) (lf 1368199)) (node (lf 1581247) (lf 1026943873228505184) (lf 1581247) (lf 1581247)) (node (lf 15101305049) (lf 909828289194442764) (lf 15101305049) (lf 15101305049)) (lf 3440993)) (node (node (lf 5704425477) (lf 1080987066341130336) (lf 5704425477) (lf 5704425477)) (node (lf 1777873) (lf 1026943867457142880) (lf 1777873) (lf 1777873)) (node (lf 7449960551) (lf 891817192172601406) (lf 7449960551) (lf 7449960551)) (lf 125353386082328)) (node (node (lf 11476967587) (lf 15033794656) (lf 11476967587) (lf 11476967587)) (node (lf 16040714439) (lf 1130512368188047382) (lf 16040714439) (lf 16040714439)) (lf 16577781943) (lf 868363)) (node (node (lf 4228243495) (lf 1572954) (lf 4228243495) (lf 4228243495)) (node (lf 9076798002144061571270) (lf 134706147819630) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3277083) (lf 12885229592)))) (node (node (node (node (lf 548899) (lf 14227767320) (lf 548899) (lf 548899)) (node (lf 16107700396) (lf 14362034262) (lf 16107700396) (lf 16107700396)) (node (lf 123709622509781) (lf 1130534361910591562) (lf 123709622509781) (lf 123709622509781)) (lf 3359031)) (node (node (lf 1206973497100812292) (lf 1026920781068402742) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11953868503918561476612) (lf 1080976068272013388) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1603336999258325028) (lf 6125057705276382412822) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3309935)) (node (node (lf 100065692762246) (lf 14362001448) (lf 100065692762246) (lf 100065692762246)) (node (lf 1679437) (lf 1130511267736879112) (lf 1679437) (lf 1679437)) (lf 1974509) (lf 12886007848)) (node (node (lf 125355399856260) (lf 131952938975338) (lf 125355399856260) (lf 125355399856260)) (node (lf 6107603027) (lf 134702523777060) (lf 6107603027) (lf 6107603027)) (lf 210014640521278) (lf 1035945571099918422))) (node (node (node (lf 7158066364012550996100) (lf 136352327729176) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11437512780695877238806) (lf 131956428636256) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305045) (lf 828752500516749320) (lf 15101305045) (lf 15101305045)) (lf 3162443)) (node (node (lf 1433739) (lf 117660630351958) (lf 1433739) (lf 1433739)) (node (lf 1630279) (lf 1035944469642133588) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 828753601236353050) (lf 16577781959) (lf 16577781959)) (lf 3473785)) (node (node (lf 85772310036618) (lf 1026932871938015272) (lf 85772310036618) (lf 85772310036618)) (node (lf 130306155323533) (lf 1130514566540247052) (lf 130306155323533) (lf 130306155323533)) (lf 2023651) (lf 117659288002646)) (node (node (lf 819750800901554310) (lf 105565330948150) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1531270608053633044) (lf 1130514568285077542) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3293449) (lf 1080987064931844192))) (node (node (node (lf 13221601413) (lf 117654858416152) (lf 13221601413) (lf 13221601413)) (node (lf 136352328261814) (lf 1117009268706312276) (lf 136352328261814) (lf 136352328261814)) (node (lf 123160269340878) (lf 7010429357724455305228) (lf 123160269340878) (lf 123160269340878)) (lf 3227993)) (node (node (lf 14161191059) (lf 1008923974744932438) (lf 14161191059) (lf 14161191059)) (node (lf 14564335815) (lf 1035945569153761366) (lf 14564335815) (lf 14564335815)) (node (lf 1630363545428901930) (lf 828755801064947750) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 10470088728)) (node (node (lf 6375858207) (lf 1026943867054456872) (lf 6375858207) (lf 6375858207)) (node (lf 7449731147) (lf 1130525562193559572) (lf 7449731147) (lf 7449731147)) (lf 8121147479) (lf 13691347020)) (node (node (lf 11611234445) (lf 8412724203990356328502) (lf 11611234445) (lf 11611234445)) (node (lf 103367511432038939215151174) (lf 134702926594110) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3227925) (lf 12886179864))) (node (node (node (lf 22541666164741) (lf 116558702215208) (lf 22541666164741) (lf 22541666164741)) (node (lf 5033730115) (lf 125357211336804) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 6051207677487115059220) (lf 1859683) (lf 1859683)) (lf 3391845)) (node (node (lf 85771907383428) (lf 126454307045478) (lf 85771907383428) (lf 85771907383428)) (node (lf 972891882010476680) (lf 8855473106447699329120) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 7449927759) (lf 936856486981271620) (lf 7449927759) (lf 7449927759)) (lf 131950455947288)) (node (node (lf 12013854883) (lf 16107536496) (lf 12013854883) (lf 12013854883)) (node (lf 62128917192783) (lf 1130525562327777302) (lf 62128917192783) (lf 62128917192783)) (lf 206716307161176) (lf 12886007898)) (node (node (lf 1433767) (lf 1572970) (lf 1433767) (lf 1433767)) (node (lf 9076798002144061472918) (lf 1130517868430622782) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211559) (lf 12886310936)))) (node (node (node (node (lf 1204357) (lf 15301640216) (lf 1204357) (lf 1204357)) (node (lf 417811) (lf 14362165334) (lf 417811) (lf 417811)) (node (lf 136904298930391) (lf 1130525566756962392) (lf 136904298930391) (lf 136904298930391)) (lf 3350935)) (node (node (lf 112710479093893) (lf 1573020) (lf 112710479093893) (lf 112710479093893)) (node (lf 15369543875) (lf 8486466160781729382484) (lf 15369543875) (lf 15369543875)) (node (lf 15369543845) (lf 8191102048734865047574) (lf 15369543845) (lf 15369543845)) (lf 3441009)) (node (node (lf 963870385950048390) (lf 868392) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 44535388872717) (lf 1130525561388253192) (lf 44535388872717) (lf 44535388872717)) (lf 974931) (lf 116553870016523)) (node (node (lf 30239321546787) (lf 12214550582) (lf 30239321546787) (lf 30239321546787)) (node (lf 5839151171) (lf 1130514568150859812) (lf 5839151171) (lf 5839151171)) (lf 3252619) (lf 1117010364392734806))) (node (node (node (lf 4630585349) (lf 112157300195352) (lf 4630585349) (lf 4630585349)) (node (lf 135802102669479) (lf 136354743648356) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832803997) (lf 882806691161735176) (lf 14832803997) (lf 14832803997)) (lf 3178833)) (node (node (lf 1695919) (lf 12886179946) (lf 1695919) (lf 1695919)) (node (lf 12027736546106338197510) (lf 9150666041026793046100) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143297191) (lf 8191102056431446442020) (lf 131407143297191) (lf 131407143297191)) (lf 3219847)) (node (node (lf 14832345243) (lf 963886874261880872) (lf 14832345243) (lf 14832345243)) (node (lf 8117504253868195217548) (lf 1130534357749841932) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2056403) (lf 12214255623)) (node (node (lf 22542605918217) (lf 918834386655871030) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510599237781) (lf 1130525563401519142) (lf 121510599237781) (lf 121510599237781)) (lf 3244301) (lf 1117018060974129252))) (node (node (node (lf 7231862348606289805445) (lf 1035951066443415576) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 106115691372719) (lf 1035945574925123670) (lf 106115691372719) (lf 106115691372719)) (node (lf 1585320401457315920) (lf 7674512144379207122956) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3440987)) (node (node (lf 14161240211) (lf 1080981568782991446) (lf 14161240211) (lf 14161240211)) (node (lf 14564253833) (lf 123152416637018) (lf 14564253833) (lf 14564253833)) (node (lf 15906676941) (lf 909828290939273254) (lf 15906676941) (lf 15906676941)) (lf 196619)) (node (node (lf 15033958556) (lf 1117018059967332392) (lf 15033958556) (lf 15033958556)) (node (lf 14027448523) (lf 1103473178237517846) (lf 14027448523) (lf 14027448523)) (lf 974903) (lf 737291)) (node (node (lf 15906218149) (lf 8855464076158700388406) (lf 15906218149) (lf 15906218149)) (node (lf 122610110881991) (lf 138001998348358) (lf 122610110881991) (lf 122610110881991)) (lf 3277079) (lf 123155772080152))) (node (node (node (lf 9740061028098481635332) (lf 10469851176) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 14161584323) (lf 136352327729258) (lf 14161584323) (lf 14161584323)) (node (lf 6778806307) (lf 7231862348601457147924) (lf 6778806307) (lf 6778806307)) (lf 3539301)) (node (node (lf 954848892909928580) (lf 1409064) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 58829979623499) (lf 1035953265735155812) (lf 58829979623499) (lf 58829979623499)) (node (lf 131957436235950) (lf 999913478834339920) (lf 131957436235950) (lf 131957436235950)) (lf 12886179975)) (node (node (lf 8338730055520019054755) (lf 123158188621920) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12396716465226540220432) (lf 1130494776270176282) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 16712130745) (lf 131954281341040)) (node (node (lf 12819226795) (lf 117661435084876) (lf 12819226795) (lf 12819226795)) (node (lf 66526426882133) (lf 1103490773510832196) (lf 66526426882133) (lf 66526426882133)) (lf 3408169) (lf 12214255640))))) (node (node (node (node (node (lf 155653) (lf 100061598367768) (lf 155653) (lf 155653)) (node (lf 12953444525) (lf 117661971955796) (lf 12953444525) (lf 12953444525)) (node (lf 66526963769429) (lf 1130517868967493702) (lf 66526963769429) (lf 66526963769429)) (lf 3260715)) (node (node (lf 352267) (lf 11544002666) (lf 352267) (lf 352267)) (node (lf 14161633475) (lf 8412679180088710447180) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 8191093040436098662420) (lf 15369789603) (lf 15369789603)) (lf 3391851)) (node (node (lf 47830836387863) (lf 11543593000) (lf 47830836387863) (lf 47830836387863)) (node (lf 99740291233317385788735498) (lf 1130488177992351752) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1974385) (lf 126454307012619)) (node (node (lf 6778298373) (lf 1008922876307046484) (lf 6778298373) (lf 6778298373)) (node (lf 132506252353743) (lf 1130511268944838682) (lf 132506252353743) (lf 132506252353743)) (lf 2007277) (lf 1035944471588290644))) (node (node (node (lf 1597575) (lf 116561118134296) (lf 1597575) (lf 1597575)) (node (lf 303125) (lf 15435874394) (lf 303125) (lf 303125)) (node (lf 16711950553) (lf 6051198663690790535176) (lf 16711950553) (lf 16711950553)) (lf 3342661)) (node (node (lf 918828891447050372) (lf 15033663584) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 15369674949) (lf 8412724220483030745172) (lf 15369674949) (lf 15369674949)) (node (lf 61029808136231) (lf 972878684648833046) (lf 61029808136231) (lf 61029808136231)) (lf 3391859)) (node (node (lf 1261056275853262868) (lf 117660629778472) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 121509793849541) (lf 1103472078054785036) (lf 121509793849541) (lf 121509793849541)) (lf 1666396739890462770) (lf 126453166161960)) (node (node (lf 56628540137507) (lf 918839889314283574) (lf 56628540137507) (lf 56628540137507)) (node (lf 14430134419) (lf 134702523793446) (lf 14430134419) (lf 14430134419)) (lf 3514795) (lf 136348502523994))) (node (node (node (lf 4630814725) (lf 1035944469373550616) (lf 4630814725) (lf 4630814725)) (node (lf 9076626847213796245654) (lf 16643981418) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338135) (lf 8781650052977196253192) (lf 6510338135) (lf 6510338135)) (lf 3391829)) (node (node (lf 1204243) (lf 1008922875233304660) (lf 1204243) (lf 1204243)) (node (lf 15503843527) (lf 8412724221582542372950) (lf 15503843527) (lf 15503843527)) (node (lf 2040039) (lf 972878685588357156) (lf 2040039) (lf 2040039)) (lf 3441023)) (node (node (lf 121506572181645) (lf 117653784674344) (lf 121506572181645) (lf 121506572181645)) (node (lf 1695823) (lf 1130496974890811412) (lf 1695823) (lf 1695823)) (lf 9224480056518695862450) (lf 100064618561590)) (node (node (lf 1342130966160039946) (lf 963870381855916086) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 9003002017000365523092) (lf 1130511270018580522) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211535) (lf 1117019159478976523))) (node (node (node (lf 581639) (lf 1080990361923141656) (lf 581639) (lf 581639)) (node (lf 12819284142) (lf 125357211287642) (lf 12819284142) (lf 12819284142)) (node (lf 123710025179345) (lf 828752500785184780) (lf 123710025179345) (lf 123710025179345)) (lf 3318163)) (node (node (lf 5704425491) (lf 1026943870812586080) (lf 5704425491) (lf 5704425491)) (node (lf 1777861) (lf 1080990361923141722) (lf 1777861) (lf 1777861)) (node (lf 7584211051) (lf 8191246172719034187814) (lf 7584211051) (lf 7584211051)) (lf 117656804573208)) (node (node (lf 2885984291) (lf 13691617356) (lf 2885984291) (lf 2885984291)) (node (lf 14966972619) (lf 1130507970141470742) (lf 14966972619) (lf 14966972619)) (lf 16712130775) (lf 15436177510)) (node (node (lf 3154468903) (lf 13691781196) (lf 3154468903) (lf 3154468903)) (node (lf 122609976631495) (lf 134704671424600) (lf 122609976631495) (lf 122609976631495)) (lf 3162395) (lf 136349911810072)))) (node (node (node (node (lf 286731) (lf 1080963973643681816) (lf 286731) (lf 286731)) (node (lf 12886327468) (lf 14227947604) (lf 12886327468) (lf 12886327468)) (node (lf 12691792317210438565912) (lf 1130522267282505802) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3473717)) (node (node (lf 1400971) (lf 954863187030343734) (lf 1400971) (lf 1400971)) (node (lf 55531042021443) (lf 8486529206778466173004) (lf 55531042021443) (lf 55531042021443)) (node (lf 1876069) (lf 972878684514615316) (lf 1876069) (lf 1876069)) (lf 3162479)) (node (node (lf 84023517546404981246148614) (lf 1572904) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 113263389532298) (lf 134702523547656) (lf 113263389532298) (lf 113263389532298)) (lf 16175194321) (lf 1105960)) (node (node (lf 94569074278532) (lf 1117018063457157220) (lf 94569074278532) (lf 94569074278532)) (node (lf 1080987069898670284) (lf 1130522264061280282) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 7449862207) (lf 1117009263874179083))) (node (node (node (lf 1335443) (lf 125357211287576) (lf 1335443) (lf 1335443)) (node (lf 34638307581975) (lf 125359358771296) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224209946) (lf 828744803935240200) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3260743)) (node (node (lf 647185) (lf 16107405424) (lf 647185) (lf 647185)) (node (lf 117111747289221) (lf 9150593983432754987092) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007335) (lf 8191327228716233981974) (lf 15504007335) (lf 15504007335)) (lf 3408249)) (node (node (lf 1270064574955216906) (lf 131954281152552) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 130306155323589) (lf 134702523580428) (lf 130306155323589) (lf 130306155323589)) (lf 2007251) (lf 1409163)) (node (node (lf 88859811120685952352403462) (lf 1008911881861857334) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933972254741) (lf 1103490771497566246) (lf 48933972254741) (lf 48933972254741)) (lf 3211529) (lf 1035951066443415563))) (node (node (node (lf 13221568645) (lf 117653784674328) (lf 13221568645) (lf 13221568645)) (node (lf 12886417590) (lf 963886881375436884) (lf 12886417590) (lf 12886417590)) (node (lf 123160269340878) (lf 6124985642184786214924) (lf 123160269340878) (lf 123160269340878)) (lf 3359063)) (node (node (lf 10134659219) (lf 1080980469271363668) (lf 10134659219) (lf 10134659219)) (node (lf 14564253893) (lf 9150593984532266614870) (lf 14564253893) (lf 14564253893)) (node (lf 136355549855972) (lf 7969930278730879074340) (lf 136355549855972) (lf 136355549855972)) (lf 100064618266635)) (node (node (lf 6375596059) (lf 123151745499176) (lf 6375596059) (lf 6375596059)) (node (lf 7449747535) (lf 1130512368053829652) (lf 7449747535) (lf 7449747535)) (lf 2023543) (lf 1080963975187660854)) (node (node (lf 94569476931722) (lf 9150548930943806783542) (lf 94569476931722) (lf 94569476931722)) (node (lf 52232775720983) (lf 1130522265135022122) (lf 52232775720983) (lf 52232775720983)) (lf 3326223) (lf 11544002584))) (node (node (node (lf 1630343) (lf 1277992) (lf 1630343) (lf 1630343)) (node (lf 1581241) (lf 1035951072483262560) (lf 1581241) (lf 1581241)) (node (lf 15101305041) (lf 936849886958714892) (lf 15101305041) (lf 15101305041)) (lf 3490145)) (node (node (lf 10182981044251920580612) (lf 1035953269090599012) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 14564335753) (lf 8855464099248444571744) (lf 14564335753) (lf 14564335753)) (node (lf 61030076833871) (lf 909831590682116158) (lf 61030076833871) (lf 61030076833871)) (lf 126452897726488)) (node (node (lf 12013838499) (lf 15302230116) (lf 12013838499) (lf 12013838499)) (node (lf 16040845519) (lf 1130514567211335702) (lf 16040845519) (lf 16040845519)) (lf 16577650871) (lf 1138794)) (node (node (lf 7449468967) (lf 15033958496) (lf 7449468967) (lf 7449468967)) (node (lf 8191327264458147414166) (lf 1130511271360757822) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195173) (lf 116553870016536)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14362001432) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466419) (lf 123159664394326) (lf 1466419) (lf 1466419)) (node (lf 14564384981) (lf 1130522267685158992) (lf 14564384981) (lf 14564384981)) (lf 3522871)) (node (node (lf 9887797105876965343236) (lf 1035927980323160118) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11953940561512599404548) (lf 963886874530332756) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 195719848296484) (lf 828752501456273430) (lf 195719848296484) (lf 195719848296484)) (lf 3342703)) (node (node (lf 117657878806662) (lf 737320) (lf 117657878806662) (lf 117657878806662)) (node (lf 44535388921925) (lf 1130512367248523272) (lf 44535388921925) (lf 44535388921925)) (lf 16175177937) (lf 12885229579)) (node (node (lf 1026915284114751620) (lf 12886392886) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5704933443) (lf 1103489671851704356) (lf 5704933443) (lf 5704933443)) (lf 3162371) (lf 117656804737110))) (node (node (node (lf 872488965) (lf 954875276826345496) (lf 872488965) (lf 872488965)) (node (lf 105015777091751) (lf 136354475212896) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305037) (lf 8191093033839028895752) (lf 15101305037) (lf 15101305037)) (lf 3195211)) (node (node (lf 1695883) (lf 123158188490848) (lf 1695883) (lf 1695883)) (node (lf 56630687883331) (lf 8855473099850629562452) (lf 56630687883331) (lf 56630687883331)) (node (lf 15503777959) (lf 828753601907441700) (lf 15503777959) (lf 15503777959)) (lf 3506553)) (node (node (lf 10403070090) (lf 1035940071326973992) (lf 10403070090) (lf 10403070090)) (node (lf 121509793800333) (lf 1103496267310956556) (lf 121509793800333) (lf 121509793800333)) (lf 2023635) (lf 125355869397092)) (node (node (lf 1035923583015338118) (lf 7822338321638029361206) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1531272257522401300) (lf 1130517866820010022) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3326217) (lf 1117015861950873696))) (node (node (node (lf 11074183301) (lf 1117010363385823256) (lf 11074183301) (lf 11074183301)) (node (lf 16644571321) (lf 117660629811286) (lf 16644571321) (lf 16644571321)) (node (lf 14967029966) (lf 7231790286609372577804) (lf 14967029966) (lf 14967029966)) (lf 3277145)) (node (node (lf 10403111059) (lf 1026938373254447190) (lf 10403111059) (lf 10403111059)) (node (lf 1712327) (lf 9150621006130030886998) (lf 1712327) (lf 1712327)) (node (lf 1630361895557480490) (lf 855785095410728998) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 10470121496)) (node (node (lf 15101075613) (lf 1117015860944044072) (lf 15101075613) (lf 15101075613)) (node (lf 6375989319) (lf 1130534358286712852) (lf 6375989319) (lf 6375989319)) (lf 8121147447) (lf 14227767307)) (node (node (lf 15906218155) (lf 8486511180285328752694) (lf 15906218155) (lf 15906218155)) (node (lf 103367511432038939215151126) (lf 138001461477438) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162391) (lf 116558702215192))) (node (node (node (lf 22541666230281) (lf 117658213859368) (lf 22541666230281) (lf 22541666230281)) (node (lf 5033746499) (lf 1080989267780304996) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 6124994653782087483412) (lf 6913040483) (lf 6913040483)) (lf 3424613)) (node (node (lf 954848892909928580) (lf 1080990364876013670) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1663051) (lf 1080987063388291168) (lf 1663051) (lf 1663051)) (node (lf 110620845065368920025317422) (lf 999907981276201030) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 136348502523928)) (node (node (lf 15235080355) (lf 16644407416) (lf 15235080355) (lf 15235080355)) (node (lf 62128917192781) (lf 1103512760656707606) (lf 62128917192781) (lf 62128917192781)) (lf 25233924214) (lf 125357211574372)) (node (node (lf 1564847) (lf 16107700336) (lf 1564847) (lf 1564847)) (node (lf 9076798001593970114710) (lf 1130522266477199422) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227943) (lf 116559775957016)))) (node (node (node (node (lf 1335429) (lf 15435874328) (lf 1335429) (lf 1335429)) (node (lf 12282388643) (lf 131955757547606) (lf 12282388643) (lf 12282388643)) (node (lf 16711885015) (lf 1130534362850115672) (lf 16711885015) (lf 16711885015)) (lf 3547567)) (node (node (lf 112711552835717) (lf 13691486284) (lf 112711552835717) (lf 112711552835717)) (node (lf 117111747289283) (lf 8855401042256591503444) (lf 117111747289283) (lf 117111747289283)) (node (lf 9003074083391570215076) (lf 855785094336987158) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457393)) (node (node (lf 13745439023113) (lf 16107044904) (lf 13745439023113) (lf 13745439023113)) (node (lf 114912724082885) (lf 1130534357481406472) (lf 114912724082885) (lf 114912724082885)) (lf 974899) (lf 117656804573224)) (node (node (lf 56627600613411) (lf 123157516910646) (lf 56627600613411) (lf 56627600613411)) (node (lf 5839151123) (lf 1103496268921569316) (lf 5839151123) (lf 5839151123)) (lf 3260675) (lf 1117010363385823243))) (node (node (node (lf 1409392645) (lf 1117004865827602456) (lf 1409392645) (lf 1409392645)) (node (lf 105015642742935) (lf 15435907174) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832738461) (lf 972878683709308936) (lf 14832738461) (lf 14832738461)) (lf 3211601)) (node (node (lf 113261375733894) (lf 1026932875696308300) (lf 113261375733894) (lf 113261375733894)) (node (lf 12027736550504384708614) (lf 1026938369496268886) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9076870067985174806694) (lf 855785095276511268) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3416479)) (node (node (lf 86322065875085) (lf 1008922871206674472) (lf 86322065875085) (lf 86322065875085)) (node (lf 8707800064226900869260) (lf 1130485979774369812) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2056371) (lf 12214951990)) (node (node (lf 162730472685604) (lf 7896161326730020814902) (lf 162730472685604) (lf 162730472685604)) (node (lf 119311307415701) (lf 1130534359494672422) (lf 119311307415701) (lf 119311307415701)) (lf 3260685) (lf 126450951569419))) (node (node (node (lf 1105927) (lf 123152416636952) (lf 1105927) (lf 1105927)) (node (lf 105565935550638) (lf 117660629942358) (lf 105565935550638) (lf 105565935550638)) (node (lf 193520556818520) (lf 7969660049559096819724) (lf 193520556818520) (lf 193520556818520)) (lf 3473755)) (node (node (lf 7748434236364146507923) (lf 1117010365802020950) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1630345) (lf 1080987063388209242) (lf 1630345) (lf 1630345)) (node (lf 15906676909) (lf 936849888703545382) (lf 15906676909) (lf 15906676909)) (lf 1138712)) (node (node (lf 15033958556) (lf 126450951569448) (lf 15033958556) (lf 15033958556)) (node (lf 14027448519) (lf 1130494776001740822) (lf 14027448519) (lf 14027448519)) (lf 7986798679) (lf 1138778)) (node (node (lf 15906218125) (lf 1035927976967716918) (lf 15906218125) (lf 15906218125)) (node (lf 135804653084887) (lf 134703731900490) (lf 135804653084887) (lf 135804653084887)) (lf 3293463) (lf 125354795368472))) (node (node (node (lf 9195012228) (lf 131951865233448) (lf 9195012228) (lf 9195012228)) (node (lf 15235326147) (lf 8265096220299510841420) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 7305649324896429572116) (lf 7181492323) (lf 7181492323)) (lf 3359079)) (node (node (lf 116558702747780) (lf 12886310952) (lf 116558702747780) (lf 116558702747780)) (node (lf 58829979639883) (lf 1080989262411546724) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080995317645164718) (lf 999917876880851032) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 112160656121932)) (node (node (lf 1351717) (lf 125357211877476) (lf 1351717) (lf 1351717)) (node (lf 12396716473473078771728) (lf 1130496975293464602) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 16711884985) (lf 136352327852152)) (node (node (lf 16040452267) (lf 125358016593996) (lf 16040452267) (lf 16040452267)) (node (lf 48934106603545) (lf 1130514570298343492) (lf 48934106603545) (lf 48934106603545)) (lf 3522857) (lf 105565330522136))))) (node (node (node (node (node (lf 286725) (lf 1008906378532012056) (lf 286725) (lf 286725)) (node (lf 16174669997) (lf 14227816532) (lf 16174669997) (lf 16174669997)) (node (lf 53332287332377) (lf 1130525565549002822) (lf 53332287332377) (lf 53332287332377)) (lf 3309867)) (node (node (lf 614411) (lf 131952939335792) (lf 614411) (lf 614411)) (node (lf 15235375299) (lf 1035940071327088716) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 828753600833699860) (lf 15504007363) (lf 15504007363)) (lf 3441003)) (node (node (lf 47832447000599) (lf 136350985551912) (lf 47832447000599) (lf 47832447000599)) (node (lf 113813212455107) (lf 1130493675550572552) (lf 113813212455107) (lf 113813212455107)) (lf 202317723713616) (lf 136349911810059)) (node (node (lf 10773348921001831055364) (lf 1026937274816561236) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15101206733) (lf 1130512368456482842) (lf 15101206733) (lf 15101206733)) (lf 2007261) (lf 1035944469373550603))) (node (node (node (lf 1204363) (lf 117660629778456) (lf 1204363) (lf 1204363)) (node (lf 169328146415636) (lf 868442) (lf 169328146415636) (lf 169328146415636)) (node (lf 1117015867454570708) (lf 6124985639985762959368) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3162439)) (node (node (lf 918828892453707914) (lf 15302099044) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 14295801989) (lf 8486511196778003169364) (lf 14295801989) (lf 14295801989)) (node (lf 13208400242012121219142) (lf 999900282413105174) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424627)) (node (node (lf 1261056275853246472) (lf 123158187999272) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 112713566560397) (lf 1130493675819008012) (lf 112713566560397) (lf 112713566560397)) (lf 2023669) (lf 9329000488)) (node (node (lf 56628540203047) (lf 954868686333313078) (lf 56628540203047) (lf 56628540203047)) (node (lf 1744981) (lf 138001058676774) (lf 1744981) (lf 1744981)) (lf 3547567) (lf 136347495645195))) (node (node (node (lf 9463472261) (lf 116555346771992) (lf 9463472261) (lf 9463472261)) (node (lf 9076653869361651826838) (lf 136355548954736) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376087639) (lf 5534689831825006821388) (lf 6376087639) (lf 6376087639)) (lf 3424597)) (node (node (lf 1543675923) (lf 1026937273742819412) (lf 1543675923) (lf 1543675923)) (node (lf 15503909063) (lf 8486511197877514797142) (lf 15503909063) (lf 15503909063)) (node (lf 1974501) (lf 999900283352629284) (lf 1974501) (lf 1974501)) (lf 3473791)) (node (node (lf 990878240020267148) (lf 1008923970718318632) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5436465227) (lf 134702523645972) (lf 5436465227) (lf 5436465227)) (lf 2040053) (lf 1008906381149601846)) (node (node (lf 10994736874783047434250) (lf 8412679167994082541622) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 9003002018649834291348) (lf 1130512369530224682) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3244303) (lf 131948912394251))) (node (node (node (lf 1122439) (lf 1117024657037197336) (lf 1122439) (lf 1122439)) (node (lf 12953575609) (lf 126456722931802) (lf 12953575609) (lf 12953575609)) (node (lf 15101321433) (lf 828753600296828940) (lf 15101321433) (lf 15101321433)) (lf 3375457)) (node (node (lf 1677893637) (lf 1035951070067343456) (lf 1677893637) (lf 1677893637)) (node (lf 14564237449) (lf 131948912394330) (lf 14564237449) (lf 14564237449)) (node (lf 7584211047) (lf 8191327237512327004198) (lf 7584211047) (lf 7584211047)) (lf 9060433944)) (node (node (lf 2886000675) (lf 14362706006) (lf 2886000675) (lf 2886000675)) (node (lf 16040714443) (lf 1103489670912180246) (lf 16040714443) (lf 16040714443)) (lf 16712130743) (lf 868359)) (node (node (lf 4228243499) (lf 14228652116) (lf 4228243499) (lf 4228243499)) (node (lf 135804653068487) (lf 134705074077790) (lf 135804653068487) (lf 135804653068487)) (lf 3195163) (lf 11543052312)))) (node (node (node (node (lf 286739) (lf 1572888) (lf 286739) (lf 286739)) (node (lf 16107552940) (lf 131955623329876) (lf 16107552940) (lf 16107552940)) (node (lf 12691900403601495457816) (lf 1130525565817438282) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3506485)) (node (node (lf 1663115) (lf 100066027847734) (lf 1663115) (lf 1663115)) (node (lf 55531042086981) (lf 1026932872340865100) (lf 55531042086981) (lf 55531042086981)) (node (lf 195719848542276) (lf 8191246162823429537812) (lf 195719848542276) (lf 195719848542276)) (lf 3211631)) (node (node (lf 84023517546408279781031942) (lf 13690830888) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 112163810721930) (lf 138001058430984) (lf 112163810721930) (lf 112163810721930)) (lf 1974511) (lf 1138728)) (node (node (lf 125355869642914) (lf 126455380787302) (lf 125355869642914) (lf 125355869642914)) (node (lf 1728595) (lf 1130525562596212762) (lf 1728595) (lf 1728595)) (lf 210014640652382) (lf 117656804606038))) (node (node (node (lf 1597587) (lf 12885770264) (lf 1597587) (lf 1597587)) (node (lf 65425170161703) (lf 126458870415456) (lf 65425170161703) (lf 65425170161703)) (node (lf 1558295504352788506) (lf 8191029983444245594120) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3293511)) (node (node (lf 647199) (lf 16644276344) (lf 647199) (lf 647199)) (node (lf 125908377182341) (lf 1026937270387376212) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911047) (lf 8781623039076013375510) (lf 16040911047) (lf 16040911047)) (lf 3424633)) (node (node (lf 10404368998033136959498) (lf 963882476215304232) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 114912724033677) (lf 1130507969470382092) (lf 114912724033677) (lf 114912724033677)) (lf 2007219) (lf 12886310919)) (node (node (lf 100617059360931) (lf 1026926280371372086) (lf 100617059360931) (lf 100617059360931)) (node (lf 1531272257522516036) (lf 1130512369261789222) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3227913) (lf 123154362876000))) (node (node (node (lf 10000375941) (lf 1008923970718318616) (lf 10000375941) (lf 10000375941)) (node (lf 136352328261814) (lf 1026937276158738516) (lf 136352328261814) (lf 136352328261814)) (node (lf 15034212566) (lf 6272559594774731063308) (lf 15034212566) (lf 15034212566)) (lf 3408215)) (node (node (lf 10403094675) (lf 1117009266290393172) (lf 10403094675) (lf 10403094675)) (node (lf 1630405) (lf 8486529212276024311894) (lf 1630405) (lf 1630405)) (node (lf 61030076604459) (lf 8191327236412815376420) (lf 61030076604459) (lf 61030076604459)) (lf 1138695)) (node (node (lf 4228112407) (lf 125351037190184) (lf 4228112407) (lf 4228112407)) (node (lf 5302214727) (lf 1130514567077117972) (lf 5302214727) (lf 5302214727)) (lf 991351) (lf 1116992772206690358)) (node (node (lf 95668988559498) (lf 1026920777310224438) (lf 95668988559498) (lf 95668988559498)) (node (lf 48934106488855) (lf 1130525563669954602) (lf 48934106488855) (lf 48934106488855)) (lf 3178773) (lf 100066027552792))) (node (node (node (lf 1122313) (lf 12886179880) (lf 1122313) (lf 1122313)) (node (lf 1597507) (lf 123158188081248) (lf 1597507) (lf 1597507)) (node (lf 15101272273) (lf 7674737324360576057356) (lf 15101272273) (lf 15101272273)) (lf 3514795)) (node (node (lf 117108525670547) (lf 125354795417700) (lf 117108525670547) (lf 117108525670547)) (node (lf 1712265) (lf 9150612004428334268512) (lf 1712265) (lf 1712265)) (node (lf 61030076833839) (lf 972881985465417790) (lf 61030076833839) (lf 61030076833839)) (lf 126450682494987)) (node (node (lf 15235063971) (lf 15436447846) (lf 15235063971) (lf 15235063971)) (node (lf 8781650092566125297862) (lf 1103496267982045206) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1117028512710705334) (lf 16644104312)) (node (node (lf 7449600047) (lf 15302393956) (lf 7449600047) (lf 7449600047)) (node (lf 9076798002144061571222) (lf 1130512370872401982) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3309861) (lf 125351036780568)))) (node (node (node (node (lf 1106053) (lf 737304) (lf 1106053) (lf 1106053)) (node (lf 450611) (lf 125358687682646) (lf 450611) (lf 450611)) (node (lf 136903762043093) (lf 1130525566220091472) (lf 136903762043093) (lf 136903762043093)) (lf 3211583)) (node (node (lf 9887797105876965343236) (lf 100066027978806) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11953940565910645915652) (lf 8265105231896812109908) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15369789605) (lf 8191093041535610290198) (lf 15369789605) (lf 15369789605)) (lf 3375473)) (node (node (lf 963870385950048390) (lf 15033172008) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 44535388921869) (lf 1130514566271811592) (lf 44535388921869) (lf 44535388921869)) (lf 1974481) (lf 112155286634507)) (node (node (lf 125355869642884) (lf 112162400469046) (lf 125355869642884) (lf 125355869642884)) (node (lf 5704933395) (lf 1103490771363348516) (lf 5704933395) (lf 5704933395)) (lf 3187075) (lf 117654858416139))) (node (node (node (lf 1409359877) (lf 1008918473160097816) (lf 1409359877) (lf 1409359877)) (node (lf 105015777091735) (lf 15301689444) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101304989) (lf 828753600028393480) (lf 15101304989) (lf 15101304989)) (lf 3244363)) (node (node (lf 1433735) (lf 125357211746404) (lf 1433735) (lf 1433735)) (node (lf 56630687948871) (lf 1080980466318524500) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407143526599) (lf 7305658340891777351716) (lf 131407143526599) (lf 131407143526599)) (lf 3539321)) (node (node (lf 10537361557) (lf 112157300195368) (lf 10537361557) (lf 10537361557)) (node (lf 130305886822541) (lf 1130517865075179532) (lf 130305886822541) (lf 130305886822541)) (lf 2023603) (lf 11543592971)) (node (node (lf 1035927981061849222) (lf 7896125297933001785398) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119311307530389) (lf 1130522264866586662) (lf 119311307530389) (lf 119311307530389)) (lf 3178765) (lf 1035953267681312868))) (node (node (node (lf 13221666949) (lf 123151745499160) (lf 13221666949) (lf 13221666949)) (node (lf 1564735) (lf 1008923977160851542) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 7305577262904345001996) (lf 1843297) (lf 1843297)) (lf 3342681)) (node (node (lf 12013723795) (lf 1035945572509204566) (lf 12013723795) (lf 12013723795)) (node (lf 14027382921) (lf 1026943867054456922) (lf 14027382921) (lf 14027382921)) (node (lf 16175177933) (lf 882806693175001126) (lf 16175177933) (lf 16175177933)) (lf 9060024344)) (node (node (lf 1573020) (lf 125351439925288) (lf 1573020) (lf 1573020)) (node (lf 7449731143) (lf 1130488178931875862) (lf 7449731143) (lf 7449731143)) (lf 974951) (lf 14362402902)) (node (node (lf 130303739125901) (lf 8855446061760190873654) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311441748167) (lf 134703329247300) (lf 119311441748167) (lf 119311441748167)) (lf 3211543) (lf 117658213859352))) (node (node (node (lf 9739988966106397196292) (lf 123155772080168) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 13356277955) (lf 126456722964582) (lf 13356277955) (lf 13356277955)) (node (lf 7181475939) (lf 828744804740546580) (lf 7181475939) (lf 7181475939)) (lf 3457381)) (node (node (lf 116558702747794) (lf 131951865233514) (lf 116558702747794) (lf 116558702747794)) (node (lf 58829174317131) (lf 1117015860944126048) (lf 58829174317131) (lf 58829174317131)) (node (lf 132507192058063) (lf 936859785516154954) (lf 132507192058063) (lf 132507192058063)) (lf 136347495104523)) (node (node (lf 12013887651) (lf 116561118855252) (lf 12013887651) (lf 12013887651)) (node (lf 62128917192721) (lf 1130534358420930582) (lf 62128917192721) (lf 62128917192721)) (lf 206716307161176) (lf 126456723202150)) (node (node (lf 1958063) (lf 16644571256) (lf 1958063) (lf 1958063)) (node (lf 1777753) (lf 1130525565012131902) (lf 1777753) (lf 1777753)) (lf 3260711) (lf 123156845821976)))) (node (node (node (node (lf 1597573) (lf 868376) (lf 1597573) (lf 1597573)) (node (lf 12282388627) (lf 136353804124246) (lf 12282388627) (lf 12282388627)) (node (lf 15101272277) (lf 1103512765488545886) (lf 15101272277) (lf 15101272277)) (lf 3178821)) (node (node (lf 112711552966797) (lf 14228357204) (lf 112711552966797) (lf 112711552966797)) (node (lf 14295867589) (lf 9150548947436481200212) (lf 14295867589) (lf 14295867589)) (node (lf 1892455) (lf 882806692101259286) (lf 1892455) (lf 1892455)) (lf 3482023)) (node (node (lf 48929945346069) (lf 16643981352) (lf 48929945346069) (lf 48929945346069)) (node (lf 121510062301387) (lf 1103463281961631756) (lf 121510062301387) (lf 121510062301387)) (lf 811091) (lf 123154362794024)) (node (node (lf 30239724216359) (lf 126456051843126) (lf 30239724216359) (lf 30239724216359)) (node (lf 14430150867) (lf 1130525563267301412) (lf 14430150867) (lf 14430150867)) (lf 3318163) (lf 126450683035659))) (node (node (node (lf 2483134469) (lf 963886874261880856) (lf 2483134469) (lf 2483134469)) (node (lf 7010591510958326464662) (lf 131956831289446) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 999900281473581064) (lf 1826911) (lf 1826911)) (lf 3244369)) (node (node (lf 1140957193) (lf 1035940074951065676) (lf 1140957193) (lf 1140957193)) (node (lf 12027736550504854511622) (lf 1035945568885227606) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1892581) (lf 891813892295540772) (lf 1892581) (lf 1892581)) (lf 3359103)) (node (node (lf 10537312397) (lf 1026937269984591912) (lf 10537312397) (lf 10537312397)) (node (lf 8707854109071898132620) (lf 1130488178797658132) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1859795) (lf 918834388870463542)) (node (node (lf 1400875) (lf 8412670160794827784246) (lf 1400875) (lf 1400875)) (node (lf 9003002018649834406084) (lf 134702523826218) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3293453) (lf 1080990363466727526))) (node (node (node (lf 73735) (lf 1080987063388209176) (lf 73735) (lf 73735)) (node (lf 12886466742) (lf 1080981571198910550) (lf 12886466742) (lf 12886466742)) (node (lf 193520556769360) (lf 8191020978444014092300) (lf 193520556769360) (lf 193520556769360)) (lf 3490139)) (node (node (lf 1220629) (lf 126454307012698) (lf 1220629) (lf 1220629)) (node (lf 14564335813) (lf 1117015860944044122) (lf 14564335813) (lf 14564335813)) (node (lf 15906480301) (lf 972878685722574886) (lf 15906480301) (lf 15906480301)) (lf 12886007832)) (node (node (lf 1835200) (lf 1026920782142144566) (lf 1835200) (lf 1835200)) (node (lf 14966989007) (lf 1130496975025029142) (lf 14966989007) (lf 14966989007)) (lf 7986798647) (lf 15301640203)) (node (node (lf 130303739076749) (lf 8855473083357955145782) (lf 130303739076749) (lf 130303739076749)) (node (lf 122610110881943) (lf 138002266783818) (lf 122610110881943) (lf 122610110881943)) (lf 3326231) (lf 126454307012632))) (node (node (node (lf 1138699) (lf 1409180) (lf 1138699) (lf 1138699)) (node (lf 13624729795) (lf 8486457149184428113996) (lf 13624729795) (lf 13624729795)) (node (lf 7181459523) (lf 7453223277486374420500) (lf 7181459523) (lf 7181459523)) (lf 3408231)) (node (node (lf 30238247673875) (lf 11543461928) (lf 30238247673875) (lf 30238247673875)) (node (lf 58829979607107) (lf 1080990361923174502) (lf 58829979607107) (lf 58829979607107)) (node (lf 131957436039342) (lf 8191291226307494019142) (lf 131957436039342) (lf 131957436039342)) (lf 116558702633044)) (node (node (lf 2751766563) (lf 12886311018) (lf 2751766563) (lf 2751766563)) (node (lf 14027448525) (lf 134702523695130) (lf 14027448525) (lf 14027448525)) (lf 1121531563521802424) (lf 112159514902604)) (node (node (lf 12819226791) (lf 126457528238156) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769431) (lf 1103512763743715396) (lf 66526963769431) (lf 66526963769431)) (lf 3162411) (lf 918834384642424856))))) (node (node (node (node (node (lf 548869) (lf 1035927976698888216) (lf 548869) (lf 548869)) (node (lf 16174817455) (lf 123159530176596) (lf 16174817455) (lf 16174817455)) (node (lf 66526426865689) (lf 1130534361642156102) (lf 66526426865689) (lf 66526426865689)) (lf 3326251)) (node (node (lf 1155211) (lf 12215091254) (lf 1155211) (lf 1155211)) (node (lf 1613893) (lf 112157300310092) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 7969741118750436147220) (lf 15504007331) (lf 15504007331)) (lf 3457387)) (node (node (lf 84022336846697872777953286) (lf 954863182198259752) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 927853687049044106) (lf 1130494775062216712) (lf 927853687049044106) (lf 927853687049044106)) (lf 24696987758) (lf 100059182333959)) (node (node (lf 125905692565667) (lf 11543593050) (lf 125905692565667) (lf 125905692565667)) (node (lf 16174948557) (lf 1130514567479771162) (lf 16174948557) (lf 16174948557)) (lf 1941725) (lf 116555346771979))) (node (node (node (lf 1335435) (lf 12885639192) (lf 1335435) (lf 1335435)) (node (lf 1499191) (lf 16107044954) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 828743704423596040) (lf 52232909840411) (lf 52232909840411)) (lf 3211591)) (node (node (lf 253969) (lf 15436316774) (lf 253969) (lf 253969)) (node (lf 15369543813) (lf 1008922871877861460) (lf 15369543813) (lf 15369543813)) (node (lf 13208400242012121219110) (lf 7305766419586253045782) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3252619)) (node (node (lf 1269787) (lf 125357211287592) (lf 1269787) (lf 1269787)) (node (lf 121509793849485) (lf 1130494775330652172) (lf 121509793849485) (lf 121509793849485)) (lf 2056437) (lf 131950455947304)) (node (node (lf 88858040197222780681601030) (lf 963875885588070454) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933972369429) (lf 1130507971215212582) (lf 48933972369429) (lf 48933972369429)) (lf 3383707) (lf 1026943869403299936))) (node (node (node (lf 10000343173) (lf 1080980466318344216) (lf 10000343173) (lf 10000343173)) (node (lf 9076653868811560468630) (lf 1026932878112227404) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105784551419033653416149022) (lf 5682263784414951669772) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3473749)) (node (node (lf 1812111379) (lf 1035944472997576788) (lf 1812111379) (lf 1812111379)) (node (lf 8486466157489704943750) (lf 1008923971389489238) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2040037) (lf 1071957877390688292) (lf 2040037) (lf 2040037)) (lf 3506559)) (node (node (lf 2080595991) (lf 1026938369496236072) (lf 2080595991) (lf 2080595991)) (node (lf 5436465223) (lf 138001058529300) (lf 5436465223) (lf 5436465223)) (lf 2007269) (lf 1026920779659116598)) (node (node (lf 783720904639398026) (lf 8486466144289054965814) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1761367) (lf 1130514568553513002) (lf 1761367) (lf 1761367)) (lf 3260687) (lf 1117024658043895920))) (node (node (node (lf 1237127) (lf 11544002600) (lf 1237127) (lf 1237127)) (node (lf 12953575609) (lf 131954281152602) (lf 12953575609) (lf 12953575609)) (node (lf 15101321425) (lf 882806691430170636) (lf 15101321425) (lf 15101321425)) (lf 3408225)) (node (node (lf 5704458261) (lf 123155772162144) (lf 5704458261) (lf 5704458261)) (node (lf 1613961) (lf 8486529217773582450784) (lf 1613961) (lf 1613961)) (node (lf 62129856897071) (lf 8781650069469870669862) (lf 62129856897071) (lf 62129856897071)) (lf 9328869400)) (node (node (lf 11208532131) (lf 1409114) (lf 11208532131) (lf 11208532131)) (node (lf 14966972615) (lf 1103490770423824406) (lf 14966972615) (lf 14966972615)) (lf 16577781975) (lf 1106026)) (node (node (lf 7449468971) (lf 14362869846) (lf 7449468971) (lf 7449468971)) (node (lf 122609976533143) (lf 138003608961118) (lf 122609976533143) (lf 122609976533143)) (lf 3244315) (lf 327704)))) (node (node (node (node (lf 548883) (lf 13690830872) (lf 548883) (lf 548883)) (node (lf 16107700398) (lf 136353669906516) (lf 16107700398) (lf 16107700398)) (node (lf 12691900407449987498008) (lf 1103512764146368586) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3522869)) (node (node (lf 1155085) (lf 1008906382558887990) (lf 1155085) (lf 1155085)) (node (lf 55531042021381) (lf 1035940071595622476) (lf 55531042021381) (lf 55531042021381)) (node (lf 195719848542244) (lf 7674755343157132083220) (lf 195719848542244) (lf 195719848542244)) (lf 3285391)) (node (node (lf 118209782145171) (lf 14227767336) (lf 118209782145171) (lf 118209782145171)) (node (lf 113263322349706) (lf 1130507969201946632) (lf 113263322349706) (lf 113263322349706)) (lf 16175194321) (lf 12885229575)) (node (node (lf 1026915284114751620) (lf 1080990365949755494) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5839167571) (lf 1130534358689366042) (lf 5839167571) (lf 5839167571)) (lf 210014640652350) (lf 1026938371845161046))) (node (node (node (lf 1597603) (lf 131954281152536) (lf 1597603) (lf 1597603)) (node (lf 11437512784544503578646) (lf 15033253984) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12765570287405265141786) (lf 6125057697579801018376) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3342663)) (node (node (lf 81605370723245044590002182) (lf 116561118724180) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8412670172895966150788) (lf 9150611997831264501844) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911015) (lf 8781650060673777647638) (lf 16040911015) (lf 16040911015)) (lf 3449251)) (node (node (lf 10470252682) (lf 1008918473160097832) (lf 10470252682) (lf 10470252682)) (node (lf 121510062301325) (lf 1130512367516958732) (lf 121510062301325) (lf 121510062301325)) (lf 2056439) (lf 12886310923)) (node (node (lf 127005875298467) (lf 1035933479626129462) (lf 127005875298467) (lf 127005875298467)) (node (lf 1531272257522515988) (lf 1103492970520854566) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3260681) (lf 123152416636939))) (node (node (node (lf 11074117765) (lf 1035945568885194776) (lf 11074117765) (lf 11074117765)) (node (lf 16644513974) (lf 116561118314580) (lf 16644513974) (lf 16644513974)) (node (lf 15034212558) (lf 828743704692031500) (lf 15034212558) (lf 15034212558)) (lf 3178841)) (node (node (lf 12013707411) (lf 117658213892182) (lf 12013707411) (lf 12013707411)) (node (lf 13356277897) (lf 1026938369899003990) (lf 13356277897) (lf 13356277897)) (node (lf 1630363545429098570) (lf 8781623046772594769956) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 136348502523915)) (node (node (lf 6375596055) (lf 7114276904) (lf 6375596055) (lf 6375596055)) (node (lf 6375989323) (lf 1130517865612050452) (lf 6375989323) (lf 6375989323)) (lf 8121147495) (lf 1572875)) (node (node (lf 11611234469) (lf 100062672404534) (lf 11611234469) (lf 11611234469)) (node (lf 52232641372183) (lf 1130534359763107882) (lf 52232641372183) (lf 52232641372183)) (lf 3195157) (lf 1277976))) (node (node (node (lf 22541129293829) (lf 112160655638568) (lf 22541129293829) (lf 22541129293829)) (node (lf 4765294659) (lf 1035953271506518116) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976714764496) (lf 7969903243938975268876) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3375461)) (node (node (lf 117108525670533) (lf 1080989265364385892) (lf 117108525670533) (lf 117108525670533)) (node (lf 1777801) (lf 1035951066711900256) (lf 1777801) (lf 1777801)) (node (lf 7449960527) (lf 909834889216999492) (lf 7449960527) (lf 7449960527)) (lf 9060565016)) (node (node (lf 11476983971) (lf 1409130) (lf 11476983971) (lf 11476983971)) (node (lf 1712209) (lf 1130517865746268182) (lf 1712209) (lf 1712209)) (lf 2039929) (lf 117660630179926)) (node (node (lf 1433771) (lf 15436611686) (lf 1433771) (lf 1433771)) (node (lf 9076770979996205891734) (lf 1130514569895690302) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162407) (lf 1409048)))) (node (node (node (node (lf 1138821) (lf 15033171992) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 126458199326806) (lf 417827) (lf 417827)) (node (lf 15101272279) (lf 1130534362313244752) (lf 15101272279) (lf 15101272279)) (lf 3309887)) (node (node (lf 95118293049477) (lf 1080963976596946998) (lf 95118293049477) (lf 95118293049477)) (node (lf 14295802051) (lf 8412679184486756958292) (lf 14295802051) (lf 14295802051)) (node (lf 15906676933) (lf 828753600967917590) (lf 15906676933) (lf 15906676933)) (lf 3408241)) (node (node (lf 117659959222406) (lf 15435874344) (lf 117659959222406) (lf 117659959222406)) (node (lf 42336231399437) (lf 1130517864806744072) (lf 42336231399437) (lf 42336231399437)) (lf 974947) (lf 116557292929064)) (node (node (lf 1368103) (lf 117659958689846) (lf 1368103) (lf 1368103)) (node (lf 6107619411) (lf 1130512369127571492) (lf 6107619411) (lf 6107619411)) (lf 3195139) (lf 1080981567373705302))) (node (node (node (lf 2483101701) (lf 1035940071326973976) (lf 2483101701) (lf 2483101701)) (node (lf 101717107859607) (lf 131956697071716) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832804045) (lf 8191102041038283653128) (lf 14832804045) (lf 14832804045)) (lf 3293515)) (node (node (lf 1695879) (lf 126456723374182) (lf 1695879) (lf 1695879)) (node (lf 12027664488512300269574) (lf 1117009263874359380) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 135805726941383) (lf 7969741127546529169444) (lf 135805726941383) (lf 135805726941383)) (lf 3187075)) (node (node (lf 10537361549) (lf 1080976068271767592) (lf 10537361549) (lf 10537361549)) (node (lf 8707854109071898132676) (lf 1130525561656688652) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2056419) (lf 136350985551883)) (node (node (lf 1035927981531652230) (lf 8412634131997808754742) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 117112149942421) (lf 1103503965637296166) (lf 117112149942421) (lf 117112149942421)) (lf 3195149) (lf 1035953265466703883))) (node (node (node (lf 13221798021) (lf 131948912263192) (lf 13221798021) (lf 13221798021)) (node (lf 1432179319744348190) (lf 1026938375670366294) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 53332690018385) (lf 7453151215494289850380) (lf 53332690018385) (lf 53332690018385)) (lf 3391835)) (node (node (lf 14161207443) (lf 117658214023254) (lf 14161207443) (lf 14161207443)) (node (lf 1777863) (lf 1035951066443415642) (lf 1777863) (lf 1777863)) (node (lf 16175177901) (lf 891813892429758502) (lf 16175177901) (lf 16175177901)) (lf 100064618266648)) (node (node (lf 1835164) (lf 1080989262411497512) (lf 1835164) (lf 1835164)) (node (lf 7449862223) (lf 1130493676490096662) (lf 7449862223) (lf 7449862223)) (lf 974935) (lf 1106010)) (node (node (lf 11611185293) (lf 8486529194683838267446) (lf 11611185293) (lf 11611185293)) (node (lf 119311441748119) (lf 134703463465030) (lf 119311441748119) (lf 119311441748119)) (lf 3227927) (lf 10469720088))) (node (node (node (lf 9740061023700435124228) (lf 125354795368488) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 13624713411) (lf 131954281152618) (lf 13624713411) (lf 13624713411)) (node (lf 6778806339) (lf 6051225691885624573972) (lf 6778806339) (lf 6778806339)) (lf 3506533)) (node (node (lf 116558232961156) (lf 100067101294632) (lf 116558232961156) (lf 116558232961156)) (node (lf 58829040083011) (lf 9150666047623862812768) (lf 58829040083011) (lf 58829040083011)) (node (lf 131957436235982) (lf 972891881070067792) (lf 131957436235982) (lf 131957436235982)) (lf 100066028216374)) (node (node (lf 15235113123) (lf 117660630483030) (lf 15235113123) (lf 15235113123)) (node (lf 12396644407632502292496) (lf 1130493676758532122) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 25233924184) (lf 126456722931723)) (node (node (lf 11745452199) (lf 116561923440716) (lf 11745452199) (lf 11745452199)) (node (lf 53332287348821) (lf 1130534361105285182) (lf 53332287348821) (lf 53332287348821)) (lf 3309863) (lf 125355869110296)))) (node (node (node (node (lf 1204359) (lf 16107044888) (lf 1204359) (lf 1204359)) (node (lf 417829) (lf 15033172058) (lf 417829) (lf 417829)) (node (lf 136904298930389) (lf 1130534363252768862) (lf 136904298930389) (lf 136904298930389)) (lf 3195205)) (node (node (lf 774704907278172292) (lf 14362574934) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 15369609413) (lf 1008922871206723668) (lf 15369609413) (lf 15369609413)) (node (lf 56631493189671) (lf 909828289865531414) (lf 56631493189671) (lf 56631493189671)) (lf 3506545)) (node (node (lf 48929945346057) (lf 112163071557672) (lf 48929945346057) (lf 48929945346057)) (node (lf 130306155323595) (lf 1130484879725854732) (lf 130306155323595) (lf 130306155323595)) (lf 811059) (lf 125353386082344)) (node (node (lf 56628003282983) (lf 12214681654) (lf 56628003282983) (lf 56628003282983)) (node (lf 14295916739) (lf 1130534359360454692) (lf 14295916739) (lf 14295916739)) (lf 3350935) (lf 7114276875))) (node (node (node (lf 4630618117) (lf 116554273030168) (lf 4630618117) (lf 4630618117)) (node (lf 9076653869361651925158) (lf 136354877866086) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690034775) (lf 8191246156226359771144) (lf 53332690034775) (lf 53332690034775)) (lf 3342673)) (node (node (lf 5435957261) (lf 112160655884364) (lf 5435957261) (lf 5435957261)) (node (lf 98531217821735768159698950) (lf 1080981565830021206) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712081639) (lf 909828290805055524) (lf 16712081639) (lf 16712081639)) (lf 3383707)) (node (node (lf 14832345237) (lf 1080980466318344232) (lf 14832345237) (lf 14832345237)) (node (lf 8707854107422429315212) (lf 1103472078591655956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1859763) (lf 954863185621057590)) (node (node (lf 1342097980609806346) (lf 8486457137089800208438) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 9003002018649834406036) (lf 138001058709546) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3326221) (lf 1080990361923141643))) (node (node (node (lf 188423) (lf 1117015860944044056) (lf 188423) (lf 188423)) (node (lf 12886466734) (lf 1117010368217940054) (lf 12886466734) (lf 12886466734)) (node (lf 123710025212121) (lf 8781316788803793485836) (lf 123710025212121) (lf 123710025212121)) (lf 3211615)) (node (node (lf 1677893651) (lf 10469851226) (lf 1677893651) (lf 1677893651)) (node (lf 1712325) (lf 1035953265466703962) (lf 1712325) (lf 1712325)) (node (lf 1957999) (lf 999900283486847014) (lf 1957999) (lf 1957999)) (lf 112159246352408)) (node (node (lf 1335331) (lf 1035927981396901942) (lf 1335331) (lf 1335331)) (node (lf 16040730831) (lf 134702523662358) (lf 16040730831) (lf 16040730831)) (lf 7986667575) (lf 15301959780)) (node (node (lf 1062944631225090188) (lf 9150620988537844842550) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 135804250415303) (lf 134704134553680) (lf 135804250415303) (lf 135804250415303)) (lf 3408153) (lf 10469851160))) (node (node (node (lf 106507) (lf 125355869569124) (lf 106507) (lf 106507)) (node (lf 14161600707) (lf 8855392030659290234956) (lf 14161600707) (lf 14161600707)) (node (lf 15504023779) (lf 7674584206371291693076) (lf 15504023779) (lf 15504023779)) (lf 3424615)) (node (node (lf 47830433718291) (lf 123156845821992) (lf 47830433718291) (lf 47830433718291)) (node (lf 99739700883462732043010058) (lf 1130480481410842632) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080995317645164718) (lf 8781623065464292442182) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 116558702665812)) (node (node (lf 6778298403) (lf 131954281644144) (lf 6778298403) (lf 6778298403)) (node (lf 132505178595533) (lf 138001058578458) (lf 132505178595533) (lf 132505178595533)) (lf 2056429) (lf 963886877550231636)) (node (node (lf 16040452263) (lf 13691076684) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348761) (lf 1130534361507938372) (lf 53332287348761) (lf 53332287348761)) (lf 3195179) (lf 954863182198259736))))))
set_option maxRecDepth 524288 in
private def p24695 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x82a71fc515171137de04381d71bed38f60248d329c4b38fc5bf82531c4a38f45814e259c7e094c40e81211c4938f606e85810a4e14e471a8d8508420efa71ac0651b7f36fc03d4e258af62e2a6cfc16f03ee07326c2c7df01ce23225a0cb710b162dd259dc1f103611d9e0578d8500e904be3b38b41025e2d546cf8b41025e2d544f885810a4e14e47128b8d167628bc22683dd077e2e2c50584051039389651289f1088228bc59dc153115128660fa8e28825f1dac09781351682361c2c085270a722cec1df8a19049e38d250cca25082a107c50c844d1c492cee5058d8716822cec073881c9adb0e442038d6c8b47168c3244d7d83e235f26a6cd4d08b52d064cf8e3d045627c45a08e3f84d62dfa5a0c76b1682033409a8130968338fc5a087670ed62894099812f0056054c0d88a2f017211042278b509c7f267c40e810514321604293853901ba039c5058413077d38f671e8bd304d6092a71ec1f304c5195e35d86569c77116c6a685748d5b1abc3564e398b9202ba71bcb811b0e2d8a71acb611b0e2dfa321c6bb0c8538ce5bc8b810a7614bc5aa82470456267a718c26516fd16462ab84430b2138be5f7835117ed38b60158d768277022409d4e2b811200cc01a8b2d169204ee066813b026138a61af850b8a1613f22e7c5cf0d7216aa713cb7b099a2e1a690cd211605372e1af80ba9b6f017c5e68bc51b96053c6db4e25888a2dc2711c23504c538860668d769b83140426084fc9b1b019c6c645f5803201ea278cdc100c2171c2fa80af09e206aa70fcbc71a862f1270ec30b1c060c4470dc033012538660b284a30355385e35385f29c2b059426681c09c272d745a18b091c23046c0834e0f9b7e00646bb4e0d8d4e16b2705c4cd176138261a583571766347c5dc4e0780be02bc6e2810c9c0b11b40ae4e03811a350c1858b2f0642300a6d0c53b0a5e368412182629c032ec42518c008b6f1ae42db4dff96f22e1c2518d43170917f62fe81c49bfb34243374dfb9806264460a4df9891e36662918d990cdd37de027809e9beb020c03081651bb207042f88df38d7217fa6f8c0611bb126461b38990931f138c4c74def815e37b60498deb8b821adc2da4de9810e011404f4de789c628ea6dfc581008a011c0a245958066167403b81a90b5200442ca86250571365e1ac8d968bdf0d441aa8c008b3f18bc057859f0b9516762f785f70b2a16742d4862d1b7d16662cc8de58b8a02ba6f1c0af0b8217142ca85990b5218a46dfcdbf00ed378605782b90b8a377e35386289bbb17dc331862c9bb701840318bac9bb305940d44d97810e365a6ebc273079e0afa6eac4a30571374e01581cc9ba3054c227499187ce114a4c7c98f09d226426e7cd43180937362eb81069b97030c0648d7716f53726023807a9b87370c0574dc78d4e175a6e2c5d70d4e17126e1c5c71b8312c40834dbf800e0ae26dec08101062dea6c1c087027a360a6ddc6b70ba536e6034807a9b0b36142d44db7879e04322f4c68f0bd136d6132823304b9368e09b8da29b671adc2f74db18d721792694c3111a860c941908c0717fe305c031834704de36b460f8363089e114c22a83c71a5136be35b86249b5b0d1c031814b015e17042e285950b3218e43148377087e0ada6d5c5e51b531ae42e14da783e63696134825e9b4702240974da184ce097a6cfc0cb022136762ec868f0be9366e35c85ce9b331afc3504d9786420c2a69dc08d1a7536562ce85f69b27011403d4d918d82363e35d86829b1b08d408841958bee02bc2ce85c8831b063400d81949b1708d46c4c26704b9361e04480d30265361635b85c09b07013404f4d8186a60d3c6bfcc071a8630426bec16703611a6e03481fd02ce06ca2d0c5a10d3535ee00e802f031535e62c085390a4e0a8c1de4d77811204ca685c54d1a15169e35e85a70d5235d62a685729ae71af42d386a90ae5184e2a4829d086e0ef22d2c5a50c2535c62a484150af935be0b881730a8535b61d786490aea168e2d186b29ad715342c84d698d56182635d86089acf15942a282490af935962a685748cd3116c1c786691ac719141d746118d7e18426b0c391075d357e082822e8d4b1a9429146458d5e19122f0c5a30bc13576320864b8d7e192a6adc20701753566015802d0911355e2af83ff020a0f4a6aac5370a52345a6a9c43709b20aa419b4d518522004c30e86b70b251a562c685050d7a1afc34a4d4f8ae211646a6c6ad0d5e19a26a5c38f075935261f383e301b5351e21881569a8b033c078430784fa0c1a6a1c08d06c209f41874d41819603c2001c0f100560642000c007000600041a383cd056e042469fc62b09631a3c2ec44a9895212c42a14d3d82d605b42a14d3b86c60c3a69cc563089934de1b580ba9a6b0d742254d3380ca01ea698c0cb01e534be21983409a5b13742c44d2b84d6083a694c2b71a4f0ddc692c6250d6e18e21f8c1f509fd0c1e0468361060d0fae1f8853307d5348e23585889a432c542138b1885930b241f54d1d811a09dc68e4d1f88ce0d742274d1d86360d641834d1b8aa610242ba4d198a7214ac68bc43b0b1134562b9848f1a271aac338c6bb0ce1344629c852b09ba10cc2c44d0f870202ea686c54d0976137c685c5730b1e1aa4684c6bf0d79341e2a884010ae934161cf83a10061340e21f83970851) (q (ReplayFast.packedGroup 6 0x388e1ac8eba973f0174046844508820adc1bb826d06220c322cccb9f0b3234a67218e528b3316640f785991b5a2e7c5fb8ec51d5e34a473c81eb1b6f097c1328ba49a5302340e6802f061a0c440b48d431b02052c040805d015e170435b85b51c36392c6944bf79b4e2fda2cccb9f1d8a350c6d68d810296020402e8bcf17422f040f58e231d5e16646db4e23973e07cc5e04db78bae098c1138db716ba388c5df4b9f973e07bc6d68e5a973f3b146d68eaf173e390c72d4eaf811a02f40608eaf039a008405d83591c962cd25cfcdad04aa39e47628d810296020402e80af0b821adc2da858b173d34a65938b2f164a128c0dc8de2973f02340408bcf039a00bc0b4830d173e0c446948037012a2ce2762c4271d9e3b140f98bee9d8b109c6d68ec49d9f36b42138ecf18213b561358bdc9d9f162c765cbef04be09945ee4ec58b1630426d6cdad03ea3af26d6c1f51c5207d46d68c151d8a3b2c5e68ecf02923b4a767cdad181a3b3c769cda717e93b461a2805d04e60ae2767c501093a0d14060808100ba079405785c30b8a1ae435385e50bfe18a47428ecd095a3012766c05d05713b2e0458ec9839a008405d4ec59b5a303460a8ec517ea097c6d68ec784ca2f9a762cdad06d2301413980b3068a0304040805d02922e745e681e5015e17042e185c50d6e1ae435386390bfe18a415c849d09f2140c1bc8e7785f2070a5cec05d1b3e07345dc816903d239dc5ce4dad83ea36b2761c63906f136b66e08dad084e0d9475fcda717dd36b67148dad1d7b02341b28ebb9d7a0c3a6d6cdad03ca3aec213814b010201747518c09019203041a48daa9b5b109c0a580811d7e36b4046836500460c3a75dce291d753b0604680ba9d77019c6d681e51d76109c0a5808100ba30240608349015e17042e286b70d4e18e43148ec109fa1404281849d1d8612b46004ec38692030402e837b087e0af2760c081084e3024060814b00ba0d2405785c50d4e18a42e186b90bfe019c1b48c011cbf397c0df4eb7878e044a72fc05d02be00440b282b91cbe2ec26d6c4270296020475f8eb71b5a387a75fcc0906922e6275ec02301753aee046836501753ade04581fb039a00bc1b2830e9b5b0d4c2138081173202341b2830b061e0c441368eb71b5a02ec0fd8bc8973301745e38c090116367c0fd80c117313ae61af81fb0a1536b604080c11b593ade0f080ba973307345d8816903d22e6473bc0af037200dc73b450f89fa12e42878c029d6b307c1e78b749d672cdc6cb8c149d632ce46cb8c169d4b3a946084e7d97ea2fc459684271cf93abe5e68b291792109c6cb8bc69d5b02bc2e186b90bca04aa755cb6316d63a141814ea980ba001c03a4e658b163992753ce971781172e2e580ae9d4b162c6064ea396e2109c5b54ea1980e162c6024e9f96ea0d445b54e9d9d3a07940f38bed09722fda74ece4317822f1425c8e609d33398474c4e9b97da2fd46a1842717dd3a665e081e717ed2d066de812d01922d0274bce8b179d3a56188830a9d270c441bb4e9182360422747c1b7044e095a746c1971c4e2e3a181c4cd06053a2e2c58bcc9cc307947304e899c1a18f2743c4cd03853a160f2800f002204b417e81c49bc701746f14e839a863032740c3cf1c0d37363538dcc8bdf17bc603834d182139fe2e080ae9cfb365c5f74e7b9a862fb273cce7903d607b45d34e79977607a45fb4dcf9b9e303273bc5c10d6e16a403b4e758b162f020cac195035139ce2668a249ce313345e046a38d761a8c2914e6f82ca06fa736c515041d39ae1e38455089939a65e781cb173d399e02e8074897312e42804e65899a3032731c05d007201d2730c1ed179d397e24e81b29cbb12bc2804d8186ae360272dc58b179d396628a820c8bcf371c2f34da9802602bc6d485968b9302bc2e481bf1caf198c3024e558a1a13e2729cda71781072e0b481ca8c431a9c3104e518a1a34aa727c6190c5d3936286820e9c97021c0e881c89c9307d46e04d41827a35026f5cdeb015d391e2e180ae9b5702bc6d581289c8b09ac1294e438116367a0e5c08b039e072a720c0cb1c7f019c0884e3180ba02f404880751c4b38342dc4d7d80d235f256fc1f304bd2a2e56f82f9151529e61c883ac8bf7020c0df4197923204bc712815b1c5a361c29d852f1aee007c6d38241048e065c13581f1041e06cc25f81bb0bf6186c35a8d7514f138960ad808902f6368c6bb802b12de15fc0ef8b3d83de07320adce25167a056c5bfc0651b91056e581815b1c62056c097853b0a5e2dfc719c26b04812e2e2c58b8c96ff056c097853b0a5e2dfc345c26b047d056e097815b1b4e1a2c5bf853b0a5e08fc2bd825296ff04bc11b8b7e8d1724640ad8da7103a01c40398e25167a38cc0f8820f0a0605740aa845508da119409e8b89171a2c841a4837b00fe02442dec63f038318642df415b9b4e2e2c7128b3d1232160429385391702056c5bc8e33037207a40658b7700a603dc1de8499031a06440eb81cf02be2c845bd8dbd017a00cc0e080910b5b181433185bc82b7017409781f11c8238fc0ad8075023e2dfc11b8b5482b716b4353863d0b521adc34581f100d2389459e857f041e082c28185150a1a2e245c781ed06960dec2798455093a06cc0b3816f02b604f40ef4e3f818238fc1074e41806600dc5908b7703ae) (ReplayFast.packedGroup 6 0x302c064811f021217643478603182607fc608834b179507fe0ff84b898270d0c0f28bb102ca07142778e4918210bee2cc8e291cee0d1417d834308a610f476283d91a3e2074759811f182539de1a68347179538a62e481e502921664040805d015e170c2e286b90d4e17fc2eb8e291cee3974600899106ce2dac22980c9078e0f64084811f181539de71485c903ca02040a4805d015e171435385d70b32397c74386bb1ced3a1e72f8453078e01746038e8707b20324084811f183539de2cc8e5f08a60f1c2e481e50102052402e80af0b8a1a9c2eb8bb5166e39dc7434eb39bf62dba73bc1f51ced3a1e603899116e92cde0a48081166d39de72f82550a7614bc6e08c0700d6264475c824716ea08ac39d4e5f86ce0dac6034e298b920794040814900ba02bc2e286a70c52170c35c85991c52114c1e382b70bca020400781289c5317240f280810292017405785c30d7217fc7148e5d1cee01a42e286a70c5202e472f4e779c52137c15885c903ca02040a4805d015e170c35c85ff0a6e14bc25d8e5d1c022f7413589ee9cbb07940408e868d7707fc72e46838d061aec360858c9c5317240f280810292017405785c10d6e18e42cc8ecf03e239dc608836b09fa38a42278503181211541bd4e778b920794040814900ba02bc2e286a70c52170c35c85ff0bca170435b86390b323a147598e770be53b3e2cc8ecf173e3042767c5c903ca02040a4805d015e171435386290b861ae42ff85e50b821adc31c85991d0a3acc02e85f3056e0be41e381c508a605941b58bba9d6701747598e6b86ba0dac60b45f380ba0adc73583768b9305242cc80810b9202341b1830f005e17cc59e808d06c6113c18582f31c3e0d1c1c28bc88be70d8c046830f005e2cf42f94ec780ba0ada2f9c363011a0c3c13682f300ba387c76786290d4e171405781e11d7a39822e4c5990be617241a583511797347c60445c98be607b40a485990102017405785c10b8a1adc35386390c52175c2e48e43178e3b1c5e2899106ce2d7422980c9078e0f64084811f17953b1e1398ec71d9f01747594ec784e6390c02e835d17923b4415b83c7089a1154272837a8b9317cc0f681490b3217247344bb580ba2eb44c8836716b6114c06483c707b2042408f8bb49d8b347c6014eb388a60f1c15b45c98116020402e80af0b3207bc0e58e15039a00840af85c91d663ae61b380ba9d67170435b85b501022e5c597803701211726040805d015e170435b85b50b9200dc5928091164d2c9602e84a3037206522e4c5c10d6e16d404085c9164939a60f680810292017405785c50d4e18a45e38ba11d662f144c883671cd22d72759c05d04e6128c15f8ed1078e2f24757c35d08a517ce2cc8b9f182217cc1a28d9f9a3e305a2f9cbcf0116367c12a8e790292020402e85f3015d39a622980c904560f1c70345f38b8a1a9c2f98bcf0116367c5dd82551cf2017473481ef037205840e681a7004200ac113822b02222dd26d6cdad18022f141a28eb9180536b61a68347178e3ae46044b99978e3ae45cc4b9f86d6392259bc0c90ec308ac70345999b5a166459b8b9f1da63abc04081490ec13abe05e80c11d651d866a18c1f180a0d540f3805d015e170435b85c50d4e18a42f9876100d2170c35c85ff0c7207c47118c151d5e3b3424e81b302be13a40e24eaf83ce02341368011061a071418884e306f11d8660f81e7180a0d5402e85370a5e2ee425d8165094606ac3b082bd044e08ac1e3811716e12e7e6d68599183e2cdc6a18c0506aa02045e68eaf1b4e2fd40a48b9e9d5f16645e68b3703de3aba5cfc08d03de2e7259bcdad0b32307c6068b9f017a030459b8c151c2a2f342668ec503e214546958be69d8b030460a82d31d632ee460f85370a5e301474ac4bb1c97128c51d4e1583de392a5cfc599181a2e7c5fa859903e63b1c12f4b9f9b5a166460f8351010201740a481ed015e170c35c85e50bfe2e7c7218bcd099a07140068128973f36b42cc8c1f06a202040a4805d03da02bc2e186b90bfe2ee45cf8e1517992e7e2cc8dad183e0d44040814900ba07b405785c10d6e16d42cc808103de392c59b85c9806602422cccdad1d8a16645cf8ed91b5a3604040814b0b323b142e48b9f17ee079c02e80af0b8a1a9c31485c10d6e18e40f88e231dae3a52749c08d00ba39f42708e929cfb023402e8e7c9d2b2fc46da8be09d270dec1bc843f06220adc136830c973f052c0408edb0b162e7a73ececd057a09b421f8dd59d260c325cfcd8103ca017405785c50d4e18a42e086b70c7216d46a18c07173e02347588c1706b23a5470d45c99d8a36b42e48ecf1baa02f406081f31cf937566d68ec50b923b3c04680b9061e09b40f08d810296020402e80af0b8a1a9c31481f31b5a2fdc02e8e9b1baa2e9a767c08d01720c3c13681e11a8636040a5808100ba3b3c0578edb817a03042c58eb09d9f162c2e286a70c52360402e8c07088a0ada2e4c5c91d9e3b6605e80c11b4e39f2767cdad1b0202040a585990b922fdc0f3805d015e171435385f30c52170435b86391d8a350c7118ecf1daf350c5cf8bd997da097c1328bd89d9f3b3c6014db79b6e2e9a711c08d1c453b3e0f3805d17662fc40b284a304c6089c0d545c99b5a3b142cc814b0102162c2e480bd01823ac22e4cbbb02ca07946c0805d0b91))) (q (ReplayFast.packedGroup 6 0x114c1e38e490102052402e80af0b8a1a9c31482fb0b861ae431985ff0bca170435b86390b52113c22a8bad180e0ddc1888303180217ce046830a860702a40408b41062a0c0c5978e1517890bee02e862e8383052400380a9010201741b3836b06c639e405785c10b86171435b86b90d4e18e4319862903822eb45d88bbb04e62c9c2f941c18102052402e80af0b861ae431985ff0bca170435b85a90a5e0dac29b836709760d8c05b80a9038230045ab8b4105fd0706040814900ba02bc2e286a70c52170c35c85e5015204b451180c3001e032425182b71d6e2dd2003c0a9010201740e08007173a0bec5fa8bed0296350c5f78e491cf22fdc05785c30d7218cc5cb8b98973b0d241a28dce85f7001c72480959cf202040a4805d0129001e0e080a9010201741a1800717ea2fb40a58d4306d22fbc73c8bf7015e170c35c85e50c660bec5ccc30305fe2f0418a8e1516592e5e6a18bef04e20b345f5400786860704054808100ba05240038b5b9cf2025605785c30d7217940a480a9010204aa003c149068602041b2836918022eb40f480af0b82170c35b86b90b6a17942ff863316ae0bfc0038e85178a385404a8b2e96af07a40408315165e38547378bc496830524040805d000e3a1403b8bc50372072c5cb41c18152020402e85370a5e0ac41a381c11c9239e425d8b4117ea2e9c5fb814b094602bc57085c10b8a138c35b86a70c7218a41bd84430c5d2d060e08e491cf20d1c0548081024e01740a480af0b86171435c86a70bca18a431783c716ae02341878023005a02ec0f7811316812d5e2e286a70c52170c35c863305620d1c054808116ae3b345ad8e0109460bfc593c303062a2e8470a8b2696b70d1c0548b570b861ae43198081183e30441e482ff18360c4c1718bfe96af09cc752462f85620adc15e826d04e617f47008c1083830d1c15880a90102017429b852f03822fd45d3814b0c5e2fdc73c84bb094602bc57085c10b8a138c35b86a70c7218a41bd8443057918be05c83470152020402e836517de09cc31785991da118be31386290d721a9c31985c505fe02bc18a81e3165a38545e041c1868e0ac41b7808100ba05240e08e7906da02bc2e086b70c722e641e38b57016e02cc089862f005a11546ea4b578102052402e80af0b861ae42f280b9016602a40938b411d6a2e740e581cd079e2d5c0af8b2516b52e662e286a70c52170c35c85e502920d1c054808100ba0bec15b41c1829202e405b80b3068e020402e81c1078e2f7405781e503d22ee45d083cf039a2d6c01581128c5f02dc29d852f022e1a2c0ae41c186ca05241a3808100ba2fcc05781e503d22e645d082731c2a0adc593862f062a070470d4bf380ba170c2e286b90d4e179431484a1056d2f7605c83470b86171435c86a70bca18a42508ecd0b33127472a44a1829202a404082fb801e04b2054c59901520bec060860085f70bec2cc80a90c010bee5ee81f11b4e02a417d84a117ba1aec5fb834b1d3a2fca5eec0a917ba2fdc1a58da71825349631c837a982739e45f9c4a10b320bec22983c70152020402e8be197da26441ec8b6317e603240a3811f015e37140844bdd85f639225ecc38506151af668f8bf089431664054860109420bec2e480a91d7e017417d859908a60f1c227845509420d1c13982b70c4a1adc31c837705f21dac25c44a18152166425086019a3e369c5f845fd811a0c3a250c0a905f639245fb84a10946369c5d344a180ba0bec2cc8453078e113c22a80a9056239245fb852f0a6e12ec1aa8de7057a34941bd42fb817202a42cc836717b202e4054859906ba0bec5f8825f04ca2f8217dc0a90b320d8c60982fb17de36d45ee42fb982602a42cc836b17ee0bec0f38343017202dc21e808100ba09cc2668d29147612842728a41099206cc521815f1ad607142fe86bd0c021adc35f86a70c721aa4314837b0ae20ff415b4d29893a3b4431386b90bfe070a609c0a90b320bec1b180b91d9616641b5852f06ce14dc25d80a917ee02e42668a3b094636da17dc0a91a5202a42cc836b17ee0d8c1b3835d017202cc29b852f09760bec6098dfb1c2a394a6fdc0a91b4e2cb2609c5810afe023c18a833d03fd0bee5e38e0117de07246f3825f041228f20ffc9ff09d227f2054c59903fe02f40608c131c52021c05482fb0972380c68f8dfa9cbb08ac266899e9bf70bec12a843d0a7614bc6048dfb1d662ecc123822b1c92267c2668c1685f70d741b38c02815316640ff80bd018238a40438c1300da0ac4054844f09720bec6cb830b064a119417844b980d212e2054c59906c602a2714cd1f16690bee7248d1f1812305c26682fa9827347c30acb351c2a2f22054c1ff018202f405580a90292166402e80b701720d741b58e6b18122cd41398e151792133417d8bcb0d72189c30a82b9093a3a3a5e5c5ff1cb90bee15885370a5e3a545d941ff83fe0bec5e58c129c3b1aec6bf4c138b320d8c7248d4305e635fc1a58ec497970bec2cc81ff06aa0d1c5e583631c912f2e046859906c6113c1858385182d1726046830f004612e60f880ba85f707fc046859906c60c3c227830b062209b422983c70b920794040814900ba02bc2e086b70c72171435386291d8e16d422a83771c3907fe2e481490b32020402e8e290686114c1e38e7705f630044c883d916d6) (q (ReplayFast.packedGroup 6 0x1c5c781ed01820d0c0cb8b7909461654597ce2706c62e2a2cac00700ba072c70a8b77164206e42ca4615800e16665c58b8e85f702bc2e085c50d6e1a9c31c86291cf901d600381f514320bf417d8b81011204cc00f80bb000e38dc5c08089026603345a4811b1c5601741a1836506d60da45f78bf517da09cc03a42fb83ea0bec6e043038b0215fc0448087011a2c8419e850b170d0bee17d8a19000e14bc29c836b06d22cbc2cc8b890606361c30a8b6e965f001c1b5860106d20d0c05b80b314320bf40fa805d16822e1404181e51b0e04cc0578b69018603342e28b4b0d4e046c2eb8107165e08ac5d64599800e0dac1b4836505f614bc29c8599170e30346c38b6b0c2b0fcc1e78a108b331854721800706d618041a180b70166286417e81f500ba16646c381330056030c06681b3093a3b44287862b03ca1a3c5e68b5d168617641e78e908b331854721800706d618041a18a1905fa07d45bd81e50b311856003836b0c020d941a180b314320bf40fa8b4f1762244c5c38c0d03d2020c30a4b4f800e0dac3008343016607d45a78133005607345ab81e5172f07a45d04b5794320bf40fa8598969f001c1b586010686286417e81f516f207a42ccc5990a1d0bee50c82fd03ea001c17d8b81011204cc00f80bb000e38dc5c08089026603345a4811b1c56065c02e834306ca0dac1b48bef17ea2e5c5f64b35811204cc2cfc01f01750bee50c82fd05f6392217ec007017a030459a8da317110bee003836b0c020da41b28343016e02cc17d81e5010628640fa805d015e171435385d705fa2cbc2cf8b890606361c0998b6f018603341e78e91169d2cbe003805d170a361c0998b690056030c0668b4b0236041c1138b3a8b3f001c02e859f170e30346c3813316d6030c06683cf1d222d3217ec2fb01060794003836b0c020d0c02e80af0b861ae42cb836906ca02cc50c81f505fa2cbc5ab8c0885fb020c003819700ba2e145d68c010266059417e80c3019a004c01a8b4a965f001c1b5860106ca0d0c059859f170e30345d886159b0e04cc5b580c304563a0217dca1903ea001c30a8b2f1c862f245bd82fb011212e40038b7b1b0e2d740448133019a2d0c08d8035032e01741b2836b06d2244c5e68b41172f0bf403ac3cf00ea0adc5adcdaf0b511af60038b811782022435e4b2f9c9218540fa800701660d941b58369165e2d04489860103d22d5a30ac0bd018218525abc085068607d4003805d015e171435386290b3e2e2418185991b0e375c5b74b41800e2e1435e8bc4965f001c5bc86bd1741244e0038b87178e1af66e981328b3f001c0cb82f90b3d18060a6815116e2361c5c6459f810a017428780af093a170427c86b70a063b0a287c05d010a167c76840a99b62189a003c0a91226001c0548073102913be7058bba812b08ac4cc4007800e01a472181f1012a0d0c17d84ef0a1e360405486bd165e1d6c75c44ef85f60d0c0f882b1069a180471184ef0bdd18062e48c0885f70d0c1a3834b068a387204ac09505f605246d38601038118d631a8c1706b6301a4e7cbc906b62f1231ac35f06d2300a17dcda7000e07c417d863486070dac1af8c1485f702540038e430152017417d808106be2fc41818bc88f43114c227877d882e0fba35ecc05179a307c6a18e731819025604a800703e218d603480a90eb602ea285c3150ef902566d380948943110c5084095812a12840a481c106ce2fb208ccbcd06ce2f1204ac095000e02a4040805d094205240a381c117ee2d8c1b18bef04e62e6431a86a70c520462250c0071c86025417dce9905f504665e981f100d208dc59d81b70056127408c83c7057902560038e430152020402e836b06d2070404a8bed178a0c0e0f28eac838305240a58bf4812b020402e8095015e070418181e517a50c0e0038e4303822efa04ac1c106ca0dac00381f10b82025435b849d0c7213e4281837b17ce2f4c2218bf28383001c0f88e50812b171435386290b861ae42f28ed11d9a12845f740079b4e02a4003809517e20c0c1a184ef1c5e070473d4303800e025418186bd17e90c0e003809517e202a40a5830309de2fdc0e08bed00d6350c5f7850b017607bc7398bc08a17022c73887a083832fdc5d385370a5e0ac40e044ef83ea142a181c007012a2fc45d3808100ba0d641ad835f17de2fb473c8bf704e6128c6f04095800e02a429d852f012a0d0c1818e4916822cbc6a18991048e3a7c6cf8e09045613bc4e74b2f8686113c2f78b2f18052d061a1844f05620d542f78c17165f02345ec43038606360460f835506a23a0c7504303868639220e0c4bb060502560a4808100ba02547248b5a812b070404a4b27982a162c60b43038946288a17dc08100ba02bc2e186b90bca02a409541c181720524003808100ba0d941af836918122ecc601827303d202bc2e286a70c52166415c4007860607045d380070152020402e8b2708a6113c72483c708aa39e45fb8be10a6e14bc15882fb094612ec3128ae10d6e138c6924b27815202041b3836b06c62fb45fb8bef094609cc7688b990c4e17fe35c863283830704181c343068e0d2c1a28e491afd07060a480070152020402e81c108a60f1c7248e79015e170c2e286b90d4e17942ff86330c52175c17d83031d0e2ed40358d4313222cdc7558e690c5f022c0f780ba8607) (ReplayFast.packedGroup 6 0x8b415fc26b047e04462fa811082570da41b580070a5e14e415f812b163209b41f4822d04d62f9a15fc0070a5e14e458a826d07d23b54116c41702b904ae1a180671b7a109c09586b90c4e197c116826d078e111c22a8dbf02ad09b603385f5022508b621383691bb60d0c0fa8067000e14ec2978b1304e608b422383c7022e394411f422d88860ada095c5e5084e04aa08cc067045236f40038b09178e2e84030822d179e0d4408c826d057e2f1a08cc00716122f1c5e78351174201840338229023209b60578ea71a3e09b45e442bf979e0d445d080610b8a1a9c3148ea71322114c5e283c704e62cbc15f4119979e0d445d080610b8a1a9c3148e75023209cc59782b8845b019c7248bc714322f241a28ba100c2001c58482291b7a0dac1b4822d015e09b605f8d93165108b65e38bc504e62dec5e68427068a001c5848dbd0b861ae431982ff06262f0c025807a845308a40f281e3174d08a65cb8bc0832f07d472640079b4e001a03ac4ef16e901b625781b2800f001c0cb805d00ea01b45c08e3717ee02240998e2b005a03345a4811b0452020c0f384cd17de0c3c1a1835906c60bf45fa814f0ecd08a603686bd03de2f02036c07500da08a472181f1166a172417d422980da001c114822d011a350c1878b85005a04ca116c22900ea39e40368007032e017411680891b0e04cc59a80c3019a07bc1368453078e128418584cd176230045b58b4d07b208ac01a811b1816042c2e986b70b9a03ac1d582cd17f50c2e6c38bc716ba053418544a188a62dd45a98c07029a00d408d83d90b2a306c2e986b70b9a03ac1d582cd17fd09b60f780070c0209b4185858b1b9d0c2e0448133019a030c6c38007032e01740428351099a2e845a18b5d023608ac08385d90d1e171c05780bd1b462ca2136c0070c02022409980cd0186361c02e8bcf183e16540418d810bb21a3c2e384a1015d08b60038b85171e0bec035808b03de3ae45c5422980ea39e4036800700ba13c422983c70b320bcc046830b061e0c44017802d04da09dc6bb8b83171e2de46ff803906aa0afc31286270c5a1adc35c86630c3a165c2fb829305222cf4003819708ea01746de8b7b02ca376470c8013037208b411483951bf1166603684f108a60f1c22782b100ea39e429785390b32361c3be4599856217bc003805d171e2de45c382fb094609cc0e582bf16ee18b40b081b90cc617dc0d444f180ea01b400384f1011a0c3c0168d770b3113c603a82b11cf201b400381970bde185459a81ef1d2e020c73280890266030c6c380070c022dd475a8bbb0456381c250c0bd16710bee0038e8c80db01d4003819701720bec278860100da390c73084a10c6a273c26685d718020d6c60444a1817202dc03a8e430942361c05981330056030c27883430a7614bc1588b3b044e09042e08e2305fa30545b78bc9079e1d860418e068b8302e41b685151a551286003819717122e3c7118e2680db001c17d84f10c0202e40598075032e39e425086350b82361c099802b018603340e689cf099a01b42ebcd431c46300a036c06d05fa0d6c60045c197120d6c5c244f1817202cc003819706ba39ac1b18b89181204cc266802b039a2f22250c07505f602e42508e23164d1286003860100ea39e405c80b3032e12846c381330056030c06681cd00da02f474b8b39099a368c59844a1868602e40598007032e2e3c5bc8b871c4e02140e58e15039a2ddc590815f017a2c9217dc343017202dc0598075000e017406082fb0b8218042788e431cc212846c381330056030c06681b30bae0bcc6a18e1f16d22d2c041811b015e2cec2e282271b99175e1b782c306d913c600382fb0b82180403a8e7909e1170605c80b70166001c0cb8e5f1d720d8c5a084cd180113c60608343017202cc02e84a11b0e04cc01580c3019a073403682f31a86387c5d68b691696020c115811b1b8501b61a18007032e01740368083015e171435385d70b2a13345d88b6b09e22d322cac05d16ea2d4c2788bba80db0d0c05c80b300ba01b44898ba116ba021411580af1b8a384a250c0c10686001c0cb805d170a2e3c6a18e27170e072c70a808516ee2c840578037062a37b217dc0b9016e02cc03a8007032e16546c38133005603340e68e6105f606cc24e84a106c61d840608343017202cc02e850f12262dac5a68083006a046c3b344a18a7614bc03a85951b0e0bec05b80b3026600ac15880b9167609040e68e61005a03041b78343000e0174300836d061a0c447538083015e170435b863906f2140c69542fb817202cc099802b039a03340618d87000e065c17d836309421d860a68b7516d613be2668b5c894339840608343000e065c02e84a1165e020c05785c50d4e175c277805d09462dd45a984f184563842250c0c1068602e4059805d0a1e30445d8891316d613c45a642fb9b0e14bc15880b9016604cc01581cd1cc20334061802d01820dbc1a1800700ba14e4300836d07e60c34188876105f63a9c04180af0b821adc31c84a106ed2ce66d18b388ec3001c3008e6100ba307c5e68bb916e22d44278c08302ca08ac08d84f085f739840608007032e017417d8b2f010602bc2e085c50d6e1a9c31c862906ee3a4c21f8b750ec22eea597cbcf09462e8217dce610182017472d808305f516560038197171e16547218b2e8b2b)))) (q (q (ReplayFast.packedGroup 6 0x186635786a48c2f1abc33f46158d5e19ca307c6a70ca1174635385d08c0b1adc73f45938d6e164a301c6b70c61180630d860e8bef19b433545f58cda19722f7c66d0c9117b634e86868bd71a7434045e58d3a19d2291c6bf0a45178e35f867a8bb3186434945d78c3219522e9c6190c7d172630c86228b8f198c34845c58cc617b22e1c68f0cc1170634786528b2f1ae42cb459b8d72187a2ccc6b90bd5148e35085228027166c00945978b2e004a2c9c593002516560348b3a8afb158c6b8450b80a63512051c087014506c603481b086130234184430d811a0c320dac069036906ce03481b2836f01a40db41cd811607320e3c08b038d072604581c8877f15241df411780ce045a050c0870141027e043809e814b021c052411580ce0452089c0670225126e2a3849a878b15241e243c18a920f021dec54907790f0e2a483c28a0315142be4131811204c227ac08b1679001e0038b1a89e3001c58c44ef800e2c3a088c067022101ee022806700f5128626e8336877311940ab42c780d60b1a187c3b901f50c0e3318616857f33641158c9e8397369c02441338b6a02be35b85e2809302bc0f880690092361c044853b0a5e04cc0158b3b03660904135812f8982083a057c049011204cc0158b3d009202240998019003e361c29d852f048e001c057807b161d02be04481330032007c6d18127025e361c057807b0387001c58640af84d601ec4f480070b0215fc5838b1516022c2411582f9099a268c58d8a19067901d60c08d148093012403a8e4306063a32024c0af00ea001c5878e4300d215fc024406d80d201b2057c0751c8601a42bf84a11d320c3c05780498092072c0f88069041a36e400d82be815f07c40a48e431b7a01a40038b15163604ac2668d1f0ed62f2c75c86b91626170c3468273015e001c58b80bf15fe2c6c266876b06a207c403485810a4e14e4185820f0a06070c2798605093a198c0d98637003600bc180831106260284588813d098a0b8c1df82ae861f01d47218069000e2c246c98075000e390c584804903e215fc18780751c8609ac5df44a1860601d2187c1df04150126034804900f50c2e003826b16190c0e0f884af1ca90bf60b38190815f17bc05780630eca133460342bf898206ca116c2c507dd072e6c981de82b70d9c25d412b800e08b208cc5c7015d02560228d3280eb01d4003815b160501d603a800702b62c3a03ac081012a01d404581ef039a008470a81cb029204ac0df815b000e046458a41bf86b602ea0adc1bf00e904660038b1b06a22c1c0308118825702040a480950bde376c03a808b03de07340108e1503960afc17d812b02b50bee1ae80ba857f025403a808b03de07340958007163608b62c58b18812b01d404581ef039a001c04a812b1605025603a81c106d2022c0f781cd000e02540958b0e84530f3c54041c1811607bc76440958102025450c80751c2a072c0de8ddb1b5a056c0dfc08b03de04ac0e6415b800e046458a412b8042006c03d4119800e2c1c58b8b0515fe07a401e8315017e37ba03ac5370a5e01d404a8e8d0292051c0e08bef174e2f045fb8b631322133425d8e4b17d9025604a8b81173e180204acb9f038101d66de800702320254746812b02b601ac03a8b0f17a609ac17e40758a7614bc123822900ea2ec45b58c1100c20594064822b133e162c2748c0d03560d9c22985f7078e198c2ed810c80eb14ec297824704520ac40df830b045601d41818b60837f1ce44cc899f084e01d426680c91776307c72f816508a60f1c08685d90d1e180c0df415b8256025429785370976056c5f78ba717da2fdc25184cd1475056e29780950a6e12ec29d8119048e056c5d88b6b18223804115899c82b704ac04a8e8d0a7614bc08c824702b60afc1ae822c857f14bc29c87a0845b08b417d82bf13310bee297853709760bec185cbbb099a2e94181c26b13e10bee1158b6916ea01d472542bf8b0215fc4cf82f9132a0b9c19b422d800e2c1c5808e5d1635056e29d852f048e14e41f982bf084e0bec60f412b812a3a3429d852f0232091c114800716122f045e38ba116ba2f3c115835102563a2c1b38453078e2cdc16a8007161216042bf8bc9017e2ca40ad82cf066d056e02280871c6a0282095c5370a5e2f1425d8b2f1339025629d852f0232091c00385810afe07d450c809502b62e045c38b0316f22d545c48065045608b41b480bb010e04ac181422d96f22d54115852f0a722e7c5c283f306162e3204ac1f50232025403582b106d2140411682c508a508b650c81f50a7614bc12385810afe02ec043833d045a2fbc74d8bf10a162cb2116c73b0eb61dac3a88ea305f208ac5d8409583ea14ec29782470a7239245cf83f3012a08b45f78ba717da2fd45b183cf084e270c5e9894303422af427a8d2a845b14e42978b9f07e6286415f8ea3045a2ec46008c0d04560c2e1e78996857f27a44cc8a1104d620540828b60845b14e429783f30b0215fc751842717723014115899f132e0be41e6899518320b9419b40958a7614bc1238007160e2c045878d21012904ae19e82f90e79046608c812b045a019c15f82fd9b7e055215fc0670a7614bc15f42fb899a3ac2116c0070a6e14bc5838b15163613345128d21132212ec7258b128257392403380070a7614bc29c836b06d204ac581826d07d2) (q (ReplayFast.packedGroup 6 0x1cce0c08732979b1b5438d81050e112f2e325866497930e3c5e48d5d1aad2f2607387b6978f16bc3158ea9056d16762ce81a8976714f42a081788ce70f840894133817e052c213867302662eca5e2c161178707ac0d44bc181ee03c45dfc43907792eee1bb86558caa18f25dcc325176b09dc1844bb3818e04b25d8c42702592eb60a380c902192e9e02f814f1c712e86142854296ef006c0784b3d83c606aa462c41708de2d2468747638fb6039c46246fd81ce1bf23afc0690366009c05d473b8d5619c4246470d873a15ac2a146db8842184a28fc51f04491a0e23a848c8a37146c2f2848f0a2e147c2b98d690449146e30586b1044a146c2b945ed888217b428e85190d06133a2f6c4410bda06ea366c181044a182c30685e50bde123c28e83ae892314741d484908bf315ac1f442f789c60bd623a8b3d099d06ee2208428833b138423d84ce8333334466c84cd19c103f62708ce080fb01f40bd86db0e7609ac5bb80b1002e009c0d8870d1a66064410a80fd034212f43b140fd992e06ec61a811b0bf21824112407d8db61b3439d872b04d62ddc058808d010e01f400b808b004e077c26e84db03621c3469987510ed61d7c0c08cbf1966318c6498c3105ee0bd40ce8199020203f405e80331b512e7e06e822487a7190432583d2973b106c5ba4b99804e06c25cbc41916e92e3e2f783ac971b021c0128017011203dc0a24b8b88760cf25c4c41d07792e1e2f2860a845b159c1164b85886210445904b8388ea123a37fc4051ac11b4e36980e70dfd2e062af8d5e96f70e3c1fd83ae96f30be426943038606077a35ac1df0b4b005c0138190845f154c11785750b4a1ad2353c0330d4d2dde0128e3e96eb158c2804b7183ee05bc0d94b6f83e22dba0bbc051014505d60ba81770a852dbe0b381b296d711942284b6984d6082a5b1c4a305792d860e880a28b1f15542c74b5d8a2a09ac1084b579a2615ca5a4c06716912d5618a831318a52d4e5a5825096a3141c5a7c5a10d612d2e2b18b4a969b316c08f8c449697057420c824b0a012d2603583ea8ca7099c329460780660c5404945d98bb2181a2f3c0c70236179a5a1c05301ed2c162da80908253051c0648128960307cc10546638082198a2e7c3ab1cce173c07543318662028c26b838a8bcf051c09485e70211196e24285f58ad2150a2f6c5f50d8e196c2f684e3099e145c2c647c383b6028a09fc13f0b110fc61b583f08f7f34242c6466987ee110c33447bb88e6123a3dbc38f07ee0eba3d5c3c9075d1e762728ce08f0b13946734777894e178c337470388e637e2376c45b0d1317dc36340fb88620ef207ac0fb003203d230ac70316861edc58087ab086a1bb43ce87770f860204042808309921efc3dd84d108ea1a1434486150bea123451d82870f0a2c141de4b01810a02043ce8b170cb617b45808b438eee131c3e146ed8f3a0fd43bb87c316861eac20f86ed0f0a039c58a4b4387ea02040428441162e2d0632b866708b52cf624686150d092cee220845a96731aac6b24b378d5635d259ac6430ce2123428e83ac885f11142174b318a8e1622597c56b07e52cb62b5824096530a8c593c39d07812c9615183c496430e741df4b198552126a3bbc70316321eac0a9877689a3138c2684b1b8cce116258ccb1908121bb258cc54d010202142b886ab0cae2c64215879c963311043ce4b17888210aa582c081010a0e345824b158102021451d83911ac61962589c59b0c752c463558574961f120c2408030961b100c1d6828706820dbc22e4b09840a02ea583c5250b112c16216879c960710742374b018f761edc540c08501062a0257fc6590d5a15d2540c47509a528ee1c8842c83f307e41314a19810e02ea4e7c0510141270e0298190933b16dc313499785722d6c03b499180be0f3c3188d3f02190c0e2a3819084af38e41818256922700e415c8b5b1ccd1e8602280a08efb034c71f476789ba0cfa25bc0bf007e19ca25ac26902b9033e01680cf01a20b1c25a84b70a851d9624485428eb7360c09e804d03b6028407d873d886e1ce62a485888d7f021c0a246bd88721622140c43b014509fe140827f0a851ae604181e51b550afe15f8cea8c93076c32446b78c32196421446af80660c64353ce670d4b389404946a18ba60dea34ec1f50a1a0832349c06701751a460f38de48d1f0524094468d89ae077a343c1f305f51a06209839d0c2519fe13782b68cf7004415c4675840234da339c31901250cbe21b83be8027042425880128287050c19780a08cdb15142c4466b879e0432331c3ab01d51986010818a8cbf0f1c24e82c68cbb07742c441939a7a064a32ace0d00ed194e113824a8ca309bc15c46498662028a13dc1410b1109e613d82790a8518fe2fb8458848b15ac11f423d847a14d412246379bba0ae20cac0610329143e1a6850e8b3b018c2ce463581820dda319c0631c3118c61a78dd68c5301fc71846258872351a001c053000506fe03581be8c4701fc70d461f83c637d203bc05d00ed01e602e80788253020409441a780c2069a096c08102590aee03182ba8573018c15c409180fe0242180c08506010ade03182b6857b018c15e41ab80c206aa0d4c0610351043602f810c8213017c084410b80be042a083c05f020d0bfe04282fe812701fc04941c58106071230dc0671b91) (ReplayFast.packedGroup 6 0x2c3621d86ab0d66190c2fb8b0c9aaf0b8c237464d88f6153c3264d4d8bde19da6a3c4bd11e535162d38d0e9a6f14f429883e89a5314841d744fd86ca13f2692c6ab0ae534866c78d1f8d2e1412687c55509ca163260dc475183533f60c087ba99f32ad42728ab099d7138c2748af099cf138c2748ab299cb11042218a9283770e440dd4ac5888a2b12671c057032132fe23a8074996f060428d4c9f8f7628b2639c44308b5318e0c4849a8b1f13942c74c41983e1a1261fc54d1a2930e61fe883c85430a841a04c3789d228b25ddc0c117751ae60a486b898630d942fe43038b060c0a3c1c5550f052f1e0608bc69323053c4c840cf86d2033a287c0c10a1d265e03089968bdb138c2f64bb182962ec2386c5490e192d8e1aa8b62985f07cc05d442f872e10ba357c0bf0d5d17ee0f285fa8c67079c319463180c618c2314c0330c512e262188b88980b015c60242ff868a0bfa1e8c43b07a130b60fa8e508ce7034c3394623817a188a5fdc0b500ce008c05b85fd00d2368402441d5882a2fea0a1c04d0285071e19481d50146006c00e81c701720c22008c4a3002130a61b581fb017530961b98458962f02040428b170f3d168e5bd85a31a0d307e356857296f7039c5bd4c1b8302123a60cc5f91c812bfe57f8d02982f104c1de44d1810a020c26886850d5a35d260ac1f1036d304e0158019032130462848b4f969e15da5a9c541048516761338b52857709bc15d40118022167259ec1651679303602980f8981710c41df4a8f8f76123c23a8a8e981303646bb4c07808e34c2602c1cf093205a40c74c03890e00c217fc27106260bfa43fc867030221fa38bc15502ba082c10784f9886a1c5a27bc4f7017213e23bbc4730f7613943bb4c0183e206ca589c319007e02fc1a3826f162619fc3138ddf0b3618f4148840506ed2c4e18c803f017e0fec1ff829116260dda5ffc0810192051c6d44aab87f60ffc2008aaa8e77153c239873b0ae5193632685729787128c5e14281802a0a0404f4bf5886e0f0a5f7c52b0a4a0fca5f6c1370141118e231844a97d715041234be7829e0f3c0844bcd82a61bf2330c0150cc1265e04181650b2d04ce02081328f7b14f41e14579866615e23c1c4e509491d262a885748e8f2d3c6ba474183c637c238bc4d70b111b2e05a820e8d9315c4326c5230d51192e29e853107dd15e619a858889f715342c643d189ba02741a043ad9a9a15da1bac5f708b50386070815c80230044002899681c315e42bd80e081fb11cc24640e186ea03842bc80b7016a01a420d84c9098e130c37886eb075a1bbc27d80fc875b038436a80b7002a00840dc8451032233121bac579083602dc0328be681c3038403385790af601a41b8c269047903862bc842117d603843a084c70af215ec20d84c909860b8c5f786470e2e2fcc1ba8371075a2fb41e886cb0e92067c0cd806700ca016c6158c39020603fc147828b1b510f460338065020a30aa1d6c06700ca2f3461540e18e822fac263857907ea016c0608bf50992130c5f78647071e2fcc1d6803907a21b24384871f0e4201dc6ab828b034616a432685930c8603843db43d18e2e0e3c5f681b917921d242ad87bb0cde19c4325869707a2128c28347178f7a1c9a323c7830e2d0eb61c783ad0c8e19042f2864b1aae1d24384874703721eea5fac41b0af12fae2bc857b17d601a4033801f002a325c08d80f719092fae034806518692f664ce80928e3701c46d4457982ba359c2bc84c709861c6c5e9878e8e3705741358bea8daf039c1d9457982ba359c36b85630ac215e438d8beb17a51b5e6b386d717b2130c5fa8bfb17dd1ef63a581a10f79244e13789128ee706043b94bfb8ac62f725f6c74703421ed23c7c6d500d2005401081910dd2060465b46d780d6019c00f80150e360fbc5ee838d01ee1d1426184c70dad1d16034806700ca1d14614812118e51d160348065023e047461246d78daa1b5c37486eb042a060423987bb0aba366238dc06b00d2019c00a8021098e064438d87450daa1ba40c08c91079a32d23a2c01500420644034806707fe1d1438e87a7020a0604648471b802a00840c8806900ce0194371871b0f1e0604617811f19212f760358067073a0fba5ecc4c317a62f645ee84050f071e0c0d0873e97bb1d140d087a897b31c7420287168e831d043c8c0b7089d1d065f68bdd00d601a4033801500420fac3a0879117b232ac672815d04922f340dc8bf119992f665ec815c97ef166c1484bd980d2019c5ec8c990e822fb412484c317eb2f4c1ff8bf38e8a1ea40d0871c97a71b545e986d697b32f743a0879117da01ac03483cd023e338c5f982490daa1b5c0d08bd897e701ac3a083cd19fa02d4736479180d6019c0328c41185a0f3461f474197ba2fb45f9806700d60fac5fa82490e361d040d084c30f212fd60338bdd00d60fac3b74bf380ce01ac1f5806900ca339461b8c99023e1b8a5f8c4c703212fb65ee8bed00ce01ac1f5806919f633cc6528cdf079a14042b0856517df1e443a081a10e352fb605b8bec97d702dc0338beb17de047c5f68ca497df02dc67d8bed96ea11425f5c0b700ca2dd45f3c45118792f860d58d9d02192f7605b841b08a215ec1748cf897b3130c37547bf8f7e199231fc63f0d8d2f2e5e58d5697a706843754bcf839e082a37ec6fd0da1))) (q (ReplayFast.packedGroup 6 0x1e6407f80e088a31d5407f80b708a21b3c135815c8d9f01ac0338ca519f60f34679449f8aae38ea0d2c1a5094d0f6e1aa81611d25016e1ed849f047a016c2a58e3a87b70f6c02d823d07fa1024371449f87b603fa0cfc44301c1040e1b782f081ff03fc11e405b87b608f402d80e101ff110c220878c80b70f6c05b806900ce1e643c2805b192e11443d3405b8f0a1ca437983db00ce019400a802100b630ac3ab81b90e9a324c0d08191097a1f0202dc7990d9e08f405b806b00ca016c08280ff02061d342b487c108a2127c0cd819f187a1c6c67947858e520f6c3cc86cf047a02dc035806500b6005401087b10f0a130426287c10f7206440c087c70336067c3798451093e03fc0818cc90e3630ca3e3c0b700d601a465a83cf08a232e23c2c3db17ba093c3e3823d016e02d403485690f82114424f84ff0f092f763e383db0e521ec43cc86cf047a02dc05a806b00ca016c3d9874d0ad21f043798451093e13fc272819b033e03fc0818d0118861c6e15982b500e61c6a3d9c227049d1ec61278757847a02dc05a806b00d2019c2b487c108a2127c64c8ca9094632bc28684fe893f110c3cc43db87b602dc209849e8c83100c71d43db816e0f6c24fc44f16910f6e2b3856b0ac6152c1ed87570f821d3410a823d0f1201ac034801f002a1bcc07b87a301ce110437f83911912323424f86408eaf152c1fa823d0aea39243ab47a988262f723d3c06b00d2335c1e78cde8e3b0b8c1e1423d847a1c722c7c41b169108f611e858f09921eca2c7c23d098a1e9c2c787a90f5b11cc2a780748b1f130411ec15d0f621eb43d9823d098e1e9a11ec4c30f52139474b858f04aa08f45f9877783021dda11ec06900ce092411e4e978d8a3a562d085068f7b136c3de849a9bb713946ed47ad8f6238443d647778aaa1dda5e3c347178d1d9e04e87669633136458c4dc38196044a19dc05f1b850ce619d858706713a4e251863717853a4610180ba9d1f19c42494e0983ea02ea6e2cc8b1876046c651453583be080c0e6433f810e023419f40db8a6614d406d4add9b6216aa54fcdc5153e2b721b6c44d06d906ee70481ba94f7102453d4e8d85520d02745c58b19753a0e0468e829d0f02c41054e858172082a741c27700611206186848104ee126a740c0c5021139fe20188109cfb13340e24e7b8bfa012273cc113048539de29c85888f231e445a44e758ad22b042a14ce5806a399a61bc24301ae150a560c21b043a00c254fc443158126c66728a9e935f26c427489ae906330dc5174823904620c2739c4391a0a00c407683be971702745c54e718bf215ac714c541047d2a7e54a8445153d21367148855088a2132737c4430882250a735c05501ed39a62b2821d047d1d9e21d876694bf094c11f449f893e148a2d3c5a709f5294621a8588906320c4528482390460fe441184071049292e00a802300ca01ac15782f0927f01d449f482394961004411483194be0fec4184e6592ea101c3f8431f863e1622730ce3f07dd397e21a829d070a184c1e2839f086a11bc09e8d3b067139760de82f309a5396e23a84ce9cab04146514e5389c62d446b24d1f8ce2347a728c5ff0c7536666cc87ba9c9b10e41df4c038ace150c242c4851805307e1438c1e9c970a6c1e14e498d6617dc59d4da19b42123a4c3c9870a9a11d403a88fc9c6f104c5904619842a156430c45bd8b7a0dda364c5530d91344e2b88d131705170e20383f91099111e08c85c3088d38d60468eba9c6310545904d0389c616346fe8b8296830ffc5a08d029c5f10e46ec47bf8aae138c3df845a9c5711042218abe9c531104221884a9c4f23ec5c14e2588f615742708e238342129a70fc363089538761be80ba84ff09fc1634e1b9a9a124a620c04d01ed0f4e1c783d2833b153c620819c9c330dac2254e1581ae04525e5cbcb08b117ce1b185f29c270d642f94e1189c6376a705c2f3050e0cda6cdcd9b0c4d382632c864514f11a7e2fb869e9c07138c2ac858c9ae715346b98dec9c030d8c1844dff8d6217ac25346ff81ce1bfa6f3c3731bcd17d62a3847f0be937ee6a183e8859339041644df988862f226fac113047937c61b9845c8d7f022435f4def817208326b8cd71067d37b627184fa982f0e7421c8c168bdb0be42f64b1b887e2c6c6814de789c614126f0c39d182d307e1c683bc8d33307c34c4ddd888a13ea6edcb511ae937661ce84150779375e27285049bab11142c6442d824e10b26e9c2770619373e2ba86b30bee110422c4dcd809a027a55dc441157537262b484870a8524160c089049b8b11142208aca9b83111456146859a2615c230bc6850c2e129a6dec05700a60f0a5abcb570d052bfe1fe8afe9b23368c6c88dbc971f2e3c33b48fb830223ea6dfc0e7075d36f627485550b191b2610a86c89b730a3459a4db7888616322f1c5e30d5136d6239854f1a2936b610a855d0a4536ae2a7857297430a0c5d04da388f613a42674b07960e12ea6d0cd131ac9367e1ac830890db06044364d4b851a352a6c9c3910c99360619385888c2b12f430a431b886e0c6c1ac83bd073e17f260cc26b1a66070a1f5cc1907d535fe2b384ba9ae317f41ac83409adb00b42fe4abb88862aea58dc657163535ae6bb81449ad308541124d6381ce35b2586c403161a15da6afc25317213576016801d01ed) (q (ReplayFast.packedGroup 6 0x2f5a38cc455023600dc281834307060dec5ef4599977a021c02e8693068605740aa8383026e2f7c5be825f0182031c2cc45a58b4a030426b8303006e1514104825316b202442dc8e0d00ee06e45d1862389823a822d2c5450412094c28a8bde86071c641048b5916121c643e081cf0606151c2d28289040a08242818b730c460c64353c54516cd188e06085450a921a9c31185bf04a62d0c5994b738182151c2a2854900ae0abc18886a70c4616fc1298e6b16672bb42e9811b06f22d7c1a1869296131c643e081cf06060a242a3854904122dcc5848057055e0c441c38b33175302f43534b098e322c2428a8b329613082414487c116e602f458486a696e715142a4825316862bb45ef81211c0a2f8a584c71904122c245acc54504a62caa584c3110e321f040e783030a8a08245848b59062e2d9e1298bd496b315141298bda961315146cf825317bd2a8e02680f892a718ec2ff83009183089c31947c184121ad238cc20903ae1ad62a28d5e8d430c4c3e0437f8a8e135c584862f010e1ad2144c5450412094c14489530032007c0128b090d42030405e8bdf16560dfc09e80a08d43007c0128b090512254c2a38c13172200dc10483430a4e140c3ad815d165611541c1809117be1a842df4289803e009410280bb0e3223044a982090a8a094c2a38c1317222a8c5f1851517be0304144471981a6007c0128b09068608242a2825316fa254c28a8bdf018201740618585040a1c62460c953041215141298aed0a2a2f7c060805d018600942c2820502362d7c069869316fa0d0c38cc155028a07445de825f0b331ae45e8428992a600dc1a180c3005a006401585470a92081428182d71cce16a42d585b31b7636cc2e9837906220abc28684c103660a245b98b6716b2128c460428985122eac5d48be706262edc1b18bae8513166401b805d0a9206e40b0818517fa2fe414682890e32165a5fecbe717862ff460e831306c6303a576c54504a62d12551c953040a082426b851507ea030c0168019003e00942c2815d08de02ec1b18aa286f703041bd8e891ccd2a8e2a385450a92094c0aa8bdf168a2e2c06081210b9e0abc5ea4845908a0e9a4a9c01904123ab2422c5470a8a211455183f915da06044a948458a8e15142a483f707fa2112756cd331ae53a865b88b6f03bd35ce2a2825316150c861908306860700bc00e83029a4b003c15b4c638fba039c46343238646260a5cdc0cb01ed2e561c783f9075d2db626c843705520cfa5b2c2a31bc12c96218841d16491a36043808b0d1918c626e8d16815318c40548bb08d0b135c336433d8d0a1a0a17bc341067a0a1c17982f696631b6c14e839f1ae12c8e26d8b30855b136c1568c62955f02840ef483d8a8e20f24a0c28d0d052316062814f021123064608b6716ca0304489472b804e022c00b808706061caa085c0c50215230628a8b6c908b2abc0c08940907b075c0c643a787ea0e9c5918407118a10240908ea1172a2114551883d118211240aa80b91d22151c43f483d812a15140a9883d04a62cac17682db17272f7c5898bd69547151c2a48aa3030224ea422c84517252e562a283a7024239145854b2381ce2c8a5c9cd331c7a012c5c94b238a9215145074845812a38f459182ed05b62e6c5898b94907b15140a9825317aa0b9c58543a7874e151441043a787ea14942a4852b1d5a0e9c3f5883d030234944238db510860b141f4843d0a9235cc4224d258a921fac0c084c11b6a210a1d3c3ab074e3494756c547103134962a687571a492d6e5ad866a9d47088c6da48c58a923a8c3bf44498b0a112405d48c18a921f54462840711813aae6d7861c9a4f0d1c693866a865b0cb44e74bd9817e19ac18a8bd89d53053474048db8182398a462c54511b5112622488c4954b2a9420488429d4f100c2038858919b039c4664ea181ba16142a48ea09d4b100c203885c9d471494295806700d60fba750c6bf0da5388e2ae8e228d7b152435e4e9f850617f259acb3516213a7621b82a9077938261b58e089d37151c13d833509b605da27dc44109f5353e2a8843f1a9d3a6621a81308f1b10e43c64e49830223e2714c055077937ee2a985729acb10e41e14d2189ca155434a4d018a6638a2008c355002133a60fd81cc999310dc1e24cb984de05941aa8e928d331a64284495d830225725cccb99017508e60db81b3047235ba657c02b01e103260648108995310c439c4c99879a102a646c273069a0ae2644c0331ccd31b61a5835518d931ce66b822b19d1310e2e485be987b223c43a81a111c907de0b781f703612fce0f8820e97bb034c0894add808e03da13ec36104fa0b1a4c1c2771c011fd602f806104611fce06581148f8f190c5bd445b887e116a3e0c34506f11ee6218838916051ec63d887f508061fca3d8c409080e260a3d3c4e50f761e6633886970a0d1e5e2718b571cb60c4c2824793886e0d023c6cd0507791b162f586c487470e8c1f747859a42133a3b6cd3b1bf51d5e33886430926088c1d8475585f60d6c1f44731825a2b747334729829e0f2c740471b86a619fa367c347079a19fa335c34d04e60ada2e7c0350b9d11460a7866a833f10f422d40ff88a2067c07f823d07ea1d2435985f718e503fe0cf845107ea1dbc6b286a91a121cc407f82090f2e37b43c9419f8d9e1db40cf823c8d9f) (ReplayFast.packedGroup 6 0x4620d3c07718aa0d5406d8c4b094601cc62281470102017c0368227020e049e71c85cb1b2a393c08cc67b0355041e03b8c5500e63114061801f004a2f6c05d8c5906ba0d6462e899118ad036e0158c010056036c0fe82330361036e039812701b600ac0838bdb18b216540f88e6d043a38ca083cc51095e317c06a807718aa0d540398c450102051c036805f04ad034e1ad8c5880ef01cc622807701a6312c0838c4e81a712cc069411180e6311400f80250d0e314425c822b1895034e03b822700e6311462780d31896041e115865318a1034e01581b480ef01cc622806d018601dc1a1836706c20d6c62e8c5718b2053c0428bdb1c0e0f2c16b8c5a80ef0b6c6108107096216bc03b80ab01a501de03982d7059a2d345fe400580ee00140d34107820e02b4069410780e6311406181070c6e308416b8b4c81a701cc622805f00da030c01683d503e207cc0f78c4b18a231340a6808301a60f7c6f240d79b3a2cf206ac1f100562d9a069cdc71c2e043432f8b3c80e7046403981f518bd01ce2cc811901a6311c04080d701aa01b458f8b1d03e20714039811109523152088cc4b00c20d547238bdb0c3e3162039c1c50be204640f88c4b00c2034c62381ef189a05942cc808100da0d44723859f18aa128c5e18111184201cc40d459f823207c462580610b32034c623808100da07141a88e4707bf2f6c55b41c5823207bc62681f11896059405c806d005a37cc0e284cd07bd166608c80b901a6311c00f8025029230bc628437f8c6e00446104119823231446c58c4e839b0d8c62b411981a6311c06181cd023217a41ea836b06ca0dfc62e43e3869a0f7e2fe8c5687ab00942cf437f9762315a0b9cc3118ad04660e680d3188e0524040806d02e6312c030835f0232009400f834301750d7e00f802517b602ec1af8c58839b007c0128c5f039a2f6c05d8c5906ba2eaa1a8c0d501a60d5c1aa835118ba315462b8d4904f9073662f80d3188e05240b98c4b00c201b4016802b039a31340b2837f038a133462b8d3b17550dfe040806d1be6391c1aa835118aa350c62b41738bb200ac0d8406d82e6078401581b102e601b462f81ed177901b60b981e1005601b20b9cc4b03c631340f0802b039905c60a883df046a31420b7c05d08ae0d245ed86050c7218d42cc8b0882d305a458f8b1d07c631740b8817307aa316c22b8c5f02de31341668c531a860b1e1a5836f18ae0dfc58484cd04e2254a0b4c02f058e09f4599834306ce315c62f8c5d02d2312c0b78c4d099a0b5c16d82cd18b630846298b5508ae09c44a9863482d30d9c62e834305ae0b6c1668c5b1842314c5aa845704e200e431a8bbb0c7606e42ff8c49060205a4636c4cd18992bb60f583cf09462bb2609c34b03da37925f0c061189a020c2d48605175b31440a68c450292361c6234b5d83de2f82584cbdb06de315c1bf834506ed230613282608e3307d46e5461f8c6e308458f8b1d1896187c0dc8c4f18922d7413581d983b2348c0ae461f8a2a312c24e8c4f1a5607bc626861f197213346298d1d18ad17d62fa871782a2314438c81f3163e2c7438b45f597b60d5403181e70106046430285cb096216a472785f51182128c6258b6f182a3124113803700ee2c2462283cf1a4a1142460c08303ce0d542fa806317b638e46ca85cb1c9e378c5d682bd188a0f1c5848c4b1182045a2fac06317b6172c7278b1f093a378c5d682bd188a0f1c0898117043a035c42285f51826312260ec1e71cf90fc624e83f1189607c460a820f041a3a8426d84cb0492313a1f8c49d09460fc462f4c0f9b2a2cf25fece6318a52f6e0608bda97f30bbc6104be1839e39625edc63718412ef61198c50976f12cc0d94baf8b16317a5d6c3cf05792eae2c58c5c96e7073c1064b67844e06c2599c369058d2c260f88b6f036e2114624463785b6315431b8c5f001b30b4627400b829a017c11580091bca381c70b800d03550026004800b17c12bd60f081f103e6312c628816504562bb60d58d9d17592b7671f8c44956f0b4c62c4997810607946f248458372313c11b8c4a8e3309946274655822a311231bc4df0caa31141738c5306aa18dc33f862d1b2a38f46998c4900361c640f881b309821f066958c4e8e332c7c58e8c4b03d6128c0b081ab189e08ac1358c5103e61c5a32acc5f163e2c7469980170caa02e438b86a184d6313a32ac065097218bc6258111189918de1e3863704da311231bc3cd05de316a2f3c0c100ed176611b8c4e8b4b079c0e285d909e516761b18e9e846708cc627459986220c1a1f2cb1f163a162215cc3df189d01be1aa84a302ca020c0f580611d260ae4313862d1bbe3654319822700de0f7c6f2406f80de265c0618e3e87bf1df46238149022e1674628411185ce314c16d82ed18aa31b4251826f0c6e18cc113811087ab0f7c1ea854287c70f8c1f28d6e86ff0dfc647831718b10dfe18c831318ad0c0e57a8405156d0a2606086550d41081610482051ae61514104825305120bbc5f1428986062d140328289074e0f1c0898b5f079a0f2c5eb8be506ce0dfa181c28906050bf62a382fc8607152456e42058a8a082412985a503a2021c18182890a8a1524102820918822bb42cc8b5f0e320564422813717c62df421283c70bcd1c6628187190712115408d803717be0dec05d834700d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc1a1836706c20da46248c5d18ae317c0b08085178a07ac6ca80d3032901c6627806d18b22f6c006806b00be18dc610805d189a020c0f187411c2e365403b807101760d0c1b38e3918ba034e0b88ba7188901c6626808d0e4601c462b4077989a020c5ed8637184201740fa81f318be31445d68c1280e312b462f84cd0e4901be0368c59001a01ac31b8c210c5e01dc60283610a06314c62b8039051101b6169800d8d4201b428a800d17e6312a006cc5500da0b7c629826f001a317c037806d0a2a18dc6108b1f163a06e410881d9189101be1aa8e9307b605946248b5d189901b60388c5500be18dc6108c5917b60d1c0378c571da2377c31e80d5189a022c31784b9189601b406b85030a1a0de462f8b5503d6034c60281b9189101b60338c450c6e308406c850f03d201b206cc14d00d9035662a805f0c6e308462c806f18ae3b443168d9501b2036c62581e3167a035428782270572311206dc06f18ae01c435d84b918be13343b540d980de315c62a8c5900e2036462581f1025e1d7a06cc05f0c6e308476886271be605940cb8c1d18bd01be62a8c59068e18dc6108bdb00e2017c02e8005011a12e4625806f0d42035c626820f032e07cc62f8c51175a265c6ef8e17057a18cc1e382270456195206bc6cb0c5d03561a3863718422f6c02e8c4f04ca31445d6822b132e385c59e407783de2dca037c071011a12e46258c5918aa18dc610850d18be07ac06981b9189201bc10486611ab501be2868c5f18b2144458f8b1d0b1218dc61081eb01a606e46248073189a17d462e8c4f068e2f6c02f832318a609bc489806f169a117c0ae407383de2f3a038cc5500be02e4039858700ee1a840cb8e6d041e317c62c850300e2188c6254071868618dc61081eb01a606e462481cf189a17d40b2807081a718dc6108bdb002102a60fb8d7d03bd01de3508e8480e702e41f285110f8101c62d28c5d099a0732036c26918a1017e02f8c4b0d42065c62f84a318aa017c62586a1032e317c0f5806b05a60b5c1668c5918a601c43178073189a3174041806c80e701ac3178c4d0c6e308401c8c5917b6017c625849d069601cc046827d01760f9c0f98b4d17c2399a039cc59058e11540ae407186ce0d8462e8c57010a01b61668c5305ae316c31b8c210e2e05ba01bc1b902c200dc2f381850b8a16c202fc49d03e22dbc5b88c1500be316428a8e6d041a077c26d84cb05d2359a02fc49d16e231340368c5f03ce07c43af805f18aa18dc610834317b617d462e83f106c6144462b8273099a01c47508e8480e318dc6108b6f189200dc0f881b302be305402e8b1f163a08244818845188a313c5ff82391812311a036c50d09ed017e0f8800901a5012e0258d3280170d1c32840098ebe0da40b48bb6800b00b403b8c55000a0d0c1f14005800a317c0048c5d003e0094704400580e2017c0048c5d003e00140398c450152312c06a806d00ee3154251800b18a2009431b80bb04d230841b18e85041e2d8c0dc8c570a0618b462485c7039e31b4279407180be002462e807718aa02a462580d500da0dfa02fc0050152312c03b8c5500e63114036807100be317c251800b03e63142038c0b9000a02a4625800918ba01dc62a8073188a030c0538bdb18b204440fa81ef021a317c62685db0946303a02fc0050152312c0398c4500da030c10081fb18a231340a6822b0ec100160048c5d00ee31540398c45078e0f3462d800517b6035462c80b908c5001603b8c5500e631141e68c5b00123174002814d18a2119425a4005800a31440f9805f189e089c00288c118a1017e03b8c5500e631141e68c5b078e002462e80d901ae317a002c07718aa01cc62283cd18b602a4625805f00da030c11580d918be036c6f28e470676383470b8107056601c40028bf880e302a46258073188a017c061819b0b2e01c45fc410780e63114036805f1bca385c6ef80a9189601dc08c8c5481b302a4625807718aa01cc622805f00da128c093800918ba00b40428d3b18ad02a60f880a9188e03640168019003e00940158b1f163a06c40d984ab1ce9035e1b58b6a81ab007c0128bdb01760d7462c40098056002462580d503fa2d9c0048c4b01aa07f40398c45029e01dc62a83cf00da030c06b8e070106390c62640d78056041a06ac009189600ac06a80d703e2041e083849d0365035e628807718aa030c0398c4501aa053c1e7806d1c0e036c5d740d580120354625400980e63114004822b034e3142004c07718aa05cc62f84a301ae01cc622814f079e01b406181070012381a0d3c07718aa05cc62f84a301ae089c4608c4e81af01dc62a8073188a030c0f781f3189a314411580d708a105ce0398c45029e01dc62a83cf00da030c0fa835f01b6381c113822b18a209a412d40db805a02140b940a98152317c00f802503ea0d7c05d80a918be01cc6228147010201dc62a805f00da0d0c1b2836b0b96315c62e8e4f04e60f3c15b40a9815202e403b8c5501b6312c2518073188a07bc0f98c4d18a2059457a822b15da0f1c1e681ab18ba316c5ed846318b102a603b8c5501b6312c2518073188a030c00f8025034e2f6c05d8c5906ba0d6462e80a918ad069e0398c4501b6312c0d58c4f045631440d388c0835701dc62a835500e631140a3806d0102017c2e58e4f1c72365406d8c4b0946) (q (ReplayFast.packedGroup 6 0x34033806504d60432011c0230e1504be189842880b70ff46a74023825e008c02d87a901fd062e2588bc6825f008c09780b7089e08f40c7873f0e9a1d0c2a684410c8104be011823d0456062c3c484050f4604bc59d418b804608f41158d1b08121acc2fb819f031603fa0cfc19f0479062e011823d0456102468d86b30bee2cec355864300d6019c3c0818b071a36fa115c5590de61b8432084410dc9063e006806b00d2019c07f835f0ad62cbc1338bea820304040a8822e8317016c1f9412f8cce190c37f406f89b20d42011c00d025e082409784c5003e062c0978389086610c42ec841708be10d41408e99002a008c1578021031e007c07980b7061201ac03386fd0e6631c463d8c7918fe31f463b800519060c64037418b825e185c00a801f01e200840c58bfb098a1444399822b0dfa2cfc2c4422b97f61ce2097c00d04d608ac09786170ded08ae034800d00ce0dc2097c7b304560b2420b800d016a01a403380650b9e041464b8c2b03720ba41718c9302a6328464e820d03ae04bc63083190df5173e00681530e010b2600681530da108ae311861f0de208ac5a4843d1a8a0b24375422b8dc600340a9862f0b9e1524218862d0dd21bc42a9800d17f602d4033820d04d2162434c84dd03b608ac37786df18c20c645ab462f801a019c6518269045518b600f801501e22c92311c6f30c3f003400a806700ca043400f85e88c2f054c00645cf8b9e1b8c1fc86e08beb01a43a28c868bd3054c07845e789b61af2164c06b00ce2d24325843d0591176e2a784e104c9029e0538e668bb31314525435f80d601a4033835f165d173e20384010efd128e1dd8e6a8457128c035806918e608ac1e68cdc8947019c2518c9b079a33b2251c06b00d2019c25145cb8ac214022d8c41b084603fa251cc73194d0036365800d09821dd2006c00d00d601a40cb85b10b9632f465984a3198d172e26287730e2116c600a80210b61171e2398dfe801b172c2e785c7001a1dba2e7c79101fd172e2e785cb04a6140c05b80b500d6019c26184230eea13fc2ec84e50ede33fc65683cf0571173e2e583f50bb21dbc2e786f88bb301ac0338b490c9610f42ec877b09860ae43ba45d9859235143ba42c980d601a41648d7e8b9f172c2ec85db0b9e1dea2edc43507ea130c237877506de348422287708bb30f1c05b84528b97172c3bc45cf88021b722e5c4c904a5171e1e380fe8b8b10e41e244cf89c2133c28245c38f4237a421984a08b6313140c845a786aa0af22d2c41d08620f12093cd050785041e0938106852b0eac020829483b315440ec412f89ba04ba0b7c64302dd167e1f2899d096d16660458c288b2b0f2c06444cf8626133a0b2c1650fc114fe69f80c88a3f0d8c28acd6d1aed143e04e84dd1ae113ce1d080f089bf3a7429e8b18899b0dcc28444ab88063582254c41301e9123e06e8b84888f00b400e80f883fb03640fe835e869f0204213834f088d118e1ce80fa88a323343f1441f880e29ea1f8caf7080a2ae20f2c1e903ca33421f4c5571b6d0f9e20e8e5e851310c414441ab886606aa1f2c3470cfd0f8e21b8e4a87bf02f4644411d823a1ca21edc3c90e350f562098b28875f04f4050437f843a30da1b4c21b1b9103260a380c880e3075c038435f8a662d4a1aec431083e11ba1adc0ef01da12121a8c29f066d0cee146840316690c8e1b785088593137c2d342c7835e05e215cc4e505673a5c6874289883e0efa132cb510ae5096e1628567073a0fa212bc431160508e62008e5483f707ec07d4233851a352c6a6848c82db05b424a89c2845311cc68786c50f0508462718d1f0d05080621b83bc83f70b2423741f787de032c73041f5868e0de20f1c03f0522310c04941d987fa344a0e7c3fd0e9107366598cbb0456324a0b4c169091235645bb41c59c0637f434140ab8c4e16ac15b80ab1ccd06c606385ce8143013405041ab8a4a14bc69641a78aae1bb46db419586e614120c2c6710c12147c2474173851a12320b8c2ab17e905be28c83ae82d300b400e80f082cb039c46541279556049c20384091529057e7538aa4829f10fc5a041279556049c565412f870a34ba093caab080a2a7208ccabd08862b5a088ce2b15b5041e083885f10920fdc429410d9b8a043463a81211855043608f811d184d041e08385c31081041e2018c3881b720cc41a84031075036629985410481035e6d1847b0c2d035614e8cc881a7136c24d40a3850e0bcc3b3407789ba2e2a039c53f0a6208fa038c04f0146345c6fb406f884e08a2036c4651c3d017e2d78e62801b106c129400986c638d2002c00d00da31640028c4b03e212cc004400580da3164006806b00e600141a5834518be315c0fa8ec0800b313c0028c2d18bd001602f806f189a078c0368c5917b618dc610805d00ee020c6f28e17167a089c039800d00d600140388c57011a02ec0f98c5104562b72038c06f189a078c0368c5917b618dc610805d00ee0594038407780e601bc6268165189e0034035805f015a2eb40f982650176065c107808d18be140c62b84cd0b4901ce0378c4d02ca078c31b8c21189e01b462c8bdb001a01741a1836706c20da462e8c5718be01c40b8814f188901c60418e391cae3072037c637184201bc62781b9189209ac039406f80da31645ed800d00d6017c62780710c5e) (ReplayFast.packedGroup 6 0x154c21c810102b206942b986b10bd62d940358922820308542a98161020227b20d2c3e70a9213e43dc825d0be601220b0c043081227aa035cb65097a01ac7128a5882b32d9452a41258a222d5a080c5730d5611d45ab86a3050e0492021c9f10086264a035c431083a2d9408a863880cf21641b988368087010c03385530ae21ac42f5890b1c4a12f44f74043808627ca033c0670472019c08080430aa615c435885eb00d629cc4938e2514dd019e2a985710d5619c45c1886d0202010c2a985710d6217ac0338a73124e3894537823900d720ac2b782510c5e07a452b40678202154c2b886ab0ce21a0c1438b8302f611d46c781a500ce06042a985710d5619c4341828708ea01ac3648125871a2e22080c1590086154c2b886ab0ce204940808c1b1055040602181010aa615c43558671034a363c0b08239067a076211cc6411499058602181250aa615c4355867118360582080c5530ae21aac338812506e206942b786b10b42132c31981010472379c26742398aa615c43558d8f067a0e6452b82e90471133e60d8a4687330a741e84371983629a2080ca5d020229ca092c5530ae21aac33881a50d6216846c786a90fd224ac389892708ea2e0c341833d0306076448f84cf02490bd607780ed06e1010e2628042856b0f4417a8076847315bc12882388087010c45a8553008615c4355867110da2e0a021c5530ae21aac33881a5008627b42a985710d5619c40d28d8f08ea2e0c341817b050e019c0ecc683050e11d42a98c1700ea01ae490806b123d0696713897a8087154c02189ed09ae15c435586430ce22e0c3418287034a06041118921172a248a0d2cca90a722e22021c043104a20ac41481010fd105862758a5680871304021412588ea18442a982150d9201d43fa81611245010e021892914b229bc535810183020762021c5530ae21acc2fb847b042a069471d845d0202010c2218a568087154c2b886b30bc2010c75180c102490696492807514d1010e355867117061a0c0218d8f15021ac42f581a508f61aa40c08dad02fe1c3c491839b07320ad46d446418aa615c435586431056039c6b08a628b4713840ca433d9a2611d419e84ed82f60a1c03344eb8b46293211cc11704710ad623d84eb056a12920d2c47b09da06920f5c0b903d502d620180b487c70e7c1f1463b8afe13d627a81de81af13a406b4309886e2cc20f5c0b3061106c609081b0802307ac008406780ce39743b345f18be20fe420388128be320442008a0288fb1f3c200889e803b007404d80551ae108c602a82ae80b3026402c416187360582006c00d006107a620e8115047101a614380688353138c1f441618c2204145c0823102c207a40d485f10b2e11f41cc85228c7320bc11c8a5c822b04543f983a11815096e209825a8c5f10c4317463788262c9a2e7c29d06810fce55d85ce87db0fb416583f28c47153c3114119823211045624633887218be2b382c508260e740fb8e368c5b284c20088168c4715442a989c68c3f137439e443f8a9210fa30ccea51552102442345758aea1aac32186091a52089230bc37312650e0e1c186928bf715ac1ce85b08beb2a2c57c45d9852e0b222e7cdc115a916c62a485430b020efa2d6c549033e10622ccc09503bd163e08780f08ac738a41df45618a9a373a006c0ed00190dfe1bf8e788a3303746b241fb873a10c40fd4511850e118e208846283f72e1420881fa89ff045c651449f89c63a52034c43b00d104361fe810c887f0e7421f4485890a127c18a831318cd127e677831918d112166358cf5062e33c2191c32307a1049e69e8ce2801b0034093445f801a16621adc00d06b511260068484887f0034601442d801a1c62214c00d089110660068e7486e30034587435f801a1e321aec00d17310d460068e90861300343aa42fb801a382217ac00d1d050b260068e72850300345604267801a387211ec00d185d08be0068a188457003433a41d5801a0bea05dc00d017500c60068030833f0034682410d887e127a07fc4730ab63662070c51d02e502de26e866c816b0a3419d85170a322e3c246406b9b722c4201ec407007901a604e8767028a0bcc216406789ba02740ef406585f20bd201ecdb91671008e34f8194804300340438aa30062341400fc29b0401005601e8163012216b42fd400d81c20034011806b00ce01a45cb84190ac609245a483ef087a0e3400a84c30e121c8426484c70e4e1c7c68784730c321b0a00ac0ff016e01a405a8015001a008c00f81d501ee03845cb82490832008403380650986131c32387b501ce06046118c71023e320207fc0b700d2008c0708419169210f40068b970492068426482b90e9502de03480b5002a0034011801f03aa03dc0708419179a17d205ac02301c210645a4843d0986132437582b90de101a60108023001a01a403380b5049202dc37186d509862f4c0cf80ff079a043464840ff801a008c05a8249016e130c5e980ff098e1e3a0cfc021004601ac0348cb5021b060426386e8816f03840068015003e17a4070810d086203fc1e28023016e0b7c229835c821b005400f80f701fe043205ac0ff0046132405a861f01c102d6011800d0a02158405a80b709fe359c03486eb17a61e7437840ff8b62008a070c02301c210f42c780fe8043008c00a802117e1063e1378290821b))) (q (ReplayFast.packedGroup 6 0x214205acaf3152202d455a42479456379c51a41fd91c623bc6f388ec81c303840d6c8f91aea1aac3388181170625ba023c6710302061424980dd008d038601b896a81b30a3407040d7851a124a069cdb517062632023c2870b4900de25e80d702ba099421a80d7008e15bc01b82a3164a2d945c482531b8603640fe825e806f1314132843501ae011c2b7803705822e342f881ad01a6120c1298246835b0a6415382810ad606b4039c25315be08fa01bc4c501ae011c2b782c1006e034c0d6825300e500de06b856f098a011c24582e305ce0b7c1298cc3187633dc01b8cdd035b06b460042c181ae2582132c0d71131091e600807395be01ca06bc4bd01ad057e0d7824681af0e340af82a301ae136c0fb8027010e14d206bc38d02a6057c1518c1709d60e340a980d683ff14f417a8d6482bf0e34262815302be0e3426281530aee1ac42d082650a0e07fc266883084cb15dc3548d09058229020afc54d02be1864272826481af131406b438d898a0b1e4548e11115509fe21c801901de35aa06bcb4f01ad077e10d82c682071ac42d080d783be25c2023c04701ae010c2628153133e26844ca899b0e8e379a06bc0d70206131413f42c1947a289c51884e909f509fe48d85530ae61ac42d08503097a133a0efc96912da25bc2d1896282b30b7c6ab40d7808e035c081815908722d9427541598206011c06b84c502b2136c24081df0bcd07de21c80d305ea1ef20acc5530ae21ac42d0897112de258c6f3896881af056426280d7097a154c13f4159897a011c0ce84db0a8e12040ef8a5102b2100c20384c50c21035e2628159008e010c10a855302a60e3425e81f7156a2a8455982f901ad07de2018af315b6364c5784159833a07dc069847f02b2154c262827f0aa615c43558215033a07dc06984710d4611fc2a384db0902011c0ef815914a20e4416083b3150e13b454243b38aa615c435985f71be10b0656c84ed15ad07de0ac8047033a136c2a384810aa6077c52884c503ee12f413fc39904c907de14385710d56190c53c81f71ca62a1a0fbc2870ae21aac3218a790766088c25e84f705be0b8c6678ccb06e619020acc19d098a154c2b886ab042a09fc14380d308e211fc35185530ae21ac42f58159072207da0accae502b22b8a13fc5530ae21aac32186b10bd607dc53c8ae502b212f457141f78aa615c435885eb156a056425e8ab283bf14dc02480d305ce36240e1419d833a38444b7419d898a25c2081c04702a6010a023c4c50206225c0238103033a232a06bc1a101ad067608188f5042a23841c8864d1a8d040e08188951112223417c84bd033a224a081c04703be154c08141df8aa6384446f8d630fbd040e2b986b10bd6232425e850e808f0a8c25e84c5008e040c0ef888f081207dc06984711006201c40587fd0a0a20220fbc103008e077c44784090f95077e13f82a302060fd425e84c5008e11f426d80d30a7a14c41e0812503ee0b0405081c103bd11f6441888509da25b213fc103008e21d420487c8820712f42628047020615dc35885a104fe223c23e88970bb6224a23ec9e1099a26e213fc5770d62168413f847d115613b426688bc88fb22fc26688f484ff23a447284ed11cd040e26284bd008e21d42bb86b10b4221ec43c85090bb6185a023c047054613145c4853d01a62212023c431008e2d9423e40478a0610c42a382a3164a10745b28b891af214cc29e8541074212f406980f10c46011c2b886b10b4237bc284827f020506b60d6820e846b15ac2a183ef046a0122320cceb15b118e6058820e8c5b009c01484888c23216c42c885d09da20122f1cd3d0ec9178651684ed145d157e2048e7e8abb249c48f8925016a248219dc90f122a0cec4864511880e205a287c871118e3894445450589c20be41b9878489d713ac31644ed9bf6178c71244cf9236245448c89170b4624321cdc39b1aa104960928409099d13ae20483fd1025133e20088d0891b12344e5855b13bd12362ae855f15a51126563840110b5008e0118df0883310ec28742398a0a0dbc11c406b80d60cda1fcc4d5070e0fc614e879284c302e4130439999ce33e21c6ca89080629fa1b8c44d06e10cf6226833c86e32a7c67d433d822233ea131c3f110c900460dc801082f305e422f84ba84bb337408f8c96800b00d40198004822338ac0884251920e041449c411195921114088424d8172098a11cc6711b1e1a0c7058e5a83d3196c224841883b30c4c18c8c6e81c303843ab40699ac229e406e80688117022c04381de834b11d45ab84ed1705056623d84e91c4501ae13e82f080cb11d42468c1f0a45010e032882d00ca010c2038a4f00d6010c204806514da18bc218846314ea2d94143873b14e101ae021840114b60196032806b0ff501960358043080e26940218409080201ac03289a7135610c45b2406580861024200806b134e26ac4d684630d0218bc14389a3135e01944d44101850e03742e2406b82b2010c203810100d625d2080c10102b301ac3f841018202010c204840100d605642188b6512ed05660ac8439116505863e983f90fa904963ec83fd0fa901ae092806b0fa104960358043080e22bc0b08043080201ac092843116ca22c2092c1610086100403585531162049445a416180861024459806b901a010c20389e500861024200856f049a) (q (ReplayFast.packedGroup 6 0x33741f083d707ba337c27981751b4e334c0a881e50c0a2c120bacc65190a00ec2b58ba3174a07bc0ba8da519a605440484189878e04cc66a8c6505ce074c0c4808d19b230d405f86070b72377c166866b19ad074e61a8033078e09dc0e9418980aa369c0c441d384ea33645ec8cd6829b032c25141398c32098a099cc6506320a1c1b785d90bd6173c61a805d0632369c30884b70b7e174c31a845502ba055c25b85b519a6173c5d18ba506a205340f281ed03a633842c4813f05f60d9409c8c8519be33640998cb0829b334c05f807f029918466d38cd30b9e30d402e8319017e01fc25b85b50b7e174c1bc8503041a07840a6c605029a052464b8d87196117ae04683390ea117662ec8c648bb7044c64b45d985de0b6c66e8b1319ad173e1a5834919c20bec66f41e38632078a2e3c09518c9024603f8ce919c202440f68dea8b7b0c642de84b68a2b0b6466b449b99ba04847108c84868b0d1466c437597462e942c44309878e0f9217bc2d719ad0ad61738cd4853f0ddc1888bb485070b8c66e4281859e30d2133c30719b109161658cdc8423048464241f7859a3352098c1311961073e1698cd683770ba466e40a387ba325a03bc475013a0bdc1b780a2801300240ea807683130a041224101813a10ec0dd818909321d9c1e883590a2a05140e7802d050604020e7c1bb09321062080c101178106ee0dd843b013a07dc26d85470b1214e429785370a7618ec716849b005639ac0a241bb811a0a7c3b340d389ba099c06982b4835321dc4ab8951128e06ec3328d09035106ee4ab8951128e06ec0e781a9835225520e7c959128e254436186ad039d06ee4ab8951128e110c0dd8931184a0ffc3f641bb92a2251c108893d07ee0c244ab838703762532108c94d0fda0ffc10843098886027426e8955061206a449e86c707ee0dd22e2c55709c6375224dc547093615fc2a145a38ec60994228459d888618fc1f445718a9e171c6d54565803632ba2afc0830d21154e482898a8a7b0e5c22286b68a6b05ec01e415f8a8214cc0af4005800a399a298c063010a0d346f2451791f625ea288c05700a213d2287ce77078511262248d0e834f0fdc22181a68a0b107406a44fd870a173a17fc4f71ca20bfa27bc345062618d218fcdbb1b5e0f3c1a98d2517cd0c7618e831e816302c4743868d041d0d5e2b2850081df0d5c1aa8cf280b303bc02c42c98a660b221dfc71d077d056e1b5815a89e7335c1a98cde88e305942728c62820f054c08343b38842359a156c4410765061e26d8483030e126a154c53d055a067a0fbc2a903ed11661b9844308b21a2468741bb87a201dc14382f30375084614e83d10ece0dbc23840a38422028c3c244ed9a9a2dea18dc541043608742b183bf063603c2267c1810fc9127e5d0830c88ff104c18d847d81de0a946b2437f9cd237d2164c53d0a820dfa155c01f05920aac07783c488e30bcc58d44499bfa03f2216cbb30779107e0ba8aae80b30aac02c435f9d56063a04bc09704fd08e62718238853319f43608298863717641af42a18c2613cc06a4265816a010a069c43b01320a8205ac0b501a60a7423880d3016a09941e8876702020c6a132c0d308e202d413284d51a320a745fa813d07f10996224896e81b70a7419c40d384d211c405a843b171a034c26e809d0ade122c104820301520d446aa826504ce01dc1b080db0995099621684fd00ed040617182e907a1034e4b7844908fe1ec4260854d0ae21aac3388e4901a5036e583852f00920d8425d40b5807a05ec238826507ea02d461f85170ae61aac0c281011d1d02d6132847d08fe02d406d4265807a05ec23e847f0aee1aac3388b8313fe11c451782651481036e2b7841f01b512062af8511140d11f6104847c88ff054c238447d8916063401e447187fa010a22ec29d08b9095e1c2829d04ae2e242d2859d1b060ce222ecd1117110ff61fe8d750d6222a424f820911551126708897087fb35d43558671091621fc5c188828767110c467439f881211721a7c0a109e90cee01e889885eb0a341d842a7984a2a3214ccd0f07921e0a0efc48703bd007e1cf801e80430134010424782960d3a038c83d00e103862128be2807b00dc6ba86ab0ce200f407082a7048e0e3417a829904cb35d435885a10d5619c413283731bce24640c08493030a0a1c06e85c507ea158451242f5871a35d4355867112360cec13282f4871b35d43558671122a306c5174247946e27ec6ba86b10b42091a19dcd750d6617dc3558671123606042498185050e03742e28a2707ea2cea0feca8d159e0ff461240b59aea1ac42d086ab0ce2153406c81fd067635d4355867101b207f435885a1099a02d219dc4751bce24fa153c153007909966ba86ab0a9a036419d8cbf141507f65538c1b127500f61c6803d1aea1aac33881fd04ca0a9c6ba86b10b420ecc6ba86ab0ce2306c3ef88e708120dcc2b088de83fb0e3401e8d750d62168401b81fd11750ece43a8de710f10e3601b88a5008f21ac0c08db50982229a01ecd750d5619c401b80e1007a2294023829985320bd60c082c1970627fa153c29903022e0c45f4299926e384449a40479aea1ac42d086ab1b1e153413280470f2e21e2132c54d10f632fc47a40d98ce2036201ec8a5007a226a070c20901c100f644e803d0f9d097e22483fd0812) (ReplayFast.packedGroup 6 0x27c66e8347004a115401c837718ca0c440f64135876e0e9466b809f19ba0d1c0128455002a0f1c205864f0c1e36bc31e866b19b20fac1b18e0117720c4463280bf06ed04a600a8ba8807300cc1968cdb0142009422a80c10071027e0128033013d024e019802508aa00540a688db1d1218d2019c033027a319201fc2e1186900e61888325068a0dda019cb7f186a00cc01f8cd5004a005409a8cb10126325c6e183c70252336c0e9803906220c540f24129817a017422a801508ce347466f8cd9014a091c2138cd703c21b9c0df4093815e30d400a85a907bd00fe01f80bd03b500fe0128455007e337404982eb05b2336c66b83470b79024e00a8c350d5e11b466d403f8126325c01f831106320c5c66d8e1319b100fe01f80150072186c61a4093827e0f2c66f81351962009401f8143012616d4057c0af0251050e18c846719b504fe012803f028618ac2dd813f0126335c188831704cd050e00a84b1019204d4658413f8d9e0f6c66d80f388ce337a01cc3df017a1a92012c039002a009463282ed0c5230d2012c039004a0d64079413b878e063a012c039004a06ea079c04d0662050c1ba402581e6186c61a8cd9007200541698cd7004a319405283c7079234d466f4025827a01340128d3101e7336401c8015192e0ba416982ed19ba335c61a83cd014a19ac632862b0962032409d8cb08073009409f8cd500aa2e6c64b8cdb01e6337409f8cd50312335c1e682e7007230d20c5c31518c9062609f81f6821336bc6dd82b7001e042209fcb7f19b604fc61a414d86220c640508c6481e7336c01280150312335402a82e5059630d466b814d077203cc6988cdf0186325c1e7818b17cd053666d8c350182335c00a813d18ca00cc1ef85a90b5616dc0498607062233640a68c97063e260c66f418983b604fe01280f5002a04f43578c64807300545e384b1019238846584025831233740128cdb074a00e40e38cd50422335c0c7813f03de3192108c01505b630d446d85b30ba6084427b8cd904fa0c1c256831119c20d2c31a421188ae337c1b3844a83df04f40ab41c78072062466e802519b60e9414e829705ce0b3461a8cd7038e07b60c7801507be16bc2e080a50816336422b81eb9c02337a01cc025002a0f1c340803919ae055c60b82e7052e30d41d78c65014a07961868cd8827f0f9401f831906bd00e63408cdb074a005416d82cd186a335460b803911b60c1c05085ab19b212142cd813e831f0f346e18c968313009466d83a5077633540c48311031e076e5bf8c34831f005401c88db0b56166c0c782f683130eec66a802519b60e9400a82d719ae09bc0ed8b7f186a00e40c488da83b70eec66a8319038f0ebc63241c191b60c4c138818997ee16aa012c2df004a33640ba8cd504e20e9400a83c71bc2050c632803f062e0a4430e85c91b5e16cc33583df19ae0b5461a4175802a11344268cde804b384c01281ce827f09c41484091953e09941f94025804a2e94048832b0e7904ce1e680a596b60f7a048ccdd002a3354100839d1d5e38846e18cdf1962325c1e5853f07b5009618883a5002a2e9417583bb186a335401c82d119ae063c2e485b307be1d6c6324015814a30d40998cdd024232140128cdb17462e9400a83890a2604fc0ab4015804a336c00a8385070207046d3802519b6119c66f8455014a30d4099825d19ba04846428dc3078e39040488c65017a01746698e7103ca126c1838cb1048e336200ac0a5186a04cc12e8cdd024232146e18e410ad6032c0488c65017a009466d84b519a634040f581c1071633443408015168632ca0a0c0f501e203441de4091812204f464280a5186a048466e8133804a0ba466d40a5804a0bb466d4091804a336c04a8c3502ae11b466e825d024205d46424025804a024404a8c3481230244099802502ae11a42198cdd0142084204fc41d01e902460a084550266024466b8347004a2e8c5d28151186a03040c48d83014a027c64283110032014408d837719aa325c31e826f0226377c1e382b683132e945d1802503b616220a8c7a11a5a37a20a0c1570267024466b834700c600945d18ba5027a04dc0a08c851962031c0998c350182046c0908c9719ba05440f6818919aa09bc0e38cdf096a334c0f782b7078e045c164837f078610920f7c0810c4e377c6d88de5182604b40f08ce1084e08bc1b28cd883db052c66f81c787ba11320c4cba3174a06242c44151804a05045d18ba50b12054466a818980a20cd43e14151804a04dc658813d190a04cc61a812119ba119466f845502a2336421382fe82a32e940128141174616240998c35018204f464281371962031c0488cd7068e018c0e38cd10d72369c6694133812a0092048c025012a00941b78ba3174a30d40488133190a0ebc6c184dd02a205d60268d4082a309746c081499b06013409e83af061e1282099cc3502420b5c66e4091804a2e8c5d28091190a048412240918af20eba012c13319aa00940488c3505c60972048c13305690096012826d186a00946e18c85026633540908282804b04cc66a81511c82321401283e119ba0484140402598ca054471f80250b9e02fc66b80631c82321401d877d196238fc061802b02ea334c0a486b9012233420bace3f004a09a4130823c82a331940998cd50312321401d80bf00fe0b9c61a805d0242)))) (q (q (ReplayFast.packedGroup 6 0x1466c8cd704e60d3400a800b19b6030473385a90b6636bc30185d3191a0c041bc84e11c323382005c4651a6900060108c85192e03140028cd919ae0d3400a83110002336c0058cd5062e31940098c350076337c2338039078e34d201cc0410cfe00ce3158e4f096216cc0538e808027008464280c5000a33641a68015008a2fb41758cb119ba051c1e6866302121732005cc970002336c66b800b18ca00fc0028cd9002a0b740998cdc8017325c0008cdb17462e9419680510c9209ea000c31100423214062800519b2335c1398063010a005418a831318ca3354028817717da32c40a3800b018230d417281d103ae33746688cb3079a00040b180128017051c0108c85018a335c0028cd9001617546e38db10a6204b40f0842719be08bc1b58ce103ce0744668400b828e00846428cd7002a3a041e68cdd05ca30d401a8e67015e16a2002c03305d200cc66d82f7002a00e466a807f186a236c2d985d30b5236bc70680c100ba023c0028c650066002c0508c9702262f7400c8cb10102028c0a5806c81470d1c0468de503c202ec1b28ce10abe139c66881f506222d82050c033011e027c00a803919aa01fc61a88db0b5236ec5f3806d80da337a04fc021190a030c06285da811f00e466a8015011e16a446d807f1869023e1e3803919aa00cc6d78dbb07ca335c1ec80a119bd01fe2e380058066001402fc2eb001d001603f808f007233540198015186a02f400283d919be0284258805e800b30d41e3803919aa00cc0108c85002a335c00285a91b5e36ec33f80ad09e63a04051407f806600e403f800f05d6027a03fc03919aa00cc0108c85002a2f7464b80c500da337c03f80cb19ae13cc01d40cb85a200ca03fc03317ba325c0368cdf00423214062803919aa005466d82f7068e00ee5f383cf0bba393c33f403985c600ce01c803300760b3c66a403b8072032c65880cd19be008464280c700fe319466e80150cc617346dd811d019d00ce0668cdf19ba335c01c8021190a032c65880c7002a00cc15a4039819a337c0658cb100fe319466e82f30076336c190803919ad033e03d8c96819b17cc03f8c6506520c9c1ba40cb8196336c66e807f18ca033466f8363177233540108c85002a361c64b80c50cc617346d786cf1a86335a066c07f18ca04dc03f8c6505e6032c66d803b19ba115c21e8021190a1e84192832719aa33241d5846f118500ee61a80c10075032e03f8d9718c901fe0658c35002a33746a18cd707be16bc2e085ab0b3616a46d782f300fe337c0108c85001e34747578cd5078e0eac137867f0576103414a83550ae1032e176800e80ff30d405e803b99ba33640108c85186a00d400a807f19b6115c1a48e6706f616a42d98daf0ba60ddc18880cd019600ea066cdaf19b20d841b28cd719c20f2427285a68197337403f8cdb08ae30d41a480150042321401a8e670b66174c14f407f8042321461a8035002a01fc73385a91b5e347466e803b8076335203fcba3174a0c7201dc3db060e335a007c00f186a0054314400f85ce336c66a84b70b72377c00a86af186a0084642803b0196337400783a9019a145425b85b90c42377c2da831900fe018c13783e500160a4c2c9855b02fe085c38140cd8042321406280c7192e32c43398bdd0612335a007c4b70b72174405f803b03c6003c07540cb896e16e42e880bf0756198c00781e2814300846428015078e0f844628c96813f00846428cb1186a02f400a8cd50d5e06c40dd8cda8073008464280c7002a347466a803387b6366c331402591b63a2427b4021804a00cc01c8cd50042325c065809f19b6053407c8c07186a04a4079409f81a2073a010c0d119ae0084049c2d319b500865bf8c350042033465880d119ae00e466a801517462e9404988db069616a46708dbb019e0f1c06440218072335404f8033004a2e8c5d2813119be119c2308cdb029a2dfc61a8129012631941a58dcd0142338432e845f188210b401041319c4232c404f8cdd004a115400a83cb0b2a177425885d70b5e102c1d281db006600541ef80f395463192068c039013e3374019802508aa005407983a508620ef40688135192e0f3464c864f1b7603240984135804a03cc01c80f988c6370a079c0f3004a027c01c82b1070a2dfc17840f38066028463280f919b60ac401280f3192e04d423384f281e703e466d809f19ba00e466a8033004a00546038c3507be16a46d783db01e504d6019809f19ba00e466a802508aa00541e6867f0c5612c42e080c9081e32c419d80cd181903e604f8cdd00723354019802508aa0d1c0a680bf01260ddc61a863d0c36377c3678c968073027c01c8cdb05c230d4019832d18ca0b3466b805519ba00541ef85a90b5e36ec2e08135074a03e406580cd192e32c41e680c8826b027c66e802508aa005464c840b192e0f1c6e14039859a335c0198015007218f4706813b19b204d463283df03b504d619280a080730b3466b81350286027c66e834700aa00cc0128455002a2dfc61a80c1007204fc1bb8c6519b20c441ef82af0b5e170424c833b081e0f240f541438066111a09fc02508aa030401c818b06ed04ee04f8cdd1bbe04ec3354135813e00cc09a8277003e33644e78c65062a04a41738c34826b0e9466b8033002a04d41738c35027e18f470683df18ca0a74050413f8182) (q (ReplayFast.packedGroup 6 0x19407387cc80cb00940538d671115009605580a70992140429785cb16ea359c2a2815300ca26ec4e08a070ffe131c1ff89bd004a1e9c318803e80cb054c26480ab16ea359c073880100ca2012055c0a70b96359c4df80e7100d029e06e85010a66172c6b38e4d1126140429980dd1ace0cbc14483c11c9a13242a58b75111e0a1c44b8093136a110c22484c7136d024e2728373055a1a52032c0e71ace202c27281a6808b13ac2f88065008a0fd42188d79164501161fa8093008a02ac20080a680cb01944f6806502a61f6c20088d280cb019412f80ad08022072056ca5b02a6235a053c15312ed019623a85f107ea029c21c8064814f049423a85f107ea10c4032c54d0ae6345435586a90ce2087c03240a583021e9a051c3ff179502863e780a100a2207405184bf103d028e3f780ab1032029c03b803901450286028881b01420294053807700a202b4221841b102502b605283f5014e01dc3768d0e814b029440c80ab898e0142052c0a700ee02942208814814b02ac02880a5103e112405640ab81562044052881f051a203c3e787ef00722072055c05101560a1c057880f086e080429c80b70fdd02be0538077102a110402880a5103e0dcc69080ad8986206a055c0a700ee20542208051101a359c3fc80a5103e071440e40a7901a054c3e740a18992207a028c0a10d523424052881f00a2204c40e85c5102902963f78209101901460288819014a131440f40a581421ac42d0881d09c6141a050cd75104101463e788211aea1aac33886a90a9a029440780d9102210e440e80510142087c03b841100c9029640688210fde35d43558681013a137433888110fce06040c28491161a054c03b40a3901e0286050881f0bda2052050c0a11042205422082f91b2212fc40d40a1966e363c338854d01422e0c0bd87ef0f9e069401e880c814320642628e1110ae11046ba86a91a1237b440f409f82820f12049c4df006d023e1cb84451a42343c36086710cae04bc07e402d88720aaa00cc6230919001e6d38d77003234cc277802d1cf602e40248ebd000e147c0954089890e05e2007c6430cae003a03dc39d08fd01de03d8077145501ee03c84c7146501e603d807880ef01ec1c68a33098601da03fc18109262e1c112407b80f6132451984c1098a28b448a87ad145501ee03d8a3300fe131c515407f80f628cc4f58249076624542618b9d140e205c0c08c9f09da284a03dc9eb114601ec21c891500fe38dc5b280dd196e28aa03fca31102e284c68386a91a1201fc6ee8a1e80ff138c517407b9462281c40b848101ce15dc4b488a30d561ac4321816f0b421b5c2ba828702f60c8c01e4079922a15bc03c84bd145901e651989eb016a01ec5158079146101ee104896880f3266c24e84c70bc228ca03bc4c91462266c516891500db06843bb406981fa19c434b84e50a0d017e0d0805d982a000202dc0bf0b7901465c1881c809f0a3423980fd046619c414c4045854610c4592841d00a60502020ce8b198900fe4ae88f68077133c3fb403989c610ec26e8076806b1fcc70a8bf480670ffc22187be804b26cc4e089bf08b226ea010c3d316f500562a8805b15fe0dbc1798d5280270684000400f872201a2005c00b130225fc4bd8517031a094c3f8872d12f21cbc204851b01ce15dc6d08cc301ca037c355847908ee0ba47478cc106e63542005c9810a2e0634005800f04a63994661400f801606344c0897b0a2e094c66187f10802146c24789768017260420e83f50aee1aac4ba841712ee1f1c3f840058a9e040c2b94001800207dc0078cdd004232140058c35006a00040028cd9002a0eac0e08092801f0b5c000400b85b6000600082ed186a008464280350002004c005800519b2335c1398063010a00545d18ba5014a19ac0558c651c9e04dc2d98cb100f2031c2cb817d04f632cc02786488003003c6328cdb000200cc06080248067001466c800b19ae19ac72785b3001e31940008021190a0054672802580f630d2009c1570026336c0058cd7000a33645d18ba508aa00940198c65017e0c5469340338f42054419985c2804b004c66d800519b2335c1a680251869004e000815708ce337c019800519b200543be8013196100ce0ab846d00022e8c5d2803902ae119c0008155004211b41ab846b190a34dc5908e710ad61b4c228825504b20e0c6858d0d08e1002e00581570066002c1e3800117462e9408b8039859200e2012c00519b200846428015006a03040128e6719aa16cc2e9837706220c544e78c64807300846058cdd190a00540aa81171ace0584228403380160f1c000800519b200545ee83b91962337c009c4270fad002e1e38001000a33640108c85002a002c61a80350026027c5ee8cb102ea11942368cdf19b6052c21380c10e61004e1e3800100260064089401399ae33741e48cdf00160f1c0ba800100422e8c5d2843508ce045c089800f05e20b240168c65077e3a6c13d8335055d002e1e3826d0003335c64b800b00020f3466e809500be3192000c001192e001466c8cd70cd6008464280c5000a3364139834d002a189c31585ff09620c040858be701923aa41138cdf1962334c044822b03f20662005cc9719ae001466c8021190a005461a8035001600cc335400b986a000464b8cd7078e0f3c1e68cdf19ba11940108c85006a) (ReplayFast.packedGroup 6 0x17a030c0570ad608b402fc10f1a660292029c0170a9201a404980310ad60e7409340319bc218dc60b858100a61c340b48413073a163c1164017812601a42b5839d0a92017c00b8027010e18b431d8542802f017c0328c17052e0e7423e806101da005c036856b0a9200c40338b711ade094c2bf85990385019e00b806d00d215ac039405f80ca305c14b839d08fa0184076806904b6019c01881af00bd019e00b80b080cb0184209839d00ce0ef42b1806480cf0184340856b073a15242c3858100fd01862098681012601a42b5839d0a9238dc03386370bf639342c38581054a0184045843f0111005e00b8093041201b4265401788261a04034856b073a08b412d810f002e14dc2d885f30c36028a00bc413073a08b4087868100d215ac2a4865b06d2029c00b807b03d2158c2c3807e802f104c1ce822d021e096c00b80b31ba203c2053ce370c6e161c152808b0061029605182770ed901fe03f834e8147070c6c68048803b10dc00e409380d2024c386848309b61a041ea82a3182e12541a740938b022d92036c06d054610541ce806d00d215ac04985370afa028c14d876d0395028e1ce85491ba60b3411a4093812638c40368415073a158c034806501da00942a4870d0d0a18e40f482cd1a6e10f44f982b913dd019603280f0812701b4034856b073a15242c38581086e10e438682790986022624485e300ff006c20f406d882a01a41ce8dd91c5e080459385870b021c342b2816d069d01a610d806900fe104c036407f873a137404d817100a613d2036c39d0ac6161c21c8511164e142c1a7406980d201b42088431063501b60ab8069043601ea034c53b00d201b42f3815680db01a410d806d0b0e0644045406d882602cc1ce8de1089e0b342fc40698a7608742a48b850862162426b85e90c71019e14b863680c30b8c2b5810f00c10196087856b0952018616683a280bf159c162808880bb2d145a3858880ab0be429e404f9c1e34ca020c1730a3a0bd2012c26b004900fe032852100fd0096264804f007e010401285010a662dd46b3891b00aa01740d089c91916017c07a815313aa110c034405f81f60cf202ac4c9007e246c02780410a0214cc2e58b751ace015407d8c150026272440583fb1381015648d805f1392202c1ff89d4809f1324027803f0082172c6b3805f1235013e027803f1ace131c4ec404f807e013c6b384c91341013e0128287008203f433c86011ad2060401f84c9123500fe020803f050e139402784c700aa140c02085cb16ea359c02f88771202054c0d44055808213945ba8d67098e019c02a82b3088a273202ac041007e1394143804f8f3203f201fc4c70082013c5ba8d6700ce00fc01285010a66359c030403f809e010401285010a9614bc5ba8d670a8a029438387a7007e05fc10f886902a618c402a807680cf242405289c480c322440a98bbf13a219a44de404f8a0214cc0278041004a152c2e58b751ace017c03080670db6024c437406790e619a443840619ace172c28080250082131c02f8533009e152c2978b75182a000403081a3177e019c4a386691279019e2a280670c6223e2033c21500ab11cc3d381831cde08a42248d211a1e09bc1b986c1125a1c5435186690735013e02085010a5e172c5ba8d670a8a131c02f804f128a254443a88ff0c6224bc047894a809f14cc0a980fb10ee08544388873071e013c07f886f035621fa020c4c70082172c48b404180aa14042a585cb16ea359c02089c713ae274c4af84430302276c681820913b9010602a80250b96019c0c08d690c1617945c18aef00ce060401281850d8235a430685ef0c1617945c1806d0f6e0154280859107d20954051818d1a720102051c181170600940c286970a0214bc2e5820915622bf430f84cd151d01b62e58b7515a1019e02a85010b962dd45738acd0886019c034cd3919f5019e5668ae707fe218202ac5010a5e14cc2e58b751ace054c034828901f610c4033828700aa1324078806d0056187c591815908a617cc00181b5087a09340518887039a060448d81c512b5028e4eb85f5057d01b6280853300d203ec0a980250a5e172c6b3854510ce0a1c2188589092e224c10a807f131101a62638153004a14042e58b7500da19dc2f780a300d22354440838f03560bd445e40a382a6172c463406d82a6172c46381530a02172c0348153110206ac45e894111e101a62e588ea80cf2dd46b3811480cb0a3470d82f4804b009403285010a5e172c2a28c6300ce18c44b64067804a01942e5806714fa039c41b4067804a01942e58c6302a601a45ba84c90146210c431885900ce0fdc221806c8147039c5598a0706e6110c1ff806d99ee34d467d402589920374280853300ca172c1448b7502320cbc7268069004a239445e88dd11e61f741b98397014501a6032850101ba14cc2e58b7500d22a6472688d480d32dd42e5806501ce213a032c0a700ca00945ba84c9098e01a454b893900da2a6a034c4c70992029c28080dd0a9614cc5ba8e4d05120cbc1e0828711b201a456180931505029e2e58d67182a029c03280250a02037429985cb16ea359c00081a110e20a2461e844d1cde33ec1ff87c8814f0194012850101ba14cc2e58b751ace054c7268a07182a00040d087eb04a20ffc27f405d8b96359c02e406581ce0282012cd67004a))) (q (q (ReplayFast.packedGroup 6 0xba426f40158002002c1be8b6d0062136400684371af639ec2c4400d8002002c006801505d6108412981c30c62226200ac29d01aa005400e82a0802b007c20c400d886e0a7400a800d0779005600582eb07ea0ecc1c3838506de1a0400a8a9f1822044200ac44d09e2187a008c077002a227a006c5390c3d002e00584dd07e2026c14e843707a2027c20e81568017002c1fc8d83000210dc00584d5053a143a005c029086e002c0378def0bf9002e014805700a60a74005808d0bfa02e42658437031a21f40e4805903be0032005c02900ae014c34e8257053a10dc340833701b615fc02d801100160b0c1b6400b8742021c005887d013200c40cf811302bd00460008569053a021c21b8bf506d20044021887c80b7014c265402987c6360c01480530d3a0a7421b83f900ca0ce46a18285060a132c2b484b90975015e04a8d3304fe21f2029c3b312c1012e59d8076808701641ad85ac8057039c0b78574804300042c44011800236f40c940098022002420d80208013004426380090022108c010c02513d1002601589990022010c012842107ea00ac51082150012212c54980e70d9a250a004c011004a0fd4004884d1362041407387c70bbe048a004c559002200941fa844d0012281c42a8105004100260048df9014100260088025107e04142bd8008808700ac226801114a629844d48443104e0ffc0828bc913ca108408b8caa8057010c508802b08862982021c0110086132455f84c30572285a021c0110056132453382b909862992015c01109920ecc2618a050056069c03b402b944e1394511401193d228a40088d750d5619c40158ddb0086246c0c08b8315c9010e51480110412261a015c02b145200446ba86ab0ce2010c01e817b17062b942608ae08087010c51480111aea1aac6c786710a9a22840d28a24808728a44c38010805700ac47e8a29002222844a78d750d5619c45c180390a6900ae51480111aea1aac3388c1b1449004651089671142054c5148011114204040158ddb097a2a12015ca29002200ac6ed84bd15ad00ae0088a291aea1ac42d08de706e6375c25e8ae0802313145134009822e3292000c0090b0a149429685450a92160c00080f502aa09ac134807300ba08fc1208451009607c4089802b0366130402b8d851ca60592000c04300a600242a282531ae605740cb8be900b62cac41e86b500ae2f8c16b82e917ae2f7c0608011000207c403d40578a8a015c028405b8a8a094c2a4805b10462f8a02dc45505ae0ba4171846501de2f7c02d8bd480af16142c1811f02422d7c6e1805c808700242a2854904d6010a029c0090a8a152417382ef05b60bb404a806d00a609ac0838be280a7151412986a716b22e4c5f1404b8a9203d42c285450b06017458584511c7a025402582ed06820cea021c153020e038201dca4509c6290a004c0430a4a14b4004803b0d1609a4021403b8012010c296803b00d212cc00483c70a4e15242c18237021e2f5c03f8b9100e20bf45a18b2b00ae014c5ea82e90b3e2f7a03fc17b001208ec021823700d212bc5f48bd1021e01b40d781f10a8a15242c184c1041a022c21481570b16034c5f2803d07ba2f8c09c84e3060501b62a28050807709ac1348b2c8013151c004818d00fe37bc02185450a92093c5c88553007602d44c2840717c60bbc03681f106b900261e385450012093c5bf82ef00a50026040834300d20b1402182030e5612741e385850a8e14a429285450a92160c295824f00a22f5c5858073057a189c6d8826917a2020c5af822d17de046c0ea815b06c6002402e80a91aba08c40a440838efa38fc5be80c30d1d0206021872b06a101ce2c285470a8a15242c180f500e501fe2608068808701fc2a2804313e901fe292852d0a8a01ec0f981f114bd01ee1078205041501a62a38545099601a41e385250a8a14ac17782db07de186c722805280e7168c02e406980d201cc2a282050a8e063435a82530aa614942968b01047e010a039c20500d201b403485250a5a01cc134823e80e708141038b6880db15142a3818d049e2c2c5c880010aa606e405a890080d301a45b781f1036e105c1fa806d0a1a01ec16b807280f708dc11d83dd17d22f442c58be480e72fbc21e83ad00ed01b610285470a8a154c35a826b172101a60f882050366006c0158b69078e152407b805280cf15041098b9f0785019626c8e8c809301242cb405380a62f8a01fc28d030200fa030c45d04ad014e1d38b448027272c00989488093012402985730a9a0122029c05300ca1aac6c780610eb901963558d8f098a021404187c509a611ec30a406195021da2029c0610d56195c39a806500a61eba032c657162d0186268804880a70204042879f147610bc21587870f2a10f400181fa80931d3c024805300bf108c01240538e0a054c024c07700921bd403b80490f4a017c3c5808500a6053c3cd405f81ce101458a405380ee012400b873680931d64024802508421d4a024c085010228ec32c86450dfe1b62018c2590175007626e801c802f005c001862f0c66055a00bc049041200c400b82a30995012601889f50006010a018c413000600945a540178c4a3782001c39d0ad601a40368093002e1a042098031052e014c29b85b1061a0124030856b0d36017c1f6824307de0d9c001844f02a6094a02fc0570ad6) (ReplayFast.packedGroup 6 0x27b200cc00113dd004e000890a802300044f3400f93ca0006000805f02ae00040a9800d001e028403b8011141a039c3348012802300040a98077004a0fd40078011003227dc01184e50986282200cc0010022054c03b80a101ce0074263866913f2285401f8910802300040a98077014200444b78033003a2592009c01d1435004600d8010801f00c4000400d89920002003c4c3000100162638001804e00040a9801e800300bc000800b00a2000c0158077002600b401d80348003007c00080370019000600380210056003400c8001007e003c01c80048033009c0a980770056040401d84bd005213942aa80190d2900ee03b8373001d005e1c785570a45000e00b8021082a0094001824b0af9000e01d8415004a000c4b0403b8006008201bc0e700a100c62108024805700c4015403587fe1672018c027005f08240104001800228e2016c001007500ae0008a448053000451f4027800227d2010c00112e5007e00088ac8027000450e400f80022802006c001141d001e000891c800b290c000c001097a00042628009001a0004009800f000e35d403b86a91a12007c080810d0009007e27d898f12dd001600f8093000a25b200fca171bb6286a007c009001a35d435985f70026001c000887d01260114025400d8026003c00380010ade0a8c005803702f6009c00f84c5002e15b46ba86ab0d6218242d0800d004201e2006c01b0872019c03e818703fe0aa4006401f833a0002009c0010026007c4558ddb097a229a010c89b1156379c454401f8002001c0098029004212f400f4021820200dc0bd802d097a35d435580770d6216840158020805b15bc0284029800e1202013c4bd000100865068399032a376c4fe401f92e2376c4b6400f801e004e2628000801f001c000896113e6003c25e8ddb116d003e0808d750d62168403c89e31bce27c2003c001098a0b1c000800f006e38f400080070ade054c129843503862c8a003c013000d003e00780010202004e0a98e1112f9003e00084c5020225c2003c001098a054c4bf4001800e00044524007800e054c000896b000235d435985f70d56004c00f8afb15d20024220800f155a002c00b81fc801f0004201800f054d007e00480010026007c7088aea803f00046ba86a91a12004c27d84e3146d004e0098209000d004e000896a800f27b4000cd750d5619c40038001004e0cea000cd750d56004c01483a1035a10e40178001030a037401681dd1ad50006003817b007a004c01481ad0872007c35f83b5010e150401784d70a7214cc0038001073a01146ba86b10b421aac338802113e21a0c0ec850913e5007e014801302f606b401784d704ca35d43558d8f00120084245856f003e27c423a8b79037a025c26581df033d00be01485390d7a004a016c02900260e740228d750d6617dc355867100122e0c2498287030a03742d2801f13ce116c536402984ca004c0d68003005200b42a68021001227c410f89e708ea0152016cd750d5619c4249828700262e0c01481850a3222e2014cd750d5619c40098007007a05ec249828707fa359406e8184804f05ec5c188a88043009c00389e28027001c00980290042278a014c0131aea1aac3218671004e010411180d6804f001c01e80071aea1aac338817b0581007e003803c8027004c00389f6802735d435885a10026283400f89e502a6281c6f38a0a803f001c6ba86ab0ce20cec0bd8b831191004e6ba86ab0ce2004c0bd801f000e009c06b8d750d5619c45c18a48804f007c6ba86ab0ce2004c0bd8b83149d004e0d680070676007c2b780270026094c02781c2804f001c00f854d091627942ae802100ea11d452440219aea0364355401f800e00f400f8d750d5605ec33887bb1aea1aac338817b17061304558401f82f6001c6ba86ab1d1e0a343388b83030a039c41c4007835a009c6ba86ab0876027426e801f030a03740a280070041007e6ba86ab1b1e06b401386710a9a069400f40279aea1aac0138185030221aa013c00b035a13740238027086635d435885a10d56059411c8d84804f009c0b28e111b09009e6ba86ab030a060443a8d750d5606140c088711aea1aac32184ab0011007e0c08918801f100c007401b8afe007c01384f500363062013c0950615007e71e830a803b106c01240198882002200ac0490c4d0006000849e8027000427c4011800218c2006c0010a85002e030800b084200940ae400b8d0200240068013002a00440054015801a22b2005c00d0016007c45640138026137412b40138a0a10dc27e804d083a0a84006c3e700020a7421b800d078a0f0c29c801309b20ba413d83f0802710dc14e800d07860e840058d6b013a0052006c00d00021a04226801d004e002c14e8035086e12f426c81ff163200642b6824f02ce38f40b581c30a860ed4035836f05a600a454f8a3f06e2329467983cd002500a62b986b30bee02841cf8076801b1a040058091089a0074127802909ba0634662800d0aa500a614e802f086e04f46b8401d853a04f421b801d067e00b417483f0803b137426c801c803f0994452401d801600564b9800d84ca25aa005c00b001a0e140ae400d801a002c1c2836f0d020ecc00a801d01aa2dfc004818d089a007c0288553153e30cc666811f1b86325200fc077014210242b0401d85d2002a00ac00b002a)) (q (ReplayFast.packedGroup 2 0x19dc33c85ef0c02089429083b105160a3c360867d0aaa00742c684a50012000c1c787aa801308641ca852280071b0433e801d0b1a1294253835300c6066c00a82b680030014006800b000e000c00d80190002007c004808f0021007627484e5001a0072000c00113c5007e00089f2803b000453b401b8002) (ReplayFast.packedGroup 1 0x800700310006002801b0002003c00981810f7619c4337800901c603a400984730442005c2aa80030726148a004c013030206142398cfd0cde))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24695 : (runProg 6 (evenMask 217) (s24695,get4 s24695 0) p24695).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h63 h64 h76 h79 h80 h84 h88 h90 h93 h100 h109 h116 h117 h127 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u88 (R u80 (R u71 Z368 71) 80) 88)
  have u16 := (R u80 Z758 80)
  have u24 := (R u88 Z1182 88)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have good : Claims4 f s24695 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4804 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z1175 71),(R (R Z5540 u29 29) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2252,Z6632,Z2252,Z2252⟩,Z3521⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4932 u14 14) u22 22),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z1701 65),(R Z5717 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2541 121),Z7091,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3789⟩,⟨⟨Z499,(R (R Z5067 u22 22) u84 84),Z499,Z499⟩,⟨Z1894,Z5964,Z1894,Z1894⟩,⟨(R (R Z2877 u117 117) u127 127),Z7831,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4086 u14 14)⟩,⟨⟨(R u26 Z879 26),(R (R Z5245 u22 22) u32 32),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u100 Z2061 100),Z6260,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u126 Z3198 126),(R Z4558 u109 109)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4824 u29 29) u76 76) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u30 (R u26 Z1294 26) 30),(R (R (R Z5560 u29 29) u93 93) u109 109),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨(R u100 Z2282 100),Z6713,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3635⟩,⟨⟨(R Z295 u72 72),(R (R (R (R Z4971 u14 14) u29 29) u93 93) u109 109),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u100 Z1751 100),(R Z5765 u109 109),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2630,(R Z7252 u28 28),Z2630,Z2630⟩,Z3833⟩,⟨⟨Z561,(R (R Z5117 u32 32) u84 84),Z561,Z561⟩,⟨Z1954,Z6040,Z1954,Z1954⟩,(R u57 Z2947 57),(R Z4170 u84 84)⟩,⟨⟨Z926,(R (R Z5428 u29 29) u93 93),Z926,Z926⟩,⟨(R u121 Z2119 121),Z6404,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3335,(R (R Z4636 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4861 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1390,(R (R (R Z5581 u29 29) u93 93) u117 117),Z1390,Z1390⟩,⟨(R u63 Z2404 63),Z6878,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3707⟩,⟨⟨(R u7 Z341 7),(R Z5012 u14 14),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u100 Z1796 100),(R Z5794 u109 109),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u116 (R u100 Z2698 100) 116),(R Z7526 u28 28),(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,Z3882⟩,⟨⟨(R u80 Z693 80),(R Z5155 u84 84),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1976,Z6120,Z1976,Z1976⟩,(R u121 Z2963 121),Z4334⟩,⟨⟨(R Z1046 u22 22),Z5470,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2186,Z6460,Z2186,Z2186⟩,Z3382,Z4702⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4889 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5625 u32 32) u109 109),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u80 Z2484 80),(R Z6907 u28 28),(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3754⟩,⟨⟨Z444,(R (R Z5033 u14 14) u109 109),Z444,Z444⟩,⟨(R u100 Z1857 100),(R (R Z5828 u109 109) u117 117),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2826,(R Z7596 u28 28),Z2826,Z2826⟩,(R Z4010 u76 76)⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z5222 u22 22) u29 29) u32 32) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2016 71),(R Z6196 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3046 121),(R (R Z4402 u29 29) u93 93)⟩,⟨⟨Z1129,(R Z5503 u117 117),Z1129,Z1129⟩,⟨Z2224,(R Z6552 u28 28),Z2224,Z2224⟩,Z3437,(R (R Z4748 u14 14) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4809 u76 76) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 Z1223 88),(R (R Z5546 u29 29) u93 93),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2261,Z6656,Z2261,Z2261⟩,Z3564⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4955 u14 14),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1718,Z5735,Z1718,Z1718⟩,⟨(R Z2556 u117 117),Z7104,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3808⟩,⟨⟨Z515,(R Z5093 u84 84),Z515,Z515⟩,⟨(R Z1920 u117 117),Z5984,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R Z4130 u84 84)⟩,⟨⟨Z909,(R Z5298 u22 22),Z909,Z909⟩,⟨(R u100 Z2073 100),Z6276,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),Z4582⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4831 u32 32) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1352,(R (R (R Z5564 u29 29) u93 93) u109 109),Z1352,Z1352⟩,⟨(R (R Z2316 u46 46) u61 61),Z6751,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3645⟩,⟨⟨(R u7 Z305 7),(R (R (R (R Z4975 u14 14) u29 29) u93 93) u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1755,Z5771,Z1755,Z1755⟩,⟨(R u116 Z2642 116),Z7275,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3858⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z5122 u32 32) u84 84),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1960,Z6056,Z1960,Z1960⟩,(R u121 Z2951 121),(R Z4182 u84 84)⟩,⟨⟨Z940,(R (R Z5435 u32 32) u109 109),Z940,Z940⟩,⟨Z2145,Z6418,Z2145,Z2145⟩,Z3351,Z4654⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4866 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1427,(R (R Z5604 u32 32) u117 117),Z1427,Z1427⟩,⟨Z2432,Z6887,Z2432,Z2432⟩,Z3713⟩,⟨⟨(R u1 Z398 1),(R (R Z5017 u14 14) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u100 Z1845 100),Z5799,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u116 (R u100 Z2709 100) 116),Z7549,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,(R Z3903 u84 84)⟩,⟨⟨(R u7 Z719 7),(R Z5163 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1986 7),Z6136,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u121 Z2997 121) 126),Z4350⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z5478,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2194,Z6476,Z2194,Z2194⟩,Z3388,(R (R (R Z4733 u14 14) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4906 u14 14) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u88 (R u80 Z1640 80) 88),(R Z5632 u32 32),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u80 Z2493 80),(R Z6995 u28 28),(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3760⟩,⟨⟨(R u26 Z460 26),(R Z5039 u14 14),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z5839 u117 117),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u63 Z2836 63),(R Z7734 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4026 u76 76)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5228 u22 22) u29 29) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2022 71),Z6208,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z3059 121),(R (R (R Z4407 u29 29) u93 93) u117 117)⟩,⟨⟨(R u7 Z1146 7),(R (R (R (R Z5513 u29 29) u32 32) u93 93) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2236,(R Z6566 u28 28),Z2236,Z2236⟩,Z3446,(R (R (R Z4755 u32 32) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4816 u29 29) u76 76) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u88 (R (R Z1234 u72 72) u84 84) 88),(R (R (R Z5551 u29 29) u93 93) u109 109),(R u88 (R (R Z1234 u72 72) u84 84) 88),(R u88 (R (R Z1234 u72 72) u84 84) 88)⟩,⟨Z2269,Z6672,Z2269,Z2269⟩,Z3572⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z4960 u14 14),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R Z1734 u36 36),(R Z5747 u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7202,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3824⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R (R Z5106 u29 29) u84 84) u93 93),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1924,Z6000,Z1924,Z1924⟩,(R u116 (R u88 Z2917 88) 116),(R (R Z4138 u32 32) u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5307 u22 22) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u57 Z2089 57),(R Z6362 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4602⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4836 u32 32) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1365 u28 28),(R (R Z5569 u29 29) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2386 126),(R Z6796 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3661⟩,⟨⟨(R u71 Z325 71),(R (R Z4982 u14 14) u32 32),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1765,(R Z5779 u117 117),Z1765,Z1765⟩,⟨(R u116 Z2647 116),(R Z7322 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3862⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5142 u84 84),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1966,Z6080,Z1966,Z1966⟩,(R u121 Z2955 121),(R Z4218 u22 22)⟩,⟨⟨(R Z964 u84 84),(R (R Z5439 u32 32) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6428,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3357,Z4662⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4872 u76 76) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5615 u32 32),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6892,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3727⟩,⟨⟨(R u65 Z422 65),(R Z5022 u14 14),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u100 Z1849 100),(R Z5807 u117 117),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7568 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z3974 u14 14) u76 76)⟩,⟨⟨(R u7 Z725 7),(R Z5172 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u7 Z1993 7),Z6160,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3021 57),(R (R Z4380 u29 29) u93 93)⟩,⟨⟨(R u88 Z1105 88),Z5488,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2210,(R Z6534 u28 28),Z2210,Z2210⟩,Z3415,(R (R (R Z4738 u14 14) u32 32) u76 76)⟩⟩,⟨⟨⟨Z155,(R (R Z4911 u14 14) u84 84),Z155,Z155⟩,⟨(R u1 Z1666 1),(R (R Z5639 u32 32) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,Z7039,Z2507,Z2507⟩,Z3776⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5047 u14 14) u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u100 Z1866 100),Z5844,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u63 Z2842 63),(R Z7743 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R Z4038 u76 76)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5232 u22 22) u29 29) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2038,Z6224,Z2038,Z2038⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z4438 u32 32) u109 109)⟩,⟨⟨(R u88 (R u71 Z1161 71) 88),(R (R (R (R Z5517 u29 29) u32 32) u93 93) u117 117),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨Z2240,Z6584,Z2240,Z2240⟩,Z3500,(R (R (R Z4771 u22 22) u32 32) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4820 u29 29) u76 76) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R (R Z5555 u29 29) u93 93) u117 117),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2274,Z6692,Z2274,Z2274⟩,Z3613⟩,⟨⟨Z291,(R (R (R (R Z4966 u14 14) u29 29) u32 32) u93 93),Z291,Z291⟩,⟨(R u100 Z1741 100),Z5756,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u116 Z2602 116),Z7224,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3828⟩,⟨⟨(R Z545 u79 79),(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1937,Z6020,Z1937,Z1937⟩,(R u57 Z2940 57),(R Z4151 u84 84)⟩,⟨⟨Z919,(R (R (R Z5423 u29 29) u93 93) u109 109),Z919,Z919⟩,⟨(R u57 Z2097 57),Z6380,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3322,Z4614⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4855 u76 76) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1376,(R (R Z5575 u29 29) u93 93),Z1376,Z1376⟩,⟨(R u126 Z2393 126),(R Z6840 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3689⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4987 u14 14) u32 32) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1788 u36 36),Z5786,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2658,Z7498,Z2658,Z2658⟩,Z3868⟩,⟨⟨(R u80 Z682 80),(R Z5148 u84 84),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1972,Z6100,Z1972,Z1972⟩,(R u121 Z2959 121),(R (R Z4313 u29 29) u93 93)⟩,⟨⟨Z973,(R Z5460 u117 117),Z973,Z973⟩,⟨Z2175,Z6440,Z2175,Z2175⟩,Z3375,Z4686⟩⟩,⟨⟨⟨Z87,(R Z4884 u76 76),Z87,Z87⟩,⟨Z1584,(R Z5620 u32 32),Z1584,Z1584⟩,⟨(R (R Z2475 u46 46) u64 64),Z6896,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3737⟩,⟨⟨(R u65 Z431 65),(R Z5026 u14 14),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u100 Z1853 100),(R (R Z5819 u109 109) u117 117),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u126 Z2815 126),(R Z7591 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R (R Z3995 u29 29) u76 76) u93 93)⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),(R Z5181 u84 84),(R u80 (R (R Z807 u76 76) u79 79) 80),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,⟨(R u71 Z2007 71),Z6182,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u63 (R u57 Z3031 57) 63),(R (R (R Z4391 u29 29) u93 93) u109 109)⟩,⟨⟨(R u88 Z1115 88),Z5496,(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨Z2220,(R Z6544 u28 28),Z2220,Z2220⟩,Z3427,(R (R Z4744 u14 14) u76 76)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R (R Z4917 u14 14) u84 84) u117 117),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u65 Z1694 65),(R (R Z5648 u32 32) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2516 57),Z7087,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3783⟩,⟨⟨(R Z491 u90 90),(R (R (R (R Z5059 u22 22) u29 29) u84 84) u93 93),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1879,(R Z5853 u117 117),Z1879,Z1879⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7760 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R (R Z4070 u14 14) u32 32)⟩,⟨⟨Z859,(R (R Z5240 u22 22) u32 32),Z859,Z859⟩,⟨(R Z2053 u36 36),Z6244,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u116 Z3106 116),(R Z4458 u32 32)⟩,⟨⟨(R u71 Z1169 71),(R (R Z5533 u29 29) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2245,Z6602,Z2245,Z2245⟩,Z3509,(R (R (R Z4799 u29 29) u76 76) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4805 u76 76) u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1210 88),(R (R Z5542 u29 29) u93 93),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2254,Z6636,Z2254,Z2254⟩,Z3522⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4933 u14 14) u22 22) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z1703 65),Z5719,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),Z7092,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3803⟩,⟨⟨Z500,(R (R (R Z5069 u22 22) u84 84) u117 117),Z500,Z500⟩,⟨Z1897,Z5968,Z1897,Z1897⟩,Z2878,(R Z4103 u14 14)⟩,⟨⟨(R u26 Z884 26),(R Z5270 u22 22),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z2064,Z6264,Z2064,Z2064⟩,(R u126 Z3204 126),Z4570⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4828 u32 32) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R (R (R Z5561 u29 29) u93 93) u109 109),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R u100 Z2285 100),Z6734,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3641⟩,⟨⟨(R Z296 u72 72),(R (R (R Z4972 u14 14) u29 29) u93 93),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u100 Z1752 100),Z5768,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2632,(R Z7253 u28 28),Z2632,Z2632⟩,Z3835⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z5118 u32 32) u84 84),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1955,Z6046,Z1955,Z1955⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4172 u84 84)⟩,⟨⟨Z932,(R Z5432 u32 32),Z932,Z932⟩,⟨(R u121 Z2125 121),(R Z6410 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3337,(R Z4642 u109 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4863 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1391,(R (R (R Z5582 u29 29) u93 93) u117 117),Z1391,Z1391⟩,⟨(R u63 Z2407 63),Z6882,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3708⟩,⟨⟨Z387,(R Z5014 u14 14),Z387,Z387⟩,⟨(R u100 Z1797 100),Z5796,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u116 (R u100 Z2700 100) 116),(R Z7527 u28 28),(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,Z3883⟩,⟨⟨Z696,(R (R Z5157 u84 84) u109 109),Z696,Z696⟩,⟨Z1977,Z6124,Z1977,Z1977⟩,(R u121 Z2964 121),(R Z4338 u109 109)⟩,⟨⟨(R (R Z1047 u22 22) u29 29),(R Z5473 u109 109),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨Z2187,Z6464,Z2187,Z2187⟩,Z3384,Z4703⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4895 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R Z5626 u32 32) u109 109),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2485,(R Z6949 u28 28),Z2485,Z2485⟩,Z3756⟩,⟨⟨(R u26 Z450 26),(R Z5036 u14 14),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5829 u109 109),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u63 Z2827 63),Z7615,(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R Z4014 u76 76)⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5224 u22 22) u29 29) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2018 71),Z6200,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z3047 121),(R (R Z4404 u29 29) u93 93)⟩,⟨⟨(R u7 Z1141 7),(R (R (R Z5510 u29 29) u32 32) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2226,(R Z6554 u28 28),Z2226,Z2226⟩,Z3441,(R (R Z4749 u14 14) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4810 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u88 (R (R Z1229 u72 72) u84 84) 88),(R (R (R Z5547 u29 29) u93 93) u117 117),(R u88 (R (R Z1229 u72 72) u84 84) 88),(R u88 (R (R Z1229 u72 72) u84 84) 88)⟩,⟨(R Z2264 u36 36),Z6660,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3568⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4956 u14 14),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1720,Z5738,Z1720,Z1720⟩,⟨Z2560,(R Z7133 u28 28),Z2560,Z2560⟩,Z3818⟩,⟨⟨Z517,(R (R (R (R Z5102 u29 29) u32 32) u84 84) u93 93),Z517,Z517⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5990 u28 28),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,(R u116 Z2910 116),(R (R (R Z4134 u29 29) u84 84) u93 93)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5301 u22 22),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z2080 u72 72),Z6280,(R Z2080 u72 72),(R Z2080 u72 72)⟩,(R u63 Z3231 63),Z4583⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4832 u32 32) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1358,(R (R Z5566 u29 29) u93 93),Z1358,Z1358⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6754 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3647⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4976 u14 14) u29 29) u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1756,Z5772,Z1756,Z1756⟩,⟨(R u116 Z2643 116),Z7287,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3859⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R (R Z5124 u32 32) u84 84),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨Z1962,(R Z6062 u28 28),Z1962,Z1962⟩,(R u121 Z2952 121),(R (R (R Z4200 u22 22) u29 29) u93 93)⟩,⟨⟨Z943,(R Z5436 u32 32),Z943,Z943⟩,⟨Z2151,Z6422,Z2151,Z2151⟩,Z3352,Z4655⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4868 u76 76) u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5608 u32 32),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2449 u79 79) u109 109),Z6888,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3716⟩,⟨⟨(R u65 Z415 65),(R Z5018 u14 14),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u100 Z1846 100),Z5800,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z7557,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3915⟩,⟨⟨(R u7 Z720 7),(R (R Z5165 u84 84) u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1987 7),Z6144,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3018,Z4358⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z5479,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2196,Z6480,Z2196,Z2196⟩,Z3390,(R (R (R Z4734 u14 14) u22 22) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z4907 u14 14) u29 29) u84 84) u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u88 (R u80 Z1649 80) 88),(R Z5633 u32 32),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u80 Z2495 80),(R Z6996 u28 28),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3762⟩,⟨⟨(R Z462 u14 14),(R Z5042 u14 14),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u100 Z1862 100),Z5840,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2837,(R Z7735 u28 28),Z2837,Z2837⟩,(R Z4030 u76 76)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5229 u22 22) u29 29) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2023 71),Z6212,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3060 121),(R (R (R Z4408 u29 29) u93 93) u117 117)⟩,⟨⟨(R u7 Z1148 7),(R (R (R Z5514 u29 29) u32 32) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2237,Z6572,Z2237,Z2237⟩,Z3489,(R (R Z4758 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4817 u29 29) u76 76) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1235,(R (R Z5552 u29 29) u93 93),Z1235,Z1235⟩,⟨(R u100 Z2270 100),Z6676,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3579⟩,⟨⟨(R Z269 u14 14),(R Z4961 u14 14),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1735 u36 36),(R Z5753 u109 109),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7205 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3825⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R (R (R Z5107 u29 29) u84 84) u93 93) u109 109),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1925,Z6004,Z1925,Z1925⟩,(R u88 Z2920 88),(R (R Z4139 u32 32) u84 84)⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5418 u29 29) u32 32) u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u57 Z2091 57),Z6370,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3317,(R Z4606 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4849 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1372,(R (R Z5570 u29 29) u93 93),Z1372,Z1372⟩,⟨(R u126 Z2388 126),Z6803,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3663⟩,⟨⟨(R u71 Z326 71),(R (R Z4984 u14 14) u32 32),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1779,Z5780,Z1779,Z1779⟩,⟨(R u116 Z2649 116),(R Z7491 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3863⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R Z5143 u84 84),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z1968,Z6082,Z1968,Z1968⟩,(R u121 Z2956 121),(R Z4230 u22 22)⟩,⟨⟨(R Z966 u84 84),Z5454,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6432,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3359,Z4666⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4874 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5617 u32 32) u109 109),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z6893,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3729⟩,⟨⟨(R u65 Z424 65),(R Z5023 u14 14),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5809,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7588 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z3976 u14 14) u76 76)⟩,⟨⟨(R u80 Z800 80),(R Z5176 u84 84),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u7 Z1995 7),Z6168,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3022 57),(R (R Z4383 u29 29) u93 93)⟩,⟨⟨(R u88 Z1106 88),Z5489,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2212,(R Z6536 u28 28),Z2212,Z2212⟩,Z3422,(R (R Z4741 u14 14) u76 76)⟩⟩,⟨⟨⟨Z158,(R (R Z4912 u14 14) u84 84),Z158,Z158⟩,⟨(R u1 Z1672 1),(R Z5640 u32 32),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),Z7040,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3778⟩,⟨⟨(R Z488 u76 76),(R Z5048 u14 14),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1871,(R Z5847 u117 117),Z1871,Z1871⟩,⟨Z2848,(R Z7751 u28 28),Z2848,Z2848⟩,(R Z4042 u76 76)⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5233 u22 22) u29 29) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2044,Z6230,Z2044,Z2044⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4446 u32 32)⟩,⟨⟨(R u88 (R u71 Z1163 71) 88),(R (R (R Z5518 u29 29) u32 32) u93 93),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨Z2241,Z6588,Z2241,Z2241⟩,Z3501,(R (R Z4774 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4821 u29 29) u76 76) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1276 121),(R (R Z5556 u29 29) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u100 Z2276 100),Z6700,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3620⟩,⟨⟨Z292,(R (R (R Z4968 u14 14) u29 29) u93 93),Z292,Z292⟩,⟨Z1743,Z5758,Z1743,Z1743⟩,⟨Z2611,(R Z7248 u28 28),Z2611,Z2611⟩,Z3829⟩,⟨⟨Z548,(R (R (R Z5112 u29 29) u84 84) u93 93),Z548,Z548⟩,⟨Z1951,Z6028,Z1951,Z1951⟩,(R u57 Z2941 57),(R Z4154 u84 84)⟩,⟨⟨Z921,(R (R Z5424 u29 29) u93 93),Z921,Z921⟩,⟨(R u57 Z2099 57),Z6382,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3323,Z4615⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4857 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1384,(R (R (R Z5577 u29 29) u93 93) u117 117),Z1384,Z1384⟩,⟨(R u126 Z2394 126),(R Z6844 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3690⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),(R Z5006 u14 14),(R (R (R u71 Z333 71) u72 72) u79 79),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨(R Z1789 u36 36),(R Z5790 u109 109),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2665,(R Z7522 u28 28),Z2665,Z2665⟩,Z3875⟩,⟨⟨Z683,(R Z5150 u84 84),Z683,Z683⟩,⟨Z1973,Z6104,Z1973,Z1973⟩,(R u121 Z2960 121),(R (R Z4316 u29 29) u93 93)⟩,⟨⟨(R (R (R Z992 u24 24) u28 28) u52 52),Z5464,(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨Z2177,Z6448,Z2177,Z2177⟩,Z3376,(R Z4695 u117 117)⟩⟩,⟨⟨⟨Z88,(R (R Z4885 u76 76) u117 117),Z88,Z88⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R Z5621 u32 32) u117 117),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6897,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3738⟩,⟨⟨Z436,(R Z5027 u14 14),Z436,Z436⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5820 u109 109),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u126 Z2816 126),(R Z7592 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R (R Z3996 u29 29) u76 76) u93 93)⟩,⟨⟨(R u80 (R (R Z808 u72 72) u79 79) 80),(R (R Z5183 u84 84) u117 117),(R u80 (R (R Z808 u72 72) u79 79) 80),(R u80 (R (R Z808 u72 72) u79 79) 80)⟩,⟨(R u71 Z2010 71),Z6184,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3032 57),(R (R (R Z4392 u29 29) u93 93) u109 109)⟩,⟨⟨(R u88 Z1118 88),(R Z5499 u117 117),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2221,(R Z6546 u28 28),Z2221,Z2221⟩,Z3428,(R (R Z4745 u14 14) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z4918 u14 14) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u65 Z1695 65),Z5710,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),Z7088,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3784⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z5060 u22 22) u32 32) u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1885,(R Z5857 u117 117),Z1885,Z1885⟩,⟨(R Z2874 u117 117),(R Z7763 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4078 u14 14)⟩,⟨⟨Z864,(R (R Z5241 u22 22) u32 32),Z864,Z864⟩,⟨(R Z2055 u36 36),Z6248,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u116 Z3117 116),(R Z4462 u32 32)⟩,⟨⟨(R u71 Z1171 71),(R (R Z5536 u29 29) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2246,Z6608,Z2246,Z2246⟩,Z3515,(R (R Z4800 u32 32) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4806 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u88 Z1212 88),(R (R (R Z5543 u29 29) u93 93) u109 109),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2255,Z6644,Z2255,Z2255⟩,Z3524⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4934 u14 14) u22 22),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z1704 65),(R Z5727 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),(R Z7097 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3805⟩,⟨⟨Z503,(R (R Z5071 u22 22) u84 84),Z503,Z503⟩,⟨Z1898,Z5976,Z1898,Z1898⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4115 u14 14)⟩,⟨⟨(R Z887 u22 22),(R Z5271 u22 22),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u100 Z2067 100),Z6268,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u126 Z3205 126),Z4571⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4829 u32 32) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R (R Z5562 u29 29) u93 93) u109 109) u117 117),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2291 u76 76),Z6735,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3642⟩,⟨⟨(R Z297 u72 72),(R (R (R Z4973 u14 14) u29 29) u93 93),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u100 Z1753 100),Z5769,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2634 u52 52),(R Z7254 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3837⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z5120 u32 32) u84 84),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1957,Z6048,Z1957,Z1957⟩,(R u121 Z2949 121),(R (R Z4176 u84 84) u117 117)⟩,⟨⟨Z935,(R Z5433 u32 32),Z935,Z935⟩,⟨Z2136,(R Z6412 u28 28),Z2136,Z2136⟩,Z3339,(R Z4643 u109 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4864 u76 76) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1392,(R (R Z5584 u29 29) u93 93),Z1392,Z1392⟩,⟨(R u63 Z2413 63),Z6884,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3710⟩,⟨⟨(R u1 Z389 1),(R Z5015 u14 14),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u100 Z1799 100),Z5797,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u116 (R u100 Z2704 100) 116),(R Z7528 u28 28),(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,Z3884⟩,⟨⟨(R Z703 u94 94),(R Z5158 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u7 Z1981 7),(R Z6130 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R u121 Z2992 121) 126),Z4342⟩,⟨⟨(R Z1049 u29 29),Z5475,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2188,Z6468,Z2188,Z2188⟩,Z3385,(R Z4711 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4901 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u88 Z1637 88),(R (R Z5627 u32 32) u109 109),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u80 Z2487 80),(R Z6961 u28 28),(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3758⟩,⟨⟨(R u26 Z454 26),(R Z5037 u14 14),(R u26 Z454 26),(R u26 Z454 26)⟩,⟨(R u100 Z1859 100),(R (R Z5832 u109 109) u117 117),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u63 Z2830 63),Z7627,(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R (R Z4018 u76 76) u109 109)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5226 u22 22) u29 29) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2019 71),Z6202,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3048 121),(R (R (R Z4405 u29 29) u93 93) u117 117)⟩,⟨⟨(R u7 Z1143 7),(R (R (R Z5511 u29 29) u32 32) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2232,(R Z6558 u28 28),Z2232,Z2232⟩,Z3443,(R (R (R Z4751 u22 22) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z4813 u29 29) u32 32) u76 76) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u88 (R (R Z1231 u72 72) u84 84) 88),(R (R Z5548 u29 29) u93 93),(R u88 (R (R Z1231 u72 72) u84 84) 88),(R u88 (R (R Z1231 u72 72) u84 84) 88)⟩,⟨(R Z2266 u36 36),Z6664,(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3569⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4958 u14 14) u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1729,(R Z5739 u117 117),Z1729,Z1729⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7155,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3820⟩,⟨⟨Z519,(R (R (R Z5104 u29 29) u84 84) u93 93),Z519,Z519⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5992 u28 28),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,(R u116 (R u88 Z2911 88) 116),(R (R (R Z4136 u29 29) u84 84) u93 93)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5303 u22 22) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2083,Z6284,Z2083,Z2083⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4590 u109 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4834 u32 32) u76 76) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1359,(R (R Z5567 u29 29) u93 93),Z1359,Z1359⟩,⟨(R (R Z2320 u46 46) u61 61),Z6761,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3649⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4977 u14 14) u29 29) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1758,(R Z5775 u117 117),Z1758,Z1758⟩,⟨(R u116 Z2645 116),Z7289,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3860⟩,⟨⟨(R Z625 u29 29),(R Z5139 u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1963,Z6068,Z1963,Z1963⟩,(R u121 Z2953 121),(R (R Z4201 u22 22) u32 32)⟩,⟨⟨Z954,(R Z5437 u32 32),Z954,Z954⟩,⟨(R (R Z2157 u46 46) u58 58),Z6424,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3353,(R Z4658 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4869 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5611 u32 32),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6889,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3718⟩,⟨⟨(R u65 Z418 65),(R Z5019 u14 14),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5802,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2735,Z7561,Z2735,Z2735⟩,(R (R Z3918 u29 29) u93 93)⟩,⟨⟨(R u7 Z722 7),(R (R Z5166 u84 84) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1990 7),Z6148,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u63 (R u57 Z3019 57) 63),Z4362⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z5482 u109 109),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2198,Z6484,Z2198,Z2198⟩,Z3412,(R (R Z4736 u14 14) u76 76)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4908 u14 14) u32 32) u84 84),Z141,Z141⟩,⟨Z1659,(R (R Z5634 u32 32) u117 117),Z1659,Z1659⟩,⟨(R u80 Z2498 80),Z7017,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3763⟩,⟨⟨Z473,(R (R Z5043 u14 14) u117 117),Z473,Z473⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5841,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨Z2838,(R Z7737 u28 28),Z2838,Z2838⟩,(R Z4031 u76 76)⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5230 u22 22) u29 29) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2024,Z6214,Z2024,Z2024⟩,(R Z3069 u127 127),(R (R Z4414 u29 29) u93 93)⟩,⟨⟨(R u7 Z1149 7),(R (R (R Z5515 u29 29) u32 32) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2238,Z6576,Z2238,Z2238⟩,Z3495,(R (R Z4762 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z4818 u29 29) u76 76) u93 93) u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5553 u29 29) u93 93),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2271,Z6680,Z2271,Z2271⟩,Z3608⟩,⟨⟨(R Z270 u22 22),(R (R Z4962 u14 14) u117 117),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1736 u36 36),Z5754,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u116 Z2590 116),Z7212,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3826⟩,⟨⟨(R Z543 u76 76),(R (R (R Z5108 u29 29) u84 84) u93 93),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1928,Z6008,Z1928,Z1928⟩,(R u116 (R u88 Z2923 88) 116),(R Z4147 u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5420 u29 29) u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u57 Z2093 57),Z6374,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3318,(R Z4607 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4852 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1373,(R (R (R Z5573 u29 29) u93 93) u117 117),Z1373,Z1373⟩,⟨(R u126 Z2390 126),(R Z6808 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3665⟩,⟨⟨(R u71 Z328 71),(R (R Z4985 u14 14) u32 32),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1782,(R Z5783 u117 117),Z1782,Z1782⟩,⟨Z2651,Z7494,Z2651,Z2651⟩,Z3864⟩,⟨⟨(R u80 Z679 80),(R (R Z5144 u84 84) u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1969,Z6084,Z1969,Z1969⟩,(R u121 Z2957 121),(R (R Z4239 u22 22) u117 117)⟩,⟨⟨(R Z967 u84 84),Z5455,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2166,Z6436,Z2166,Z2166⟩,Z3372,Z4674⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4876 u76 76) u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1553,(R Z5618 u32 32),Z1553,Z1553⟩,⟨Z2454,Z6894,Z2454,Z2454⟩,Z3732⟩,⟨⟨(R u65 Z427 65),(R Z5024 u14 14),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u100 Z1851 100),(R Z5817 u109 109),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u126 Z2812 126),(R Z7589 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R u80 (R (R (R Z805 u72 72) u76 76) u79 79) 80),(R (R Z5179 u84 84) u117 117),(R u80 (R (R (R Z805 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z805 u72 72) u76 76) u79 79) 80)⟩,⟨(R u7 Z1996 7),Z6172,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u63 (R u57 Z3029 57) 63),(R (R Z4386 u29 29) u93 93)⟩,⟨⟨Z1112,Z5491,Z1112,Z1112⟩,⟨Z2217,(R Z6538 u28 28),Z2217,Z2217⟩,Z3424,(R (R Z4742 u14 14) u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4914 u14 14) u84 84),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u65 Z1689 65),(R (R Z5643 u32 32) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2512 57),(R Z7043 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3780⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5051 u14 14) u117 117),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1874,(R Z5848 u117 117),Z1874,Z1874⟩,⟨Z2857,(R Z7754 u28 28),Z2857,Z2857⟩,(R Z4043 u76 76)⟩,⟨⟨(R u65 Z854 65),(R (R Z5237 u22 22) u32 32),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2050,Z6232,Z2050,Z2050⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4450 u32 32)⟩,⟨⟨(R u88 (R u71 Z1165 71) 88),(R (R (R Z5519 u29 29) u32 32) u93 93),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨Z2242,Z6592,Z2242,Z2242⟩,Z3503,(R (R Z4777 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z4822 u29 29) u76 76) u93 93) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1277 121),(R (R Z5557 u29 29) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u100 Z2279 100),Z6706,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3632⟩,⟨⟨Z293,(R (R (R Z4969 u14 14) u29 29) u93 93),Z293,Z293⟩,⟨(R u100 Z1749 100),Z5759,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2613,(R Z7249 u28 28),Z2613,Z2613⟩,Z3830⟩,⟨⟨Z550,(R (R (R Z5113 u29 29) u84 84) u93 93),Z550,Z550⟩,⟨Z1952,Z6030,Z1952,Z1952⟩,(R u57 Z2945 57),(R Z4162 u84 84)⟩,⟨⟨Z922,(R (R Z5426 u29 29) u93 93),Z922,Z922⟩,⟨(R u121 Z2112 121),Z6392,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3326,(R Z4631 u109 109)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4859 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1388,(R (R Z5578 u29 29) u93 93),Z1388,Z1388⟩,⟨Z2401,(R Z6845 u28 28),Z2401,Z2401⟩,Z3691⟩,⟨⟨(R u7 Z335 7),(R Z5007 u14 14),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1790 u36 36),(R Z5791 u109 109),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u116 (R u100 Z2695 100) 116),(R Z7524 u28 28),(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,Z3880⟩,⟨⟨(R u80 Z689 80),(R Z5151 u84 84),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1974,Z6108,Z1974,Z1974⟩,(R u121 Z2961 121),Z4328⟩,⟨⟨Z1023,Z5467,Z1023,Z1023⟩,⟨Z2183,(R Z6454 u28 28),Z2183,Z2183⟩,Z3378,Z4698⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4886 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5622 u32 32),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6898,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3739⟩,⟨⟨Z440,(R (R Z5031 u14 14) u109 109),Z440,Z440⟩,⟨(R u100 Z1855 100),(R Z5821 u109 109),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u126 Z2818 126),(R Z7593 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z3998 u32 32) u76 76)⟩,⟨⟨(R u80 (R (R (R Z809 u72 72) u76 76) u79 79) 80),(R Z5216 u22 22),(R u80 (R (R (R Z809 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z809 u72 72) u76 76) u79 79) 80)⟩,⟨(R u71 Z2012 71),Z6188,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3033 57),(R (R Z4399 u29 29) u93 93)⟩,⟨⟨Z1121,Z5500,Z1121,Z1121⟩,⟨Z2222,(R Z6548 u28 28),Z2222,Z2222⟩,Z3430,(R (R Z4746 u14 14) u76 76)⟩⟩,⟨⟨⟨Z194,(R (R (R (R Z4923 u14 14) u22 22) u29 29) u93 93),Z194,Z194⟩,⟨(R u65 Z1698 65),Z5712,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2524 57),Z7089,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3786⟩,⟨⟨Z496,(R (R (R Z5065 u22 22) u84 84) u109 109),Z496,Z496⟩,⟨Z1888,(R Z5863 u117 117),Z1888,Z1888⟩,⟨(R (R Z2875 u117 117) u127 127),Z7824,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R Z4082 u14 14)⟩,⟨⟨(R u26 Z866 26),(R (R (R Z5243 u22 22) u32 32) u117 117),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u100 Z2057 100),(R Z6254 u28 28),(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R Z3120 u128 128),(R Z4524 u109 109)⟩,⟨⟨(R u71 Z1172 71),(R (R Z5537 u29 29) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2248,Z6626,Z2248,Z2248⟩,Z3517,(R Z4802 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4808 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 Z1217 88),(R (R Z5544 u29 29) u93 93),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2258,Z6652,Z2258,Z2258⟩,Z3525⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4952 u14 14) u29 29) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1712,(R (R Z5728 u109 109) u117 117),Z1712,Z1712⟩,⟨(R u121 Z2548 121),Z7103,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3806⟩,⟨⟨Z514,(R Z5092 u84 84),Z514,Z514⟩,⟨(R Z1919 u109 109),Z5980,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R Z4129 u84 84)⟩,⟨⟨Z897,(R (R (R Z5288 u22 22) u109 109) u117 117),Z897,Z897⟩,⟨(R u100 Z2068 100),Z6272,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u126 Z3207 126),(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4830 u32 32) u76 76) u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1341,(R (R (R Z5563 u29 29) u93 93) u109 109),Z1341,Z1341⟩,⟨Z2310,(R Z6738 u28 28),Z2310,Z2310⟩,Z3644⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4974 u14 14) u29 29) u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u100 Z1754 100),(R Z5770 u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2635 u52 52),Z7258,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3854⟩,⟨⟨Z599,(R (R Z5121 u32 32) u84 84),Z599,Z599⟩,⟨Z1959,Z6052,Z1959,Z1959⟩,(R u121 Z2950 121),(R Z4178 u84 84)⟩,⟨⟨Z938,(R Z5434 u32 32),Z938,Z938⟩,⟨Z2140,Z6416,Z2140,Z2140⟩,Z3341,Z4650⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4865 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1393,(R Z5602 u32 32),Z1393,Z1393⟩,⟨Z2423,Z6885,Z2423,Z2423⟩,Z3712⟩,⟨⟨(R u1 Z392 1),(R Z5016 u14 14),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1817,(R Z5798 u117 117),Z1817,Z1817⟩,⟨(R u116 (R u100 Z2706 100) 116),(R Z7530 u28 28),(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,Z3885⟩,⟨⟨(R u7 Z716 7),(R Z5159 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1984 7),(R Z6132 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R u121 Z2996 121) 126),Z4346⟩,⟨⟨(R Z1072 u117 117),Z5476,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2189,Z6472,Z2189,Z2189⟩,Z3386,Z4722⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4904 u14 14) u22 22) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u80 Z1638 80),(R (R Z5629 u32 32) u109 109),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u80 Z2489 80),(R Z6993 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3759⟩,⟨⟨(R u26 Z456 26),(R (R Z5038 u14 14) u117 117),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5838,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z2832,Z7631,Z2832,Z2832⟩,(R (R Z4020 u76 76) u109 109)⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z5227 u22 22) u29 29) u93 93) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2021 71),Z6206,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z3058 121),(R (R (R Z4406 u29 29) u93 93) u117 117)⟩,⟨⟨(R u7 Z1145 7),(R (R (R Z5512 u29 29) u32 32) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2233,(R Z6560 u28 28),Z2233,Z2233⟩,Z3445,(R (R (R (R Z4754 u29 29) u76 76) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4815 u29 29) u76 76) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u88 (R (R Z1233 u72 72) u84 84) 88),(R (R Z5549 u29 29) u93 93),(R u88 (R (R Z1233 u72 72) u84 84) 88),(R u88 (R (R Z1233 u72 72) u84 84) 88)⟩,⟨(R Z2267 u36 36),Z6670,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3570⟩,⟨⟨Z247,(R Z4959 u14 14),Z247,Z247⟩,⟨Z1732,(R Z5743 u117 117),Z1732,Z1732⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7158,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3823⟩,⟨⟨Z535,(R (R (R Z5105 u29 29) u84 84) u93 93),Z535,Z535⟩,⟨(R (R Z1923 u109 109) u117 117),Z5996,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R u88 Z2914 88),(R (R Z4137 u32 32) u84 84)⟩,⟨⟨(R Z913 u84 84),(R Z5304 u22 22),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u57 Z2086 57),Z6292,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4598⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4835 u32 32) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1364 u28 28),(R (R (R Z5568 u29 29) u93 93) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2321 u61 61),Z6793,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3651⟩,⟨⟨(R u7 Z317 7),(R (R Z4981 u14 14) u32 32),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1763,Z5777,Z1763,Z1763⟩,⟨(R u116 Z2646 116),Z7291,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3861⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R Z5141 u84 84),(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨Z1965,Z6076,Z1965,Z1965⟩,(R u121 Z2954 121),(R (R Z4203 u22 22) u32 32)⟩,⟨⟨Z958,(R Z5438 u32 32),Z958,Z958⟩,⟨(R (R Z2159 u46 46) u58 58),Z6426,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3355,(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4871 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5613 u32 32) u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z6891 u28 28),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3725⟩,⟨⟨(R u65 Z421 65),(R (R Z5021 u14 14) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u100 Z1848 100),(R Z5803 u117 117),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7563,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3967⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1992 7),Z6152,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3020 57),(R (R (R Z4371 u29 29) u32 32) u93 93)⟩,⟨⟨(R u88 Z1103 88),(R (R Z5484 u109 109) u117 117),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2207,Z6492,Z2207,Z2207⟩,Z3413,(R (R (R (R Z4737 u14 14) u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨Z153,(R (R Z4910 u14 14) u84 84),Z153,Z153⟩,⟨(R u1 Z1663 1),(R Z5638 u32 32),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2501 u128 128),Z7023,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3775⟩,⟨⟨Z484,(R Z5044 u14 14),Z484,Z484⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5843 u117 117),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u63 Z2839 63),(R Z7742 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R (R Z4034 u76 76) u117 117)⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z5231 u22 22) u29 29) u93 93) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2030,Z6216,Z2030,Z2030⟩,Z3071,(R Z4434 u32 32)⟩,⟨⟨(R u88 (R u71 Z1158 71) 88),(R (R (R Z5516 u29 29) u32 32) u93 93),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨Z2239,Z6580,Z2239,Z2239⟩,Z3498,(R (R (R (R Z4770 u22 22) u29 29) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4819 u29 29) u76 76) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5554 u29 29) u93 93),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u100 Z2273 100),Z6688,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3611⟩,⟨⟨Z290,(R Z4963 u14 14),Z290,Z290⟩,⟨(R u100 Z1740 100),Z5755,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u116 Z2598 116),(R Z7217 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3827⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R (R Z5110 u29 29) u84 84) u93 93),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1931,Z6012,Z1931,Z1931⟩,(R u57 Z2939 57),(R Z4150 u84 84)⟩,⟨⟨Z917,(R (R Z5422 u29 29) u93 93),Z917,Z917⟩,⟨(R u57 Z2095 57),Z6376,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3319,Z4610⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4854 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1375,(R (R Z5574 u29 29) u93 93),Z1375,Z1375⟩,⟨(R u126 Z2391 126),Z6815,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3668⟩,⟨⟨(R u71 Z329 71),(R (R Z4986 u14 14) u32 32),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1787 u36 36),(R Z5784 u117 117),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2656,Z7497,Z2656,Z2656⟩,Z3866⟩,⟨⟨(R u80 Z680 80),(R Z5145 u84 84),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1971,Z6092,Z1971,Z1971⟩,(R u121 Z2958 121),(R Z4247 u22 22)⟩,⟨⟨(R Z968 u84 84),Z5458,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2171,Z6438,Z2171,Z2171⟩,Z3373,Z4675⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4880 u76 76) u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1574 u29 29) u32 32),(R Z5619 u32 32),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2459,Z6895,Z2459,Z2459⟩,Z3735⟩,⟨⟨(R u65 Z428 65),(R (R Z5025 u14 14) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5818 u109 109),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u126 Z2813 126),(R Z7590 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z3990 u76 76)⟩,⟨⟨(R u80 (R (R (R Z806 u72 72) u76 76) u79 79) 80),(R Z5180 u84 84),(R u80 (R (R (R Z806 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z806 u72 72) u76 76) u79 79) 80)⟩,⟨(R u7 Z1997 7),Z6180,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u63 (R u57 Z3030 57) 63),(R (R (R Z4390 u29 29) u93 93) u109 109)⟩,⟨⟨(R u88 Z1114 88),Z5494,(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2219,(R Z6542 u28 28),Z2219,Z2219⟩,Z3425,(R (R (R Z4743 u14 14) u76 76) u109 109)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4915 u14 14) u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u65 Z1692 65),(R (R Z5647 u32 32) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2515 57),Z7054,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3782⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5058 u22 22) u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1877,Z5850,Z1877,Z1877⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7759 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4062 u14 14)⟩,⟨⟨(R u65 Z856 65),(R (R Z5238 u22 22) u32 32),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2052 u36 36),Z6240,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4451 u32 32)⟩,⟨⟨(R u71 Z1167 71),(R (R Z5532 u29 29) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2243,Z6600,Z2243,Z2243⟩,Z3505,(R (R Z4778 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4823 u29 29) u76 76) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R (R (R Z5559 u29 29) u93 93) u109 109),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨Z2280,Z6708,Z2280,Z2280⟩,Z3633⟩,⟨⟨(R Z294 u72 72),(R (R (R Z4970 u14 14) u29 29) u93 93),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u100 Z1750 100),(R Z5761 u109 109),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2629,(R Z7251 u28 28),Z2629,Z2629⟩,Z3831⟩,⟨⟨Z555,(R (R Z5116 u32 32) u84 84),Z555,Z555⟩,⟨Z1953,Z6032,Z1953,Z1953⟩,(R u57 Z2946 57),(R Z4166 u84 84)⟩,⟨⟨Z924,(R (R (R Z5427 u29 29) u93 93) u117 117),Z924,Z924⟩,⟨(R u121 Z2117 121),Z6400,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3328,(R (R Z4635 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4860 u76 76) u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1389,(R (R Z5579 u29 29) u93 93),Z1389,Z1389⟩,⟨Z2402,Z6866,Z2402,Z2402⟩,Z3696⟩,⟨⟨(R u7 Z338 7),(R (R Z5008 u14 14) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1791,(R Z5793 u109 109),Z1791,Z1791⟩,⟨(R u116 Z2697 116),(R Z7525 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3881⟩,⟨⟨(R u80 Z691 80),(R Z5154 u84 84),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1975,Z6114,Z1975,Z1975⟩,(R u121 Z2962 121),Z4330⟩,⟨⟨(R (R Z1044 u22 22) u29 29),Z5468,(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2185,(R Z6456 u28 28),Z2185,Z2185⟩,Z3380,Z4699⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4887 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5623 u32 32),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2481,Z6900,Z2481,Z2481⟩,Z3752⟩,⟨⟨(R u26 Z443 26),(R (R (R Z5032 u14 14) u109 109) u117 117),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5823 u109 109),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨Z2825,(R Z7594 u28 28),Z2825,Z2825⟩,(R Z4006 u76 76)⟩,⟨⟨Z811,(R Z5217 u22 22),Z811,Z811⟩,⟨(R u71 Z2013 71),(R Z6194 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3034 57),(R (R Z4400 u29 29) u93 93)⟩,⟨⟨(R Z1127 u94 94),Z5501,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2223,(R Z6550 u28 28),Z2223,Z2223⟩,Z3433,(R (R (R Z4747 u14 14) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4931 u14 14) u22 22),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z1700 65),Z5714,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2535 121),Z7090,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3787⟩,⟨⟨Z497,(R (R Z5066 u22 22) u84 84),Z497,Z497⟩,⟨Z1893,Z5956,Z1893,Z1893⟩,⟨(R Z2876 u127 127),Z7829,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4084 u14 14)⟩,⟨⟨(R u26 Z873 26),(R (R Z5244 u22 22) u32 32),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z2059,(R Z6256 u28 28),Z2059,Z2059⟩,(R u126 Z3197 126),Z4554⟩,⟨⟨(R u71 Z1174 71),(R (R (R Z5538 u29 29) u93 93) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2249,Z6628,Z2249,Z2249⟩,Z3519,(R Z4803 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24695 ok24695)
