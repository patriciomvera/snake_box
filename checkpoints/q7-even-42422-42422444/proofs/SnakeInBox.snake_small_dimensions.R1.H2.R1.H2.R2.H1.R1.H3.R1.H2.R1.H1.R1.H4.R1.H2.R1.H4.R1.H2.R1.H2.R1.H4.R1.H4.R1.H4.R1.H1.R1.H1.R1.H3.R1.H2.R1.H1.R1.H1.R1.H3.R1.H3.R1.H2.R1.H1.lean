import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s32114 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 11543969803) (lf 7231844334202947633172) (lf 90117)) (node (lf 3422871587) (lf 16644243576) (lf 3422871587) (lf 3422871587)) (node (lf 1646665) (lf 9150539925943575281722) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 1130496975696117792) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 614411) (lf 954863185621057590) (lf 8560081971703559094304) (lf 614411)) (node (lf 102815948431523) (lf 14227767324) (lf 102815948431523) (lf 102815948431523)) (node (lf 909391) (lf 8265123239698251857992) (lf 909391) (lf 909391)) (node (lf 2039929) (lf 1130514568956166192) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 1008926169741606923) (lf 999910174259609674) (lf 10134659219)) (node (lf 169328347856932) (lf 8043600170231632674868) (lf 169328347856932) (lf 169328347856932)) (node (lf 53332287348821) (lf 123159664394326) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227927) (lf 6124985639985762959368) (lf 3227927) (lf 3227927))) (node (node (lf 50029859659795) (lf 125356540624950) (lf 50029859659795) (lf 50029859659795)) (node (lf 864796144299262110) (lf 7822257256844736544822) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1585320401457315920) (lf 1130525561388253192) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260743) (lf 8191237149027105013768) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335431) (lf 1245323) (lf 909808494495481876) (lf 1335431)) (node (lf 12148121765) (lf 1116991671687872540) (lf 12148121765) (lf 12148121765)) (node (lf 48933703852041) (lf 136351925076026) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449944113) (lf 1103475378200330276) (lf 7449944113) (lf 7449944113))) (node (node (lf 385041) (lf 12482723851) (lf 747687704002871332) (lf 385041)) (node (lf 846773498580123812) (lf 136354743648284) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 114912724066449) (lf 14228750420) (lf 114912724066449) (lf 114912724066449)) (node (lf 2105533) (lf 16845881432) (lf 2105533) (lf 2105533))) (node (node (lf 46732801122309) (lf 1867787) (lf 46732801122309) (lf 46732801122309)) (node (lf 12819292311) (lf 7379562419573154644020) (lf 12819292311) (lf 12819292311)) (node (lf 52232909840411) (lf 125358956331098) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244321) (lf 7674521149379438624776) (lf 3244321) (lf 3244321))) (node (node (lf 18143888187405) (lf 105563317846080) (lf 18143888187405) (lf 18143888187405)) (node (lf 9445602264933595480224) (lf 13691699254) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1859683) (lf 1130500272888872972) (lf 1859683) (lf 1859683)) (node (lf 3277145) (lf 5903624713299868942348) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2483200005) (lf 1138716) (lf 882787996242837526) (lf 2483200005)) (node (lf 15503581351) (lf 981886979388424220) (lf 15503581351) (lf 15503581351)) (node (lf 1486230763019452426) (lf 8265096213702441074752) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2007219) (lf 1103478676869480486) (lf 2007219) (lf 2007219))) (node (node (lf 1433735) (lf 963880280480464968) (lf 882796792335859750) (lf 1433735)) (node (lf 11745452199) (lf 125357748748360) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 15302492286) (lf 14295916691) (lf 14295916691)) (node (lf 3219847) (lf 1103503968053215306) (lf 3219847) (lf 3219847))) (node (node (lf 47832446984211) (lf 102264782405660) (lf 47832446984211) (lf 47832446984211)) (node (lf 2039989) (lf 9150485879449511854132) (lf 2039989) (lf 2039989)) (node (lf 14832853197) (lf 16644866168) (lf 14832853197) (lf 14832853197)) (node (lf 3178801) (lf 720650713075810312) (lf 3178801) (lf 3178801))) (node (node (lf 10671579287) (lf 1671320) (lf 10671579287) (lf 10671579287)) (node (lf 1459205866317692932) (lf 123157516910646) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1892455) (lf 1130531059751780372) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 7453178237092054122508) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1368199) (lf 819754097556504628) (lf 909831588668850202) (lf 1368199)) (node (lf 15637815461) (lf 963880277192015900) (lf 15637815461) (lf 15637815461)) (node (lf 121510062301325) (lf 12885934144) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023543) (lf 1130534359494672422) (lf 2023543) (lf 2023543))) (node (node (lf 5436219409) (lf 1008922873824018516) (lf 8781695110963702595632) (lf 5436219409)) (node (lf 1466419) (lf 1117012565899018330) (lf 1466419) (lf 1466419)) (node (lf 1098995421161226388) (lf 1008922873220038740) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3293449) (lf 1130534363252768862) (lf 3293449) (lf 3293449))) (node (node (lf 7896026205551422750854) (lf 15302230168) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9224227824150620029082) (lf 119858847760436) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025195679) (lf 1130493675550572552) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440955) (lf 765686709349597192) (lf 3440955) (lf 3440955))) (node (node (lf 10625756967207516225552) (lf 1008926173499752538) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125908377182341) (lf 105565599039546) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365787996326) (lf 1103509462121775126) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3219847) (lf 1071961174314958860) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286731) (lf 102264783036474) (lf 7674584206371291693076) (lf 286731)) (node (lf 12013838499) (lf 15302230044) (lf 12013838499) (lf 12013838499)) (node (lf 4899512329) (lf 9150548933142830039098) (lf 4899512329) (lf 4899512329)) (node (lf 8523735087) (lf 138001461280800) (lf 8523735087) (lf 8523735087))) (node (node (lf 1663115) (lf 1008906381149601846) (lf 999903581619077152) (lf 1663115)) (node (lf 837764100167843978) (lf 125358687567900) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16040730831) (lf 123158724870216) (lf 16040730831) (lf 16040730831)) (node (lf 206716307046488) (lf 138000521166896) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10403111059) (lf 1117012563415990362) (lf 1044949469739286608) (lf 10403111059)) (node (lf 99517816152213) (lf 9150404814656219037748) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769431) (lf 125358687895638) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162395) (lf 7453151213295266594824) (lf 3162395) (lf 3162395))) (node (node (lf 85232590831888008332066826) (lf 900822190256619578) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926222913568) (lf 9150422830154240180278) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025212113) (lf 1130534357481406472) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162443) (lf 909801897425715208) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597579) (lf 11543830556) (lf 1044916484390453268) (lf 1597579)) (node (lf 125906229502117) (lf 900819985864507420) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107132035269) (lf 7822320312737077985344) (lf 128107132035269) (lf 128107132035269)) (node (lf 663601) (lf 138001461313572) (lf 663601) (lf 663601))) (node (node (lf 647199) (lf 112163072041024) (lf 104464611213348) (lf 647199)) (node (lf 846773498580074636) (lf 16643981340) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8265082710607389065360) (lf 14362968150) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1153058959936684220) (lf 134706147868782) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 117110136283283) (lf 15301959806) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505322663) (lf 8265006135112823734324) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558295504352788506) (lf 1117012562812010586) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227941) (lf 5903651732698609958920) (lf 3227941) (lf 3227941))) (node (node (lf 1279039888305586188) (lf 981894680130830408) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 614467) (lf 116560447045686) (lf 614467) (lf 614467)) (node (lf 15369789603) (lf 1130514566540247052) (lf 15369789603) (lf 15369789603)) (node (lf 3440987) (lf 6493920523659648335884) (lf 3440987) (lf 3440987)))) (node (node (node (lf 10000343173) (lf 8455946251) (lf 999881586957287446) (lf 10000343173)) (node (lf 11879637157) (lf 1116994970222805020) (lf 11879637157) (lf 11879637157)) (node (lf 120410282221763) (lf 954868682575216704) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023603) (lf 1103489671985922086) (lf 2023603) (lf 2023603))) (node (node (lf 1695919) (lf 13422911560) (lf 1044926379995103270) (lf 1695919)) (node (lf 16040452263) (lf 119860459044954) (lf 16040452263) (lf 16040452263)) (node (lf 14698569923) (lf 1026938377012428884) (lf 14698569923) (lf 14698569923)) (node (lf 3285391) (lf 134704133767248) (lf 3285391) (lf 3285391))) (node (node (lf 10256777044239291965458) (lf 119856968712220) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 16711688345) (lf 13691682868) (lf 16711688345) (lf 16711688345)) (node (lf 1826911) (lf 1117019159881777254) (lf 1826911) (lf 1826911)) (node (lf 3309873) (lf 7453223270889304653832) (lf 3309873) (lf 3309873))) (node (node (lf 14966579351) (lf 981901277200597076) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289283) (lf 15302311990) (lf 117111747289283) (lf 117111747289283)) (node (lf 7449927719) (lf 1130491477466808342) (lf 7449927719) (lf 7449927719)) (node (lf 3359091) (lf 7231844329804901122060) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1188989885118226436) (lf 1008905281906409524) (lf 8560226083593100328986) (lf 1188989885118226436)) (node (lf 1450121) (lf 13422362652) (lf 1450121) (lf 1450121)) (node (lf 990906280989769868) (lf 7896161336625625464904) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8121147447) (lf 1130511270018580522) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940557) (lf 1117009264881107028) (lf 114361960693840) (lf 14026940557)) (node (lf 3959840803) (lf 1117015864433901664) (lf 3959840803) (lf 3959840803)) (node (lf 6376071255) (lf 125358553677908) (lf 6376071255) (lf 6376071255)) (node (lf 3244301) (lf 5534653800828964536328) (lf 3244301) (lf 3244301))) (node (node (lf 88520954929289) (lf 864790094702706740) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953559227) (lf 123157382692916) (lf 12953559227) (lf 12953559227)) (node (lf 122610245099679) (lf 1130500272620437512) (lf 122610245099679) (lf 122610245099679)) (node (lf 3375425) (lf 792708307113869320) (lf 3375425) (lf 3375425))) (node (node (lf 123708011454609) (lf 125359359197280) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412670170696942895236) (lf 8265042167208377647162) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274569) (lf 1130493676758532122) (lf 7047274569) (lf 7047274569)) (node (lf 3408255) (lf 1044912086343942156) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 548899) (lf 116558434197588) (lf 765693306419363860) (lf 548899)) (node (lf 15235113123) (lf 837768490630152220) (lf 15235113123) (lf 15235113123)) (node (lf 7047159881) (lf 981886981804605498) (lf 7047159881) (lf 7047159881)) (node (lf 131407076245678) (lf 1130517866417356832) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1206973497100812292) (lf 1116992772206690358) (lf 909815091565248544) (lf 1206973497100812292)) (node (lf 97318390292621) (lf 1035947767908483100) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 15302459464) (lf 1712209) (lf 1712209)) (node (lf 1153058410315284712) (lf 1103512762401538096) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14161240211) (lf 125359358738443) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 918836590645035060) (lf 1499191) (lf 1499191)) (node (lf 66526426865737) (lf 1117010363788755030) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326235) (lf 8559955857719852957704) (lf 3326235) (lf 3326235))) (node (node (lf 837756402512576650) (lf 12483493946) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 175926222913568) (lf 105565330604086) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709890896033) (lf 1103466580496564236) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178833) (lf 8560226073697495678984) (lf 3178833) (lf 3178833)))) (node (node (node (lf 7158066364012550996100) (lf 100059182235659) (lf 720658409657204758) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 125356539822108) (lf 56628540203047) (lf 56628540203047)) (node (lf 127557309112516) (lf 109964048269376) (lf 127557309112516) (lf 127557309112516)) (node (lf 974899) (lf 134701180977188) (lf 974899) (lf 974899))) (node (node (lf 1187975) (lf 981890281211904064) (lf 1044925280483475492) (lf 1187975)) (node (lf 7449485359) (lf 981883686356729908) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229187940496) (lf 119860458668122) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 210015244697694) (lf 138001863344196) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 117110136283269) (lf 16644104312) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953510041) (lf 864790092957876276) (lf 12953510041) (lf 12953510041)) (node (lf 122610245001371) (lf 125359358984288) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227943) (lf 7674539163777948139528) (lf 3227943) (lf 3227943))) (node (node (lf 6375612447) (lf 13423018056) (lf 6375612447) (lf 6375612447)) (node (lf 6644392003) (lf 117659958689846) (lf 6644392003) (lf 6644392003)) (node (lf 128108474425541) (lf 1130534357749841932) (lf 128108474425541) (lf 128108474425541)) (node (lf 3342687) (lf 7674512144379207122956) (lf 3342687) (lf 3342687)))) (node (node (node (lf 11074117765) (lf 100067101990966) (lf 720660608680460314) (lf 11074117765)) (node (lf 1450151) (lf 954868679756480540) (lf 1450151) (lf 1450151)) (node (lf 981896882577490058) (lf 9150566950839874437184) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1859795) (lf 1103496269055787046) (lf 1859795) (lf 1859795))) (node (node (lf 2214731789) (lf 123158993305611) (lf 882798991359115306) (lf 2214731789)) (node (lf 4362477615) (lf 13691617406) (lf 4362477615) (lf 4362477615)) (node (lf 1531272257522516036) (lf 8265123246295321624660) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3449251) (lf 1130534362313244752) (lf 3449251) (lf 3449251))) (node (node (lf 118208171548823) (lf 1245212) (lf 118208171548823) (lf 118208171548823)) (node (lf 172627285393450) (lf 8265096207105371308084) (lf 172627285393450) (lf 172627285393450)) (node (lf 69825498701911) (lf 1103463281693196296) (lf 69825498701911) (lf 69825498701911)) (node (lf 3506485) (lf 6272640657369000624136) (lf 3506485) (lf 3506485))) (node (node (lf 35736342749213) (lf 14228324436) (lf 35736342749213) (lf 35736342749213)) (node (lf 125907840344261) (lf 12214845494) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407277777063) (lf 1103478675795738646) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375481) (lf 738667310608580620) (lf 3375481) (lf 3375481)))) (node (node (node (lf 10268844169) (lf 12080734260) (lf 738678305724858400) (lf 10268844169)) (node (lf 1044931881714614408) (lf 123158993305628) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5436465227) (lf 9150539933640156676168) (lf 5436465227) (lf 5436465227)) (node (lf 7986798679) (lf 1103509463463952426) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879587985) (lf 1008923973335646294) (lf 1044957172092174430) (lf 11879587985)) (node (lf 12550856883) (lf 15436447846) (lf 12550856883) (lf 12550856883)) (node (lf 6376054807) (lf 14228111444) (lf 6376054807) (lf 6376054807)) (node (lf 3244303) (lf 7231754255613330292744) (lf 3244303) (lf 3244303))) (node (node (lf 10805780629) (lf 125356406407220) (lf 10805780629) (lf 10805780629)) (node (lf 12953559213) (lf 1117018063994028084) (lf 12953559213) (lf 12953559213)) (node (lf 1008928926708908190) (lf 1130511267736879112) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522881) (lf 936853185225162760) (lf 3522881) (lf 3522881))) (node (node (lf 1008911880453079184) (lf 123155503890528) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 6912860233) (lf 954875283671515194) (lf 6912860233) (lf 6912860233)) (node (lf 128108608659657) (lf 134702926348314) (lf 128108608659657) (lf 128108608659657)) (node (lf 10201653259) (lf 5903651739295679725588) (lf 10201653259) (lf 10201653259))))) (node (node (node (node (lf 1204357) (lf 123155503964256) (lf 909831588266197012) (lf 1204357)) (node (lf 160531180961796) (lf 981883680853491740) (lf 160531180961796) (lf 160531180961796)) (node (lf 44535120437257) (lf 15302344762) (lf 44535120437257) (lf 44535120437257)) (node (lf 909417) (lf 1103509462792863776) (lf 909417) (lf 909417))) (node (node (lf 918813498284261508) (lf 864793392365174842) (lf 8781587015776552484896) (lf 918813498284261508)) (node (lf 103915728511141) (lf 15033171996) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858317001) (lf 1035937873914544200) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056413) (lf 134703731949642) (lf 2056413) (lf 2056413))) (node (node (lf 46731190509587) (lf 1117015861950873696) (lf 46731190509587) (lf 46731190509587)) (node (lf 1396180759362289686) (lf 1026922981701926964) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 12691900407449987498068) (lf 9150593986731289870426) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3490077) (lf 6493929528659879837704) (lf 3490077) (lf 3490077))) (node (node (lf 8043618172539877081226) (lf 125357211713600) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691323553) (lf 8265042165009354391606) (lf 106115691323553) (lf 106115691323553)) (node (lf 1153045214564941984) (lf 1130493675819008012) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3424597) (lf 8560289124092278980616) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483101701) (lf 119852807454731) (lf 792716003695263766) (lf 2483101701)) (node (lf 1324114369164197927) (lf 864793387331960860) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 127557309112456) (lf 125358017347648) (lf 127557309112456) (lf 127557309112456)) (node (lf 2023669) (lf 1103512761596231716) (lf 2023669) (lf 2023669))) (node (node (lf 1302667) (lf 1116998269764829248) (lf 8781442903887011250214) (lf 1302667)) (node (lf 11879702699) (lf 981884785868357686) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 123158993551456) (lf 6107619411) (lf 6107619411)) (node (lf 141303889002688) (lf 1103496271471706186) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 7822230218758660702340) (lf 136348502573176) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16711606425) (lf 8265042163909842763828) (lf 16711606425) (lf 16711606425)) (node (lf 9224362949183415074970) (lf 1117015861346893920) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162411) (lf 6493974564656153624584) (lf 3162411) (lf 3162411))) (node (node (lf 10805829787) (lf 117661435625558) (lf 10805829787) (lf 10805829787)) (node (lf 14161633475) (lf 119858981978166) (lf 14161633475) (lf 14161633475)) (node (lf 1099005867797004452) (lf 138001461182484) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3490145) (lf 8781316788803793485836) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221798021) (lf 1409163) (lf 855777398023864346) (lf 13221798021)) (node (lf 1908903) (lf 12885426204) (lf 1908903) (lf 1908903)) (node (lf 114912724082829) (lf 1035953271506518080) (lf 114912724082829) (lf 114912724082829)) (node (lf 2040053) (lf 1103503965637296166) (lf 2040053) (lf 2040053))) (node (node (lf 3288473609) (lf 136353133158520) (lf 936845485422542896) (lf 3288473609)) (node (lf 12953460909) (lf 1117009267364134996) (lf 12953460909) (lf 12953460909)) (node (lf 117112149942421) (lf 981901275455766612) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178761) (lf 134706147213400) (lf 3178761) (lf 3178761))) (node (node (lf 6715326495144419672198) (lf 109962706747464) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105016045559979) (lf 117659824472116) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825364451359) (lf 1130488177992351752) (lf 69825364451359) (lf 69825364451359)) (node (lf 3424567) (lf 747672310840082440) (lf 3424567) (lf 3424567))) (node (node (lf 53330676293649) (lf 125358688108630) (lf 53330676293649) (lf 53330676293649)) (node (lf 125907571875973) (lf 8043645209526441345082) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108016365787996386) (lf 1130514567211335702) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3473785) (lf 792710506137124876) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1138699) (lf 864791193073483830) (lf 8560036935707285307424) (lf 1138699)) (node (lf 1342097980609806346) (lf 13691240476) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 647243) (lf 1026938376207122504) (lf 647243) (lf 647243)) (node (lf 16712130743) (lf 138001461411888) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 14362435670) (lf 999906875724726340) (lf 1204243)) (node (lf 12550824083) (lf 7084369478396991160372) (lf 12550824083) (lf 12550824083)) (node (lf 1108007568553951382) (lf 119861129461846) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195157) (lf 5534689829625983565832) (lf 3195157) (lf 3195157))) (node (node (lf 1269787) (lf 98966248079412) (lf 1269787) (lf 1269787)) (node (lf 105015911309471) (lf 12080627764) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690018385) (lf 1130517864806744072) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227973) (lf 1071961174046523400) (lf 3227973) (lf 3227973))) (node (node (lf 2617548835) (lf 15302066302) (lf 2617548835) (lf 2617548835)) (node (lf 1468229558850879554) (lf 8043735281518988918842) (lf 1468229558850879554) (lf 1468229558850879554)) (node (lf 136904835899593) (lf 1130534358689366042) (lf 136904835899593) (lf 136904835899593)) (node (lf 9060728843) (lf 8559982885914686996500) (lf 9060728843) (lf 9060728843)))))) (node (node (node (node (node (lf 155653) (lf 98966248153140) (lf 7674566191972782178324) (lf 155653)) (node (lf 6644097059) (lf 1245310) (lf 6644097059) (lf 6644097059)) (node (lf 5436416069) (lf 954865384040333370) (lf 5436416069) (lf 5436416069)) (node (lf 1957999) (lf 1103478676466827296) (lf 1957999) (lf 1957999))) (node (node (lf 1155211) (lf 963870384875814966) (lf 8781442900588476366880) (lf 1155211)) (node (lf 6862972516324592599178) (lf 116556688949276) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449862223) (lf 8486484168583169130568) (lf 7449862223) (lf 7449862223)) (node (lf 1693419988264484952) (lf 1103496269726875696) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10403094675) (lf 1008926172627337306) (lf 1044946171204403274) (lf 10403094675)) (node (lf 169328347856916) (lf 8264961099116549947444) (lf 169328347856916) (lf 169328347856916)) (node (lf 48934106603593) (lf 9150593984532266614870) (lf 48934106603593) (lf 48934106603593)) (node (lf 3277079) (lf 6493920521460625080328) (lf 3277079) (lf 3277079))) (node (node (lf 50031738740763) (lf 1035927980054724662) (lf 50031738740763) (lf 50031738740763)) (node (lf 864796144030826654) (lf 8264979114614571089974) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585320401457315872) (lf 1103509461182251016) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293511) (lf 8560172030501967134728) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597575) (lf 136349643497592) (lf 936830092259754004) (lf 1597575)) (node (lf 11611185285) (lf 98964502642716) (lf 11611185285) (lf 11611185285)) (node (lf 57729796874249) (lf 12483280954) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449747505) (lf 1103478676735262756) (lf 7449747505) (lf 7449747505))) (node (node (lf 647185) (lf 12483387450) (lf 8781397866791225835556) (lf 647185)) (node (lf 792728653582860428) (lf 15301853212) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085556881) (lf 1117009269511618644) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007261) (lf 138003609010270) (lf 2007261) (lf 2007261))) (node (node (lf 10182981046450943836164) (lf 1867915) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12282290327) (lf 918839889179967540) (lf 12282290327) (lf 12282290327)) (node (lf 1558297154224275530) (lf 126458467762266) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277089) (lf 675614716802023432) (lf 3277089) (lf 3277089))) (node (node (lf 1279039888305635348) (lf 112163609051208) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1597507) (lf 8043735279319965663286) (lf 1597507) (lf 1597507)) (node (lf 6913024035) (lf 138001461116940) (lf 6913024035) (lf 6913024035)) (node (lf 3342681) (lf 6051198665889813790732) (lf 3342681) (lf 3342681)))) (node (node (node (lf 4630683653) (lf 136348502523932) (lf 909809594007109654) (lf 4630683653)) (node (lf 15503646887) (lf 1008908577555300380) (lf 15503646887) (lf 15503646887)) (node (lf 12175256455500754599946) (lf 1026937276158607424) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2056439) (lf 1130500274633703462) (lf 2056439) (lf 2056439))) (node (node (lf 1695879) (lf 1008916276754251848) (lf 8781532975879558823974) (lf 1695879)) (node (lf 12819226795) (lf 1035937877001551944) (lf 12819226795) (lf 12819226795)) (node (lf 14698602707) (lf 15436709990) (lf 14698602707) (lf 14698602707)) (node (lf 3227907) (lf 1130525565817438282) (lf 3227907) (lf 3227907))) (node (node (lf 47832447049751) (lf 105563317338140) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711590041) (lf 900818889976905780) (lf 16711590041) (lf 16711590041)) (node (lf 15101305045) (lf 1867902) (lf 15101305045) (lf 15101305045)) (node (lf 3211569) (lf 8191075019440519381000) (lf 3211569) (lf 3211569))) (node (node (lf 12819095707) (lf 136353133297784) (lf 12819095707) (lf 12819095707)) (node (lf 112713432342723) (lf 9150593966940080570422) (lf 112713432342723) (lf 112713432342723)) (node (lf 7449944167) (lf 1103512760522489876) (lf 7449944167) (lf 7449944167)) (node (lf 3309935) (lf 693631314334793740) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1122313) (lf 864790093561856052) (lf 104463940124698) (lf 1122313)) (node (lf 1351817) (lf 981894675969933340) (lf 1351817) (lf 1351817)) (node (lf 121509793800333) (lf 1116998269160849472) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523817079) (lf 1103478677137915946) (lf 8523817079) (lf 8523817079))) (node (node (lf 9731940489) (lf 1035944471588290644) (lf 107764890927172) (lf 9731940489)) (node (lf 3691421747) (lf 119858311184474) (lf 3691421747) (lf 3691421747)) (node (lf 9003002017000365523092) (lf 1035953272848695380) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326217) (lf 1103512766159634536) (lf 3326217) (lf 3326217))) (node (node (lf 88520954929301) (lf 1409176) (lf 88520954929301) (lf 88520954929301)) (node (lf 9224227824150619963546) (lf 9150566944242804670516) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123710025162959) (lf 1103473177297993736) (lf 123710025162959) (lf 123710025162959)) (node (lf 3506491) (lf 855780695350837256) (lf 3506491) (lf 3506491))) (node (node (lf 123705863954585) (lf 125358956544090) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412670172896167502018) (lf 9150449853951027707962) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108016365720846502) (lf 1130534358420930582) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3416479) (lf 909804096448970764) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548875) (lf 105563317919808) (lf 738671708655091732) (lf 548875)) (node (lf 15235063971) (lf 1409052) (lf 15235063971) (lf 15235063971)) (node (lf 5973352521) (lf 963872583295090746) (lf 5973352521) (lf 5973352521)) (node (lf 13503584176538181550126) (lf 1103489671583268896) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1155085) (lf 1008906378532012043) (lf 1044939577892864032) (lf 1155085)) (node (lf 837765199679471754) (lf 117656200593436) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14966972619) (lf 9150593976835685220424) (lf 14966972619) (lf 14966972619)) (node (lf 17249018103) (lf 1130525564072607792) (lf 17249018103) (lf 17249018103))) (node (node (lf 12013723795) (lf 119855828156506) (lf 1071971067906162768) (lf 12013723795)) (node (lf 12685058197) (lf 819754096684089396) (lf 12685058197) (lf 12685058197)) (node (lf 66526426882121) (lf 126458199326806) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195163) (lf 7674512142180183867400) (lf 3195163) (lf 3195163))) (node (node (lf 85232590957989897410068490) (lf 112162669527098) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 21475369008) (lf 837769594705231926) (lf 21475369008) (lf 21475369008)) (node (lf 141302345490641) (lf 1103463281961631756) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195211) (lf 8560199052099731406856) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335443) (lf 11543863324) (lf 1071938082557329428) (lf 1335443)) (node (lf 125905692565637) (lf 954863182198259740) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455598217) (lf 8043681241621995257920) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047094321) (lf 1103489671851704356) (lf 7047094321) (lf 7047094321))) (node (node (lf 647215) (lf 954868683179196480) (lf 8781532974780047196196) (lf 647215)) (node (lf 1433647) (lf 1032220) (lf 1433647) (lf 1433647)) (node (lf 941365585509941392) (lf 125358956970074) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 69826975227999) (lf 138004682752110) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 99516071190661) (lf 15435874315) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653868811560468630) (lf 1026926280236859444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765570287405265141786) (lf 1035953273654001760) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3309861) (lf 6493947543058389352456) (lf 3309861) (lf 3309861))) (node (node (lf 1302559) (lf 1008916277895102536) (lf 1302559) (lf 1302559)) (node (lf 680003) (lf 9150539923744552026166) (lf 680003) (lf 680003)) (node (lf 15504007363) (lf 1103496267310956556) (lf 15504007363) (lf 15504007363)) (node (lf 3490139) (lf 855765302456254476) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11074084997) (lf 9329164316) (lf 1044917583902081046) (lf 11074084997)) (node (lf 1368229) (lf 102263037575196) (lf 1368229) (lf 1368229)) (node (lf 8043708269824413548682) (lf 8265123235300205346880) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056419) (lf 1130511269750145062) (lf 2056419) (lf 2056419))) (node (node (lf 7600842271574581133446) (lf 1117002667811340360) (lf 1071947978161979430) (lf 7600842271574581133446)) (node (lf 16040583343) (lf 15302492332) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 117661971955796) (lf 14698569875) (lf 14698569875)) (node (lf 3293443) (lf 1130525566220091472) (lf 3293443) (lf 3293443))) (node (node (lf 100615582834835) (lf 123155503644700) (lf 100615582834835) (lf 100615582834835)) (node (lf 2039961) (lf 1117004869854494772) (lf 2039961) (lf 2039961)) (node (lf 53332690034775) (lf 16644030584) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375413) (lf 7674584199774221926408) (lf 3375413) (lf 3375413))) (node (node (lf 14966841503) (lf 1008922874964869204) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311491) (lf 125356540411958) (lf 125907840311491) (lf 125907840311491)) (node (lf 7986798631) (lf 1130493676490096662) (lf 7986798631) (lf 7986798631)) (node (lf 3391859) (lf 7674566187574735667212) (lf 3391859) (lf 3391859)))) (node (node (node (lf 145140366778372) (lf 125356406267956) (lf 1044919782925336602) (lf 145140366778372)) (node (lf 1908913) (lf 1117002666804314140) (lf 1908913) (lf 1908913)) (node (lf 990904631520952460) (lf 8265096218100487585864) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523800679) (lf 1130514568553513002) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805715081) (lf 116557293273172) (lf 999913479236993104) (lf 10805715081)) (node (lf 12282405043) (lf 1867948) (lf 12282405043) (lf 12282405043)) (node (lf 65427317923927) (lf 126458065109076) (lf 65427317923927) (lf 65427317923927)) (node (lf 3260685) (lf 5682227753418909384712) (lf 3260685) (lf 3260685))) (node (node (lf 10805780631) (lf 954862087250280500) (lf 10805780631) (lf 10805780631)) (node (lf 12685107381) (lf 9150593965840568942644) (lf 12685107381) (lf 12685107381)) (node (lf 1008928926708973774) (lf 134702926200840) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3408193) (lf 8560081958509419560968) (lf 3408193) (lf 3408193))) (node (node (lf 864779649745617040) (lf 1035951069798908000) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8412670172895966150788) (lf 1026930678686089274) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500755017) (lf 1130494776270176282) (lf 66527500755017) (lf 66527500755017)) (node (lf 3441023) (lf 6493929535256949604372) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 9518817198302440800260) (lf 116558434230356) (lf 855780696156143636) (lf 9518817198302440800260)) (node (lf 8338730055520019054755) (lf 864790088797028380) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286921) (lf 1026943872825819194) (lf 5973286921) (lf 5973286921)) (node (lf 16040706222) (lf 134700912541728) (lf 16040706222) (lf 16040706222))) (node (node (lf 112711552868493) (lf 100064618856502) (lf 8560199065293870940192) (lf 112711552868493)) (node (lf 103915460059301) (lf 14630469660) (lf 103915460059301) (lf 103915460059301)) (node (lf 6510223439) (lf 1117018065336205384) (lf 6510223439) (lf 6510223439)) (node (lf 2056411) (lf 1130534360165761072) (lf 2056411) (lf 2056411))) (node (node (lf 7748434236364146507923) (lf 1035951068658057312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 7822257255745224917044) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769417) (lf 1026943874973302874) (lf 66526963769417) (lf 66526963769417)) (node (lf 3375389) (lf 5682272789415183171592) (lf 3375389) (lf 3375389))) (node (node (lf 981871590588432522) (lf 1116994972370796602) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953575613) (lf 9150449851752004452406) (lf 12953575613) (lf 12953575613)) (node (lf 141302345375905) (lf 1103469879031496716) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244369) (lf 999873890375893000) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1089541) (lf 100064886702108) (lf 8191075027137100775446) (lf 1089541)) (node (lf 1324087980348203042) (lf 12214255644) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 114362699776136) (lf 9150485886046581620800) (lf 114362699776136) (lf 114362699776136)) (node (lf 811059) (lf 1103503965503078436) (lf 811059) (lf 811059))) (node (node (lf 1302673) (lf 125357211574336) (lf 1071946878650351652) (lf 1302673)) (node (lf 3154468903) (lf 125356406571060) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 125359359623264) (lf 1728595) (lf 1728595)) (node (lf 210015244632158) (lf 1103509465208782916) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 810731505810817156) (lf 16643981323) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16711688375) (lf 7822320306140008218676) (lf 16711688375) (lf 16711688375)) (node (lf 9224371956933029675210) (lf 126458870415456) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260711) (lf 693629115311538184) (lf 3260711) (lf 3260711))) (node (node (lf 2080595991) (lf 1117002668952191048) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 963870384271835190) (lf 13624713411) (lf 13624713411)) (node (lf 128108474425509) (lf 1130493676355878932) (lf 128108474425509) (lf 128108474425509)) (node (lf 3375457) (lf 666609716570521612) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221601413) (lf 116559776374868) (lf 8560009910810986151962) (lf 13221601413)) (node (lf 11879637129) (lf 981890277923356700) (lf 11879637129) (lf 11879637129)) (node (lf 981897982089117834) (lf 981890280339488832) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859763) (lf 1130517866820010022) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 15302492295) (lf 909820589123387434) (lf 3288473613)) (node (lf 4362477585) (lf 981901278542774356) (lf 4362477585) (lf 4362477585)) (node (lf 1531272257522515988) (lf 1026940576035717204) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3514795) (lf 134705073340504) (lf 3514795) (lf 3514795))) (node (node (lf 118209782161559) (lf 136349643374620) (lf 118209782161559) (lf 118209782161559)) (node (lf 172627285393434) (lf 116560312827956) (lf 172627285393434) (lf 172627285393434)) (node (lf 69825498701903) (lf 1130484879457419272) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522869) (lf 6494001586253917896712) (lf 3522869) (lf 3522869))) (node (node (lf 53330676293663) (lf 1117009266021957716) (lf 53330676293663) (lf 53330676293663)) (node (lf 112713432342661) (lf 7379562422871689527354) (lf 112713432342661) (lf 112713432342661)) (node (lf 135805324288167) (lf 1130500273559961622) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408249) (lf 6272640659568023879692) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13490069641) (lf 1116991672695062580) (lf 8560027928508030550048) (lf 13490069641)) (node (lf 1400875) (lf 15302492188) (lf 1400875) (lf 1400875)) (node (lf 663631) (lf 954873080621727816) (lf 663631) (lf 663631)) (node (lf 7986798647) (lf 1130531061228175402) (lf 7986798647) (lf 7986798647))) (node (node (lf 14027071633) (lf 1008923970718318603) (lf 1071984267414585448) (lf 14027071633)) (node (lf 12282388643) (lf 16644407416) (lf 12282388643) (lf 12282388643)) (node (lf 7986667543) (lf 1117009264277127252) (lf 7986667543) (lf 7986667543)) (node (lf 3260687) (lf 7453115184498247565320) (lf 3260687) (lf 3260687))) (node (node (lf 10268876937) (lf 1035926880543096884) (lf 10268876937) (lf 10268876937)) (node (lf 12685058221) (lf 125356406194228) (lf 12685058221) (lf 12685058221)) (node (lf 1008928926440472734) (lf 1103492968507588616) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3547567) (lf 104462732165128) (lf 3547567) (lf 3547567))) (node (node (lf 8265006124671624741008) (lf 126459139260518) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 6912925769) (lf 125358017298490) (lf 6912925769) (lf 6912925769)) (node (lf 15638257893) (lf 138001461231642) (lf 15638257893) (lf 15638257893)) (node (lf 11543830539) (lf 855768601528057876) (lf 11543830539) (lf 11543830539))))) (node (node (node (node (lf 1335429) (lf 123155503644683) (lf 104463537471508) (lf 1335429)) (node (lf 11611185315) (lf 1008905279020367900) (lf 11611185315) (lf 11611185315)) (node (lf 57730333745221) (lf 1117018064396681274) (lf 57730333745221) (lf 57730333745221)) (node (lf 909393) (lf 1130534359092019232) (lf 909393) (lf 909393))) (node (node (lf 7527046280383705464964) (lf 900822189384204346) (lf 999887084515426336) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 123153758814236) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573325) (lf 136352864600136) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056381) (lf 138002266832970) (lf 2056381) (lf 2056381))) (node (node (lf 46732801122323) (lf 123154363039840) (lf 46732801122323) (lf 46732801122323)) (node (lf 11437512780695877238806) (lf 102266661453876) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12691900403601495457864) (lf 1008926171754922074) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3522845) (lf 855766401699463176) (lf 3522845) (lf 3522845))) (node (node (lf 18143888236565) (lf 1035933477612863552) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559217) (lf 109963377180726) (lf 12953559217) (lf 12953559217)) (node (lf 9445746397716005126304) (lf 1130494775330652172) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3490133) (lf 8781695088973470040072) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630585349) (lf 119856096296988) (lf 104463671689238) (lf 4630585349)) (node (lf 10847144912193109418018) (lf 900822184887795740) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1044949476249731208) (lf 13691781184) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2056437) (lf 1130534359360454692) (lf 2056437) (lf 2056437))) (node (node (lf 1433739) (lf 105562176995392) (lf 104464745431078) (lf 1433739)) (node (lf 11879702695) (lf 125356540788790) (lf 11879702695) (lf 11879702695)) (node (lf 14430150867) (lf 126459139686502) (lf 14430150867) (lf 14430150867)) (node (lf 3162371) (lf 1130517869235929162) (lf 3162371) (lf 3162371))) (node (node (lf 954862087049461892) (lf 11543969820) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1581237) (lf 1026930678283436084) (lf 1581237) (lf 1581237)) (node (lf 9224371956382669815962) (lf 15436906598) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195179) (lf 7231844327605877866504) (lf 3195179) (lf 3195179))) (node (node (lf 10805829783) (lf 123158993764448) (lf 10805829783) (lf 10805829783)) (node (lf 15235375299) (lf 9150566945342316298294) (lf 15235375299) (lf 15235375299)) (node (lf 9003056068993060733092) (lf 1103496267847827476) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3514795) (lf 675616915825278988) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7231862348606289805445) (lf 136350985674872) (lf 765696604954247194) (lf 7231862348606289805445)) (node (lf 15637733513) (lf 1116998268757737500) (lf 15637733513) (lf 15637733513)) (node (lf 112713566560397) (lf 15302393920) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007269) (lf 1130525563401519142) (lf 2007269) (lf 2007269))) (node (node (lf 5435957257) (lf 13691314302) (lf 999895880608448560) (lf 5435957257)) (node (lf 11879686289) (lf 1035945573582946390) (lf 11879686289) (lf 11879686289)) (node (lf 121510330671253) (lf 1026943874570649684) (lf 121510330671253) (lf 121510330671253)) (node (lf 3211529) (lf 138004682096728) (lf 3211529) (lf 3211529))) (node (node (lf 7895918115861830975622) (lf 116559776514132) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105016045559963) (lf 9150548929844295155764) (lf 105016045559963) (lf 105016045559963)) (node (lf 105784551419033653416149022) (lf 1103469878763061256) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522871) (lf 8560036922513145774088) (lf 3522871) (lf 3522871))) (node (node (lf 10625612834976808796176) (lf 1035945572240769110) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125908377247941) (lf 8265006138411358617658) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266394278) (lf 1130517865746268182) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506553) (lf 909831587729326092) (lf 3506553) (lf 3506553)))) (node (node (node (lf 106507) (lf 864791193341919286) (lf 765699903489130528) (lf 106507)) (node (lf 10994520702000933650442) (lf 981901273039798300) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6375989323) (lf 117661166649416) (lf 6375989323) (lf 6375989323)) (node (lf 16577781975) (lf 1103489672657010736) (lf 16577781975) (lf 16577781975))) (node (node (lf 1543675923) (lf 1117010364392734806) (lf 1044942872669519940) (lf 1543675923)) (node (lf 6863008549520194945170) (lf 7379517383576880857140) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135254360342678) (lf 9150566962934502342742) (lf 135254360342678) (lf 135254360342678)) (node (lf 3227925) (lf 5682263782215928414216) (lf 3227925) (lf 3227925))) (node (node (lf 32437673631771) (lf 900819991233364022) (lf 32437673631771) (lf 32437673631771)) (node (lf 7084410014100092207262) (lf 1116991672091082804) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 53332690018337) (lf 134699301928968) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162439) (lf 7453367386077380771848) (lf 3162439) (lf 3162439))) (node (node (lf 2885984291) (lf 15436284006) (lf 2885984291) (lf 2885984291)) (node (lf 1468229559387750466) (lf 8265096210403906191418) (lf 1468229559387750466) (lf 1468229559387750466)) (node (lf 16712016101) (lf 1103472079396962336) (lf 16712016101) (lf 16712016101)) (node (lf 10201653276) (lf 6051252713483388846100) (lf 10201653276) (lf 10201653276)))))) (node (node (node (node (node (lf 286725) (lf 98966248185908) (lf 720657310145576980) (lf 286725)) (node (lf 11208532131) (lf 109962706092060) (lf 11208532131) (lf 11208532131)) (node (lf 5973286981) (lf 8265105217603160948794) (lf 5973286981) (lf 5973286981)) (node (lf 8523735143) (lf 1130500274231050272) (lf 8523735143) (lf 8523735143))) (node (node (lf 1269899) (lf 981884783385329718) (lf 936853186835775520) (lf 1269899)) (node (lf 783720904639398026) (lf 981902372551442460) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027448523) (lf 981894678385999944) (lf 14027448523) (lf 14027448523)) (node (lf 206716307161192) (lf 1130517867491098672) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12013707411) (lf 125358956437594) (lf 1071967769371279434) (lf 12013707411)) (node (lf 1387137825643986964) (lf 1026920782678638644) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426882133) (lf 15302574166) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293463) (lf 855765302187819016) (lf 3293463) (lf 3293463))) (node (node (lf 50031738707987) (lf 12215058486) (lf 50031738707987) (lf 50031738707987)) (node (lf 860289795624386718) (lf 1026922981836144694) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1585320401457250336) (lf 1130531058946473992) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3342663) (lf 8781532959386884407304) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1204363) (lf 10201653374) (lf 8560226080294565445652) (lf 1204363)) (node (lf 15369347237) (lf 837769590141796380) (lf 15369347237) (lf 15369347237)) (node (lf 57730333745161) (lf 1116994970625966138) (lf 57730333745161) (lf 57730333745161)) (node (lf 860241) (lf 1130500274499485732) (lf 860241) (lf 860241))) (node (node (lf 253963) (lf 1116994971229945914) (lf 792723700276658212) (lf 253963)) (node (lf 846773498580123788) (lf 15435874332) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 123709085524113) (lf 116561923784788) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007229) (lf 134705745215592) (lf 2007229) (lf 2007229))) (node (node (lf 99516071190675) (lf 136354743771256) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015642841255) (lf 7822284277342989189172) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558297154224275482) (lf 1035947769519194202) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178789) (lf 8191029983444245594120) (lf 3178789) (lf 3178789))) (node (node (lf 1279039888305635340) (lf 954873082366558280) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 565315) (lf 8265096208204882935862) (lf 565315) (lf 565315)) (node (lf 15504023779) (lf 1103489670241091596) (lf 15504023779) (lf 15504023779)) (node (lf 3359067) (lf 6124985642184786214924) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630814725) (lf 136348770959388) (lf 936831191771381782) (lf 4630814725)) (node (lf 127005875298467) (lf 125356808290332) (lf 127005875298467) (lf 127005875298467)) (node (lf 113813212455107) (lf 116561118134336) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023651) (lf 134702926446630) (lf 2023651) (lf 2023651))) (node (node (lf 1433759) (lf 13422878792) (lf 936839987864404006) (lf 1433759)) (node (lf 16040452267) (lf 13423181896) (lf 16040452267) (lf 16040452267)) (node (lf 14430134467) (lf 16644669560) (lf 14430134467) (lf 14430134467)) (node (lf 3252619) (lf 1103509465611436106) (lf 3252619) (lf 3252619))) (node (node (lf 1252030385236402194) (lf 109961363914780) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 1581209) (lf 1008918478797406260) (lf 1581209) (lf 1581209)) (node (lf 15101305037) (lf 136354743697528) (lf 15101305037) (lf 15101305037)) (node (lf 3244337) (lf 8560009900915381501960) (lf 3244337) (lf 3244337))) (node (node (lf 14966579355) (lf 13691453566) (lf 14966579355) (lf 14966579355)) (node (lf 117111478853827) (lf 1008906380545622070) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029942616103) (lf 1130534358286712852) (lf 61029942616103) (lf 61029942616103)) (node (lf 3441009) (lf 8559982881516640485388) (lf 3441009) (lf 3441009)))) (node (node (node (lf 145136608681988) (lf 963869285364187188) (lf 999903581216423962) (lf 145136608681988)) (node (lf 1908901) (lf 1008916274136809500) (lf 1908901) (lf 1908901)) (node (lf 990906280989769924) (lf 13691846728) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8121147495) (lf 1130500274902138922) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715085) (lf 14228185172) (lf 111063425810506) (lf 10805715085)) (node (lf 3959857203) (lf 125359359361120) (lf 3959857203) (lf 3959857203)) (node (lf 1098999269653250196) (lf 15302557780) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3178765) (lf 1130534363923857512) (lf 3178765) (lf 3178765))) (node (node (lf 84122774184073) (lf 136350985814136) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224218816401005428890) (lf 981883683269722164) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123710025162911) (lf 1130494775062216712) (lf 123710025162911) (lf 123710025162911)) (node (lf 3522875) (lf 7231916385199915925512) (lf 3522875) (lf 3522875))) (node (node (lf 123705863905425) (lf 14630977626) (lf 123705863905425) (lf 123705863905425)) (node (lf 7822338331541218279556) (lf 864793391492759610) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1908841) (lf 1103469879971020826) (lf 1908841) (lf 1908841)) (node (lf 3359103) (lf 936825694213242892) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 286739) (lf 109961364430920) (lf 7674593213570546450452) (lf 286739)) (node (lf 11476983971) (lf 136350985551900) (lf 11476983971) (lf 11476983971)) (node (lf 7047094345) (lf 1026940574290886714) (lf 7047094345) (lf 7047094345)) (node (lf 16040902862) (lf 1103492970118201376) (lf 16040902862) (lf 16040902862))) (node (node (lf 9887580933094851559428) (lf 1035927978913873974) (lf 882793493800976416) (lf 9887580933094851559428)) (node (lf 97318390292645) (lf 1008926169741606940) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 1008916276150272072) (lf 16040714443) (lf 16040714443)) (node (lf 16712130793) (lf 1103509463866605616) (lf 16712130793) (lf 16712130793))) (node (node (lf 14161207443) (lf 119855223881739) (lf 1044957166320730200) (lf 14161207443)) (node (lf 12148056213) (lf 7084387492795500675124) (lf 12148056213) (lf 12148056213)) (node (lf 53332287332425) (lf 1035945570495938646) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244315) (lf 666607517547266056) (lf 3244315) (lf 3244315))) (node (node (lf 102815008776339) (lf 954865385785163834) (lf 102815008776339) (lf 102815008776339)) (node (lf 21475368992) (lf 7822284278442500816950) (lf 21475368992) (lf 21475368992)) (node (lf 123710025113761) (lf 1130484879725854732) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244363) (lf 936823495189987336) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597587) (lf 98965106622492) (lf 693636811892932630) (lf 1597587)) (node (lf 8412526040113556504708) (lf 981884780365135900) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128106595131529) (lf 8265042170506912530496) (lf 128106595131529) (lf 128106595131529)) (node (lf 1657385142991847472) (lf 1103492970386636836) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 9961593105864873607178) (lf 954868683447631936) (lf 936838888352776228) (lf 9961593105864873607178)) (node (lf 3288719403) (lf 136347898544156) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229322190992) (lf 14631403610) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1720444884563640414) (lf 1103492972534120516) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 117108257235077) (lf 15436177510) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499317) (lf 105565196386356) (lf 1499317) (lf 1499317)) (node (lf 122610245066955) (lf 15302656096) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162407) (lf 855768600722751496) (lf 3162407) (lf 3162407))) (node (node (lf 2214846491) (lf 125357748584520) (lf 2214846491) (lf 2214846491)) (node (lf 811075) (lf 954863185017077814) (lf 811075) (lf 811075)) (node (lf 15504007331) (lf 134699570364428) (lf 15504007331) (lf 15504007331)) (node (lf 3539291) (lf 7231790286609372577804) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221568645) (lf 98967590330420) (lf 855771900465643546) (lf 13221568645)) (node (lf 11208532105) (lf 900825483422728220) (lf 11208532105) (lf 11208532105)) (node (lf 927853687049044106) (lf 1026940574693539904) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056403) (lf 1103492970520854566) (lf 2056403) (lf 2056403))) (node (node (lf 1187857) (lf 109960223506504) (lf 8781695105466144456742) (lf 1187857)) (node (lf 8781505959783715651750) (lf 1671340) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1744981) (lf 9150548947436481200212) (lf 1744981) (lf 1744981)) (node (lf 3318163) (lf 1103509466014089296) (lf 3318163) (lf 3318163))) (node (node (lf 118207768879251) (lf 15302066204) (lf 118207768879251) (lf 118207768879251)) (node (lf 1116998272919437464) (lf 112162266660916) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 53332690034767) (lf 1103458883646619656) (lf 53332690034767) (lf 53332690034767)) (node (lf 3391797) (lf 738665111585325064) (lf 3391797) (lf 3391797))) (node (node (lf 8191210140627843104918) (lf 125358553890900) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377182403) (lf 1035927978309894198) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563847118798886) (lf 1130494776001740822) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424627) (lf 720652912099065868) (lf 3424627) (lf 3424627)))) (node (node (node (lf 145140366835721) (lf 1035926879402246196) (lf 1071941381092212762) (lf 145140366835721)) (node (lf 15637815433) (lf 109959619084316) (lf 15637815433) (lf 15637815433)) (node (lf 990906280989720716) (lf 1026937276695478344) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8523800663) (lf 1130517867088445482) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879456905) (lf 116556688949259) (lf 122058542137432) (lf 11879456905)) (node (lf 12148170915) (lf 136354744074360) (lf 12148170915) (lf 12148170915)) (node (lf 52232775720983) (lf 1035944470984310868) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162383) (lf 5903588682303826657288) (lf 3162383) (lf 3162383))) (node (node (lf 10268893321) (lf 981883685014552628) (lf 10268893321) (lf 10268893321)) (node (lf 12685107373) (lf 1035953270701211700) (lf 12685107373) (lf 12685107373)) (node (lf 8265145767599913156766) (lf 138001461084168) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3440961) (lf 8781442887394336833544) (lf 3440961) (lf 3440961))) (node (node (lf 1008894837821472912) (lf 15033630816) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8412670172896167501956) (lf 9150485882748046737466) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8121032777) (lf 1130496975293464602) (lf 8121032777) (lf 8121032777)) (node (lf 3506559) (lf 855766402504769556) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1106053) (lf 117657945825366) (lf 7674638249566820237332) (lf 1106053)) (node (lf 1351717) (lf 900818886352863260) (lf 1351717) (lf 1351717)) (node (lf 7047028745) (lf 123157785346106) (lf 7047028745) (lf 7047028745)) (node (lf 131407076245678) (lf 1103503965234642976) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112711552835717) (lf 100064014286859) (lf 936836689329520672) (lf 112711552835717)) (node (lf 95119232770189) (lf 119855223881756) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223433) (lf 125357748371528) (lf 6510223433) (lf 6510223433)) (node (lf 2056379) (lf 134703329296452) (lf 2056379) (lf 2056379))) (node (node (lf 1220629) (lf 15033491552) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 8043618184630142189620) (lf 65424633159703) (lf 65424633159703)) (node (lf 103972048137830297584173128) (lf 8486511200076538052698) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3391773) (lf 5903633718300100444168) (lf 3391773) (lf 3391773))) (node (node (lf 981886983952621706) (lf 954868684320047168) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12953575601) (lf 864791192469504054) (lf 12953575601) (lf 12953575601)) (node (lf 1153045214564942032) (lf 1130491476795719692) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3375445) (lf 1044909887320686600) (lf 3375445) (lf 3375445)))) (node (node (node (lf 872488965) (lf 105562444922908) (lf 738672808166719510) (lf 872488965)) (node (lf 1324114368627269666) (lf 1116992771199516700) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 1044949476249731208) (lf 954875284074168384) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 679987) (lf 1130525563267301412) (lf 679987) (lf 679987))) (node (node (lf 1433745) (lf 12885426187) (lf 765703202024013862) (lf 1433745)) (node (lf 7449468971) (lf 12081004596) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 15034056800) (lf 5839167571) (lf 5839167571)) (node (lf 17249018081) (lf 1103512763743715396) (lf 17249018081) (lf 17249018081))) (node (node (lf 954846693886673028) (lf 16644137080) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1499289) (lf 7896107282434980642868) (lf 1499289) (lf 1499289)) (node (lf 9224371956933029675162) (lf 136354475212896) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3309863) (lf 8559982879317617229832) (lf 3309863) (lf 3309863))) (node (node (lf 6375596059) (lf 109961364357192) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 8265123229802647207990) (lf 14161584323) (lf 14161584323)) (node (lf 128108474179749) (lf 1103478675661520916) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408225) (lf 8191020978444014092300) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074183301) (lf 117659288002646) (lf 738675007189975066) (lf 11074183301)) (node (lf 15637815463) (lf 1008911876090232860) (lf 15637815463) (lf 15637815463)) (node (lf 114912724082885) (lf 1026943873228472384) (lf 114912724082885) (lf 114912724082885)) (node (lf 1728691) (lf 134701315194918) (lf 1728691) (lf 1728691))) (node (node (lf 5435957261) (lf 1671179) (lf 104465416519728) (lf 5435957261)) (node (lf 1369129474381430800) (lf 125358554054740) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1531270608053633044) (lf 119860995244116) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3547567) (lf 134705744511064) (lf 3547567) (lf 3547567))) (node (node (lf 118209782145171) (lf 10201579548) (lf 118209782145171) (lf 118209782145171)) (node (lf 172627285327898) (lf 9150539922645040398388) (lf 172627285327898) (lf 172627285327898)) (node (lf 69825364451415) (lf 1103464381204840456) (lf 69825364451415) (lf 69825364451415)) (node (lf 3359031) (lf 7231871349203642138632) (lf 3359031) (lf 3359031))) (node (node (lf 53328528777233) (lf 116558434123860) (lf 53328528777233) (lf 53328528777233)) (node (lf 125908377215173) (lf 918839889582620730) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143526567) (lf 134702926315542) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424633) (lf 747674509863337996) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13490135177) (lf 98965107228724) (lf 7674593220167616217120) (lf 13490135177)) (node (lf 32438747488291) (lf 1671196) (lf 32438747488291) (lf 32438747488291)) (node (lf 6376005711) (lf 8043744296414825070664) (lf 6376005711) (lf 6376005711)) (node (lf 16712130791) (lf 1130534359763107882) (lf 16712130791) (lf 16712130791))) (node (node (lf 14027202705) (lf 1035945571099918422) (lf 936856480538820676) (lf 14027202705)) (node (lf 12282388627) (lf 1409150) (lf 12282388627) (lf 12282388627)) (node (lf 135254830145746) (lf 1026940576169934934) (lf 135254830145746) (lf 135254830145746)) (node (lf 3293455) (lf 7674476113383164837896) (lf 3293455) (lf 3293455))) (node (node (lf 10805780617) (lf 12080840756) (lf 10805780617) (lf 10805780617)) (node (lf 106115691405495) (lf 126455917625396) (lf 106115691405495) (lf 106115691405495)) (node (lf 1004422578034032798) (lf 1130514566271811592) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3178821) (lf 999903580008464392) (lf 3178821) (lf 3178821))) (node (node (lf 1008911880453030032) (lf 1867928) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 6912925763) (lf 13691732026) (lf 6912925763) (lf 6912925763)) (node (lf 16712016103) (lf 1130514567479771162) (lf 16712016103) (lf 16712016103)) (node (lf 117656804573195) (lf 7231817312605183361044) (lf 117656804573195) (lf 117656804573195))))) (node (node (node (node (lf 1597573) (lf 126454038847590) (lf 999903580813770772) (lf 1597573)) (node (lf 15369281699) (lf 125356405587996) (lf 15369281699) (lf 15369281699)) (node (lf 48933166948361) (lf 125356808847418) (lf 48933166948361) (lf 48933166948361)) (node (lf 909361) (lf 1103473179177041956) (lf 909361) (lf 909361))) (node (node (lf 139275) (lf 112162669420602) (lf 1044923081460219936) (lf 139275)) (node (lf 103915728511117) (lf 126459138850844) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085573321) (lf 13422805064) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105589) (lf 138002669486160) (lf 2105589) (lf 2105589))) (node (node (lf 46731190509573) (lf 123153758814219) (lf 46731190509573) (lf 46731190509573)) (node (lf 12282388631) (lf 9150422829054728552500) (lf 12282388631) (lf 12282388631)) (node (lf 1794139) (lf 15302606938) (lf 1794139) (lf 1794139)) (node (lf 3178785) (lf 7231799291609604079624) (lf 3178785) (lf 3178785))) (node (node (lf 18143888236557) (lf 12886147136) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559201) (lf 9150485880549023481910) (lf 12953559201) (lf 12953559201)) (node (lf 1153045214564843680) (lf 1130496974353940492) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3539285) (lf 5534689831825006821388) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1409392645) (lf 126452897726492) (lf 999903580947988502) (lf 1409392645)) (node (lf 12282290339) (lf 112162668757020) (lf 12282290339) (lf 12282290339)) (node (lf 1663051) (lf 1117004870659801152) (lf 1663051) (lf 1663051)) (node (lf 2007267) (lf 1103475378334548006) (lf 2007267) (lf 2007267))) (node (node (lf 1695883) (lf 105561572507659) (lf 1044939578295517222) (lf 1695883)) (node (lf 12819243183) (lf 12215222326) (lf 12819243183) (lf 12819243183)) (node (lf 14698586323) (lf 1867980) (lf 14698586323) (lf 14698586323)) (node (lf 3187075) (lf 134703731114058) (lf 3187075) (lf 3187075))) (node (node (lf 954862087250813060) (lf 98966247473180) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12953493657) (lf 8486403092794760036404) (lf 12953493657) (lf 12953493657)) (node (lf 15101305051) (lf 1117019166726881382) (lf 15101305051) (lf 15101305051)) (node (lf 3244331) (lf 7453205256490795139080) (lf 3244331) (lf 3244331))) (node (node (lf 12819112095) (lf 15302492312) (lf 12819112095) (lf 12819112095)) (node (lf 1613893) (lf 981884782781349942) (lf 1613893) (lf 1613893)) (node (lf 1099004218327990436) (lf 134700107235348) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3539297) (lf 855768600991186956) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1122439) (lf 136350985707640) (lf 792718202718519322) (lf 1122439)) (node (lf 1450149) (lf 105561572507676) (lf 1450149) (lf 1450149)) (node (lf 121510062301381) (lf 1117018064799334464) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007253) (lf 1103509463195516966) (lf 2007253) (lf 2007253))) (node (node (lf 3288604689) (lf 963886877550231636) (lf 1044931877553242160) (lf 3288604689)) (node (lf 106114751766673) (lf 125358956707930) (lf 106114751766673) (lf 106114751766673)) (node (lf 1098999269653364932) (lf 123159530176596) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3227913) (lf 1103509466953613406) (lf 3227913) (lf 3227913))) (node (node (lf 7896026202252887867526) (lf 119858311397466) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015911211163) (lf 8265123228703135580212) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025195735) (lf 1130491476527284232) (lf 123710025195735) (lf 123710025195735)) (node (lf 3359035) (lf 8781397851398063046664) (lf 3359035) (lf 3359035))) (node (node (lf 10625756950164884652048) (lf 14362542166) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 117111747289221) (lf 1026926280639512634) (lf 117111747289221) (lf 117111747289221)) (node (lf 1071984270166999206) (lf 134700241453078) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3539321) (lf 104463000600588) (lf 3539321) (lf 3539321)))) (node (node (node (lf 221195) (lf 900819990092513334) (lf 7674638256163890004000) (lf 221195)) (node (lf 96218878664867) (lf 1008922871206674460) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449731147) (lf 9150548940839411433544) (lf 7449731147) (lf 7449731147)) (node (lf 16577781943) (lf 1130511270421233712) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812111379) (lf 117656804900950) (lf 1071964470836396100) (lf 1812111379)) (node (lf 1482805) (lf 918834391621746740) (lf 1482805) (lf 1482805)) (node (lf 135254830145686) (lf 981902374967394390) (lf 135254830145686) (lf 135254830145686)) (node (lf 3162391) (lf 5903624711100845686792) (lf 3162391) (lf 3162391))) (node (node (lf 32437539397651) (lf 954863186761908278) (lf 32437539397651) (lf 32437539397651)) (node (lf 864796144299327662) (lf 7084387493895012302902) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 53332689952801) (lf 137997836812296) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211591) (lf 7674728314962298044424) (lf 3211591) (lf 3211591))) (node (node (lf 6644080675) (lf 1117019161626607718) (lf 6644080675) (lf 6644080675)) (node (lf 1468229559387799624) (lf 1026937275755954234) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 15638241481) (lf 1130493677161185312) (lf 15638241481) (lf 15638241481)) (node (lf 10201686044) (lf 6125039689778361270292) (lf 10201686044) (lf 10201686044)))))) (node (node (node (node (node (lf 548869) (lf 100065759780918) (lf 8560009907512451268628) (lf 548869)) (node (lf 11476967587) (lf 119858310889500) (lf 11476967587) (lf 11476967587)) (node (lf 7047028805) (lf 117660227125306) (lf 7047028805) (lf 7047028805)) (node (lf 8523735119) (lf 134702926397472) (lf 8523735119) (lf 8523735119))) (node (node (lf 1400971) (lf 981884783653765174) (lf 104464342777888) (lf 1400971)) (node (lf 837765199746654346) (lf 1008923970718318620) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14966989007) (lf 1026943873765343304) (lf 14966989007) (lf 14966989007)) (node (lf 206716307161176) (lf 134701986283568) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14161191059) (lf 14630469643) (lf 999913472794493008) (lf 14161191059)) (node (lf 169328347742228) (lf 100067638165556) (lf 169328347742228) (lf 169328347742228)) (node (lf 53332287348809) (lf 1117018066275729494) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326231) (lf 7231790284410349322248) (lf 3326231) (lf 3326231))) (node (node (lf 85231410240267290920763402) (lf 864793393237590074) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1581121) (lf 102266795671606) (lf 1581121) (lf 1581121)) (node (lf 1585320401054597152) (lf 1103512759717183496) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3457353) (lf 7674755336560062316552) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1335435) (lf 10201579531) (lf 999880487445659668) (lf 1335435)) (node (lf 15369281669) (lf 864791188308672540) (lf 15369281669) (lf 15369281669)) (node (lf 99135754527527676485861384) (lf 918844288031850560) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 860209) (lf 134702926430244) (lf 860209) (lf 860209))) (node (node (lf 385055) (lf 900825487650652224) (lf 8781442902787499622436) (lf 385055)) (node (lf 846771849111306380) (lf 126452293746716) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1008921229322191048) (lf 1008923977966157910) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1810621) (lf 138004280098920) (lf 1810621) (lf 1810621))) (node (node (lf 117108257235091) (lf 15301927038) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015642742935) (lf 8043645206227906461748) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224209946) (lf 136354072559706) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195173) (lf 8559964864919107715080) (lf 3195173) (lf 3195173))) (node (node (lf 1279038238836817932) (lf 963880281621315656) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5033730115) (lf 1026937275487518774) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 1103492968776024076) (lf 15369789635) (lf 15369789635)) (node (lf 3391835) (lf 6272559594774731063308) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9463472261) (lf 9060728860) (lf 8191291199919214952470) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 12482723868) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410416455883) (lf 9150539929242110165056) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023635) (lf 138001461329958) (lf 2023635) (lf 2023635))) (node (node (lf 1695903) (lf 13422362635) (lf 999890383050309670) (lf 1695903)) (node (lf 12819226791) (lf 1117002670294368328) (lf 12819226791) (lf 12819226791)) (node (lf 14430134419) (lf 8265105231896812109908) (lf 14430134419) (lf 14430134419)) (node (lf 3260675) (lf 1130534361910591562) (lf 3260675) (lf 3260675))) (node (node (lf 1252047977422446610) (lf 116558433779740) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 2040001) (lf 125358017249332) (lf 2040001) (lf 2040001)) (node (lf 14832804045) (lf 136354877866086) (lf 14832804045) (lf 14832804045)) (node (lf 3260721) (lf 7231862342004387381256) (lf 3260721) (lf 3260721))) (node (node (lf 12819095703) (lf 963886878691082324) (lf 12819095703) (lf 12819095703)) (node (lf 125907571876035) (lf 1035953270835429430) (lf 125907571876035) (lf 125907571876035)) (node (lf 7047274535) (lf 1130488178931875862) (lf 7047274535) (lf 7047274535)) (node (lf 3482023) (lf 855771899526119436) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1188989885118226436) (lf 1008905281637974068) (lf 909811793030365210) (lf 1188989885118226436)) (node (lf 15637717129) (lf 125357747929116) (lf 15637717129) (lf 15637717129)) (node (lf 936861435992506508) (lf 1117004871196672072) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8121147479) (lf 138001461362730) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456909) (lf 14227767307) (lf 1044946176975896650) (lf 11879456909)) (node (lf 3959873587) (lf 15033794656) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 1117018066141511764) (lf 1761367) (lf 1761367)) (node (lf 3195149) (lf 5460866824533992112136) (lf 3195149) (lf 3195149))) (node (node (lf 10268893333) (lf 837768496938434612) (lf 10268893333) (lf 10268893333)) (node (lf 9224227823600260169882) (lf 1026943872423166004) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245099727) (lf 1103478674856214536) (lf 122610245099727) (lf 122610245099727)) (node (lf 3350935) (lf 7453277314084833198088) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454617) (lf 119856969007194) (lf 123708011454617) (lf 123708011454617)) (node (lf 8412634141899923931268) (lf 7822320309438543102010) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8121032807) (lf 1130491477735243802) (lf 8121032807) (lf 8121032807)) (node (lf 3383707) (lf 999876089399148556) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548883) (lf 13691453575) (lf 747678907909849108) (lf 548883)) (node (lf 12013887651) (lf 819754091852234780) (lf 12013887651) (lf 12013887651)) (node (lf 5436416009) (lf 9150566947541339553850) (lf 5436416009) (lf 5436416009)) (node (lf 16040902830) (lf 1130514567882424352) (lf 16040902830) (lf 16040902830))) (node (node (lf 9887580933094851559428) (lf 12214255627) (lf 8560172043696106668064) (lf 9887580933094851559428)) (node (lf 103915728511147) (lf 125358956036124) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040845519) (lf 1035953272043389000) (lf 16040845519) (lf 16040845519)) (node (lf 17249018089) (lf 1130531061630828592) (lf 17249018089) (lf 17249018089))) (node (node (lf 12013756563) (lf 119856096591962) (lf 1071978764487606360) (lf 12013756563)) (node (lf 9002857884217955877012) (lf 7379535397975390371892) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769429) (lf 136353804124246) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277083) (lf 8191020976244990836744) (lf 3277083) (lf 3277083))) (node (node (lf 120409073868947) (lf 1008908581313708090) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926222913568) (lf 8043645207327418089526) (lf 175926222913568) (lf 175926222913568)) (node (lf 141302345490593) (lf 1130485979237498892) (lf 141302345490593) (lf 141302345490593)) (node (lf 3342667) (lf 8191291192222633558024) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597603) (lf 100064618266652) (lf 6493974572352735019030) (lf 1597603)) (node (lf 1368103) (lf 1008906378532012060) (lf 1368103) (lf 1368103)) (node (lf 128107132035209) (lf 1026930679088742464) (lf 128107132035209) (lf 128107132035209)) (node (lf 974931) (lf 1103496268921569316) (lf 974931) (lf 974931))) (node (node (lf 1187979) (lf 963875882433953856) (lf 999889283538681892) (lf 1187979)) (node (lf 3288719399) (lf 900818893063913524) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322158224) (lf 1117012568046501978) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 210015244697710) (lf 134703328460868) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 117110136316053) (lf 1117019160485757030) (lf 117110136316053) (lf 117110136316053)) (node (lf 1581239) (lf 9150449850652492824628) (lf 1581239) (lf 1581239)) (node (lf 122610245066907) (lf 1117018066946818144) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211559) (lf 7231817306008113594376) (lf 3211559) (lf 3211559))) (node (node (lf 2214846487) (lf 1035937875659374664) (lf 2214846487) (lf 2214846487)) (node (lf 5570650179) (lf 1026938374999162934) (lf 5570650179) (lf 5570650179)) (node (lf 1035953273856082082) (lf 1103509461450686476) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3318163) (lf 7453151215494289850380) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 100067101958198) (lf 7231844337501482516506) (lf 10000375941)) (node (lf 15637733541) (lf 112163071459356) (lf 15637733541) (lf 15637733541)) (node (lf 981897982156300426) (lf 119859653066816) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056371) (lf 1130514568285077542) (lf 2056371) (lf 2056371))) (node (node (lf 1140957193) (lf 117661435486294) (lf 104465013866538) (lf 1140957193)) (node (lf 1450033) (lf 136353133461624) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 963886876946251860) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326211) (lf 1103512764549021776) (lf 3326211) (lf 3326211))) (node (node (lf 100615985504407) (lf 126454038577180) (lf 100615985504407) (lf 100615985504407)) (node (lf 1531963) (lf 8043735278220454035508) (lf 1531963) (lf 1531963)) (node (lf 69825498701915) (lf 1130480481410842632) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424565) (lf 8781388844198808289288) (lf 3424565) (lf 3424565))) (node (node (lf 1318945) (lf 1035944472729141332) (lf 1318945) (lf 1318945)) (node (lf 117111747322053) (lf 136351656640566) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108608643239) (lf 1130496975025029142) (lf 128108608643239) (lf 128108608643239)) (node (lf 3252619) (lf 8560009903114404757516) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10268778629) (lf 12080701492) (lf 7674584212968361459744) (lf 10268778629)) (node (lf 1908873) (lf 119860458373148) (lf 1908873) (lf 1908873)) (node (lf 1695823) (lf 116561655005256) (lf 1695823) (lf 1695823)) (node (lf 8523800631) (lf 1130525563669954602) (lf 8523800631) (lf 8523800631))) (node (node (lf 14026940553) (lf 981902375571374166) (lf 127556100358232) (lf 14026940553)) (node (lf 12148170899) (lf 15302230142) (lf 12148170899) (lf 12148170899)) (node (lf 5973401623) (lf 136353669906516) (lf 5973401623) (lf 5973401623)) (node (lf 3211535) (lf 6493884492663606050824) (lf 3211535) (lf 3211535))) (node (node (lf 88520954912905) (lf 1008905282778824756) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953559221) (lf 15302295604) (lf 12953559221) (lf 12953559221)) (node (lf 1008928926708973726) (lf 1103489669972656136) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3506497) (lf 882809989696618504) (lf 3506497) (lf 3506497))) (node (node (lf 1008911880453079192) (lf 1117015863091724384) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 5839118409) (lf 900822188511789114) (lf 5839118409) (lf 5839118409)) (node (lf 136904835916005) (lf 1130500273828397082) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539327) (lf 675621313871790100) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1138821) (lf 119856969080922) (lf 792714904183635988) (lf 1138821)) (node (lf 1315079680977813508) (lf 954862082686615580) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 57729796874309) (lf 9150593969139103825978) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407076245678) (lf 1130525562998865952) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 774698310208405636) (lf 864793392096739386) (lf 8560226086891635212320) (lf 774698310208405636)) (node (lf 103915460059277) (lf 125359358738460) (lf 103915460059277) (lf 103915460059277)) (node (lf 12396644407632502259728) (lf 126457259802696) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2105595) (lf 138001864179780) (lf 2105595) (lf 2105595))) (node (node (lf 29139004465171) (lf 15033171979) (lf 29139004465171) (lf 29139004465171)) (node (lf 1396180759362289702) (lf 8264979113515059462196) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 12691792317210438565960) (lf 123159932829786) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3440925) (lf 6051207670890045292552) (lf 3440925) (lf 3440925))) (node (node (lf 981886983751221386) (lf 981890282084319296) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12953575585) (lf 7822320307239519846454) (lf 12953575585) (lf 12953575585)) (node (lf 1013431976714698912) (lf 1103472078054785036) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3391829) (lf 1071931485487562760) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1409359877) (lf 117656804573212) (lf 747680007421476886) (lf 1409359877)) (node (lf 1324114369164140578) (lf 100064014286876) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 127556839309448) (lf 1008918479602712640) (lf 127556839309448) (lf 127556839309448)) (node (lf 1666396739890462770) (lf 1103509463061299236) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695889) (lf 12886040640) (lf 792724799788285990) (lf 1695889)) (node (lf 7449468967) (lf 1116991675178090548) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 1117015866581385312) (lf 6107603027) (lf 6107603027)) (node (lf 17248821441) (lf 1130534361507938372) (lf 17248821441) (lf 17248821441))) (node (node (lf 954862087250813074) (lf 1032203) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 2039991) (lf 8043681235024925491252) (lf 2039991) (lf 2039991)) (node (lf 9224371956933029609626) (lf 15033417824) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326247) (lf 6051252706886319079432) (lf 3326247) (lf 3326247))) (node (node (lf 6375596055) (lf 116561923997780) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 1026940574022451254) (lf 15235326147) (lf 15235326147)) (node (lf 1099005867797004484) (lf 134702926299156) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3440993) (lf 8559955859918876213260) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221666949) (lf 1409035) (lf 747682206444732442) (lf 13221666949)) (node (lf 1368201) (lf 125357210992668) (lf 1368201) (lf 1368201)) (node (lf 121510062301387) (lf 9150593972437638709312) (lf 121510062301387) (lf 121510062301387)) (node (lf 9224480056518695862450) (lf 137999850078246) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214731785) (lf 1671307) (lf 882802289893998640) (lf 2214731785)) (node (lf 11879702701) (lf 14228488276) (lf 11879702701) (lf 11879702701)) (node (lf 1531272257522401300) (lf 9150566961834990714964) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3383707) (lf 138004279394392) (lf 3383707) (lf 3383707))) (node (node (lf 118209782210711) (lf 105564660236352) (lf 118209782210711) (lf 118209782210711)) (node (lf 1414162721943142426) (lf 1026938374864945204) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825364451407) (lf 1130485978969063432) (lf 69825364451407) (lf 69825364451407)) (node (lf 3408183) (lf 7674593206973476683784) (lf 3408183) (lf 3408183))) (node (node (lf 53330676293661) (lf 1008923974476496982) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111478853765) (lf 7822284280641524072506) (lf 117111478853765) (lf 117111478853765)) (node (lf 135805726941351) (lf 138001461198870) (lf 135805726941351) (lf 135805726941351)) (node (lf 3449251) (lf 765688908372852748) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7379382255801213173892) (lf 98964502642699) (lf 747685504979615776) (lf 7379382255801213173892)) (node (lf 10994520702000933650442) (lf 136353133035548) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449747535) (lf 8265105225299742343240) (lf 7449747535) (lf 7449747535)) (node (lf 16712130775) (lf 134702926528560) (lf 16712130775) (lf 16712130775))) (node (node (lf 7674638256168252833928) (lf 14362001419) (lf 8560226106682844512324) (lf 7674638256168252833928)) (node (lf 12550824099) (lf 6863008549512073887796) (lf 12550824099) (lf 12550824099)) (node (lf 122060220809366) (lf 8486484176279750525014) (lf 122060220809366) (lf 122060220809366)) (node (lf 3326223) (lf 630578720528236552) (lf 3326223) (lf 3326223))) (node (node (lf 720660063086346376) (lf 1116991673835913268) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015911309487) (lf 136351522422836) (lf 105015911309487) (lf 105015911309487)) (node (lf 1843297) (lf 1103496267042521096) (lf 1843297) (lf 1843297)) (node (lf 3195205) (lf 1044939576282251272) (lf 3195205) (lf 3195205))) (node (node (lf 1335331) (lf 136354743910520) (lf 1335331) (lf 1335331)) (node (lf 1468220762757857346) (lf 1117004870257147962) (lf 1468220762757857346) (lf 1468220762757857346)) (node (lf 15638257865) (lf 1103509462390210586) (lf 15638257865) (lf 15638257865)) (node (lf 136348502523915) (lf 693635712381304852) (lf 136348502523915) (lf 136348502523915))))) (node (node (node (node (lf 1204359) (lf 1245319) (lf 882786896731209748) (lf 1204359)) (node (lf 125905692565667) (lf 12080021532) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259970569) (lf 126456320278586) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944145) (lf 1130494776941264932) (lf 7449944145) (lf 7449944145))) (node (node (lf 253969) (lf 963872583899070522) (lf 8781695102167609573408) (lf 253969)) (node (lf 103915460010125) (lf 1867804) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085556937) (lf 125358554316884) (lf 123709085556937) (lf 123709085556937)) (node (lf 2105565) (lf 16443228248) (lf 2105565) (lf 2105565))) (node (node (lf 46732801187861) (lf 126459139121254) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819292327) (lf 837768495193604148) (lf 12819292327) (lf 12819292327)) (node (lf 52232909905947) (lf 1117018066544164954) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211553) (lf 7453160220494521352200) (lf 3211553) (lf 3211553))) (node (node (lf 15944730714125) (lf 1116998270905679936) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953460897) (lf 125358017265718) (lf 12953460897) (lf 12953460897)) (node (lf 1153045214430625952) (lf 1103478675124649996) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3178841) (lf 5682263784414951669772) (lf 3178841) (lf 3178841)))) (node (node (node (lf 2483134469) (lf 229387) (lf 1044939577221775382) (lf 2483134469)) (node (lf 15503515811) (lf 954865381221548060) (lf 15503515811) (lf 15503515811)) (node (lf 12175256455500754599946) (lf 8043735284817523802176) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007251) (lf 1130496976098770982) (lf 2007251) (lf 2007251))) (node (node (lf 1302663) (lf 105562445430848) (lf 1071961176059789350) (lf 1302663)) (node (lf 16040468655) (lf 1116998272247857216) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 136354744336504) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 138002265997386) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 100065759117340) (lf 1237015) (lf 1237015)) (node (lf 1482905) (lf 109963242962996) (lf 1482905) (lf 1482905)) (node (lf 14832853205) (lf 126459139047526) (lf 14832853205) (lf 14832853205)) (node (lf 3309867) (lf 7674566185375712411656) (lf 3309867) (lf 3309867))) (node (node (lf 14966595743) (lf 126457528647782) (lf 14966595743) (lf 14966595743)) (node (lf 11953868501719538221060) (lf 1026943872557383734) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1099005867796758692) (lf 1103509461987557396) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3424615) (lf 7231817308207136849932) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1237127) (lf 819754097288069172) (lf 882809990904578074) (lf 1237127)) (node (lf 11879620745) (lf 954873077803057180) (lf 11879620745) (lf 11879620745)) (node (lf 114912724033677) (lf 136352327729216) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007221) (lf 1103512761730449446) (lf 2007221) (lf 2007221))) (node (node (lf 5436088337) (lf 981901276328181844) (lf 1071953475720118320) (lf 5436088337)) (node (lf 864788446912544912) (lf 14631141466) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1098999269653364884) (lf 9150593983432754987092) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3260681) (lf 1103512765488545886) (lf 3260681) (lf 3260681))) (node (node (lf 7896026205551489900678) (lf 123156846280800) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9224227824150620029098) (lf 1026940573888233524) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123710025195727) (lf 1103472077786349576) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391803) (lf 6494019600652427411464) (lf 3391803) (lf 3391803))) (node (node (lf 87046201075363972919820304) (lf 1117010365533585494) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125907840311429) (lf 8486367067296275890234) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108013067185963174) (lf 1130525562327777302) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3187075) (lf 1044939576550686732) (lf 3187075) (lf 3187075)))) (node (node (node (lf 352267) (lf 112162400952374) (lf 792721501253402656) (lf 352267)) (node (lf 102816082665643) (lf 125358553333788) (lf 102816082665643) (lf 102816082665643)) (node (lf 778319) (lf 963880279876485192) (lf 778319) (lf 778319)) (node (lf 16577650871) (lf 1103492971191943216) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812127763) (lf 117656200593419) (lf 8781695121958818873412) (lf 1812127763)) (node (lf 29140480991253) (lf 7822239241346715402292) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553951382) (lf 1026943874704867414) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3211543) (lf 6051198663690790535176) (lf 3211543) (lf 3211543))) (node (node (lf 50031738724379) (lf 981884784526180406) (lf 50031738724379) (lf 50031738724379)) (node (lf 864796144299327646) (lf 7379535399074901999670) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 53332287299617) (lf 1103503963624030216) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227975) (lf 882780299661443080) (lf 3227975) (lf 3227975))) (node (node (lf 2886000675) (lf 126454038773862) (lf 2886000675) (lf 2886000675)) (node (lf 1468229559387799618) (lf 116560715481146) (lf 1468229559387799618) (lf 1468229559387799618)) (node (lf 16712016073) (lf 1130494776672829472) (lf 16712016073) (lf 16712016073)) (node (lf 11543969927) (lf 855771900062990356) (lf 11543969927) (lf 11543969927)))))))
set_option maxRecDepth 524288 in
private def p32114 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13b48e845b78e12077c14d8e9304c6362406c82951cea39840ff8dc5236637e402882dd01060264156807f0d2a46bc2db837d070e0b5436487411da21af422f84590d761ce475b8ec704ee00ec1d3817d0025469e8e2872c9b8b1c248d98df923e20c440ef829b1d260a5473a82ad1b8a1af437e872d15b639841938de3234e470e0d981449b8b470c38481df05363a4c1318d8901b2473470d86d900ca00dc0b88dc4a387473470d82dd03d647348e151f1a39a386c34a91b4a39b47341318d88a3a315d477051cd8e12077c14a8e7523b20b1c73081ff05363a4c156807f0d2a16dc1be838723a116de38481df05363a4c14a8e7503fe0ab418891cd0b6d47be16a9155046547b63ef872ca3b31a546d8c385065e0e02384c709017247b2384cdb103be46a48ef8e1b01a201ec34d87091cea0a9c8f681cb038e070c7708de31bf2067423f91af23b202b415982491cc147b60ef91a923d70af434a91e9872a0e02385c7e10e151c266d881df2352477c70d80d1235e0af403d86950d260a341458e3b005600bc01f91d71bf2067404686e50d7a1c248f48381018e072c0e384531dc2378c76380ff0a4206228f4c1df072a46a634d8695054a0aa404382c323cd0b760ef869b0d2a02bc05980b507020b748d482a50552479e103828aa353077c34a80b3016a0e0416e8e93070e46a405b80af0d26024c07480e5089e3b4470d8ec7235e0c7c0408e61055e1b228f2c7df0ef5478e23981b5015a1bb437886bd0d8a1e443bf84970a960fda8f0c7e10ddd477e0de8695057a0e641c051d981fe47628eec695037a0e5c1c051db81fe02b48ecc6ed0dde1bc435e86c10d8a1c74385870103ba06242a58146a3af070c8c851d580a2025a8e9c10102b1474606e91af03b61c7439086bd0d8a1bb439686dd015a08d41f8806ca39b08cc39686bd0db203648d791cd239f000c03251cd828a08cc8e5c7030f821cca8e4c14500ca471e37e91c58fbe1b6237cc71f0fc21be28e1c3971c3546e634a80872371470622c844ea37f46fc8d3c0f901fe469a8a4c089229146fe34a837d07020c4415582c70292398438281ff046646f6366873483bf077c57551bb8e6a02b436686f483331a543498198a3730b0c14351b78d2a0c848dac39706f946ce34a8693236302140ca51af83561a5434981ad035e37e46f1808503312b6e0ff82328b6f0c846f141df8d2a1a4c56d837d070e46a42db80bb018a032415582c7057a0b0c7308e931cea07fc03f81df013e0b543a086bd0e7209dc8d28df9030605ec50351a58d2a1a4c0ca4199821206620efc3870d26077c70d86c91da244c4770847f235a034c06c8db11b12469404b51ad85aa02b43a087478fbe1bb2364c0e105aa1d0435e86ed08e602b20efc6950d26037416a87410e8e1af436486ed0e4602b423f8ee10ae215dc0ef91ad032a37e22dbcadb23521a54349864b0c760e1405c80c70396070c0de8ee1235e3b1c22983b30b6e09942de51af9bf2386c8d686930a42281a8d6c19b033a37146d891ab809e025a8d4c695016602d41c251a58c9618ec025804d0b79448633186af1dcb44843414adb8d2e190c31d8edb15b646948d486911dca104456351a995b617ec57951a7a32237e28d2d1a50bf22bca8d2c6970c8618ec3488af295b70c8456d51918d2a1a4c892c08503312b6e18f8edb0c9a192c3218de3224a3b942ed84fb09de179c56d51258bca2bd41bfc66322490df61bf80c506f9458e28984950bda458a3adc65d079e151c26e46d58daa1d6a8bdd17b0eb9460e3cd86870da71b4c3ed47a5a3221f9236bd1830dae1d743d291a386a618d429251a18cca17ac341519f82fe068a8cec79b05ca1b4c3a88302a33704540bb51998cc61ac28cbc303232b1f4c3a6c7e30e99464e3e986868da31f54368876d0715464636b87d10d0d463e31a8302a31b198c343518b8dae1da28c4c4b70a49461e33786b0a30b1b5c8c1c769071946061c683190ed21d563f38754a2ff075c1c6474f8e9e0e34368876ca2fb1f948bdc7e70e9545e61718302a2ef01d421c47cd8f9a18da3ccc7d70f3145d63d287e70e2545ce3f387a4a2e31b443ac8318a2df1c5c8b6c7d70e9d45ae015802d0b5d45a610882c50509459e1618282a2cb0b0414251638d0645862c084b18faa1f5c3db44a7894e02dc258515f8cb616da8aec66f062d456e25a84d086130c240828132a2b3058c0808132a2af455c2068f8ca2af102c2088f90a2ab1cb43ef874086cb1a541b68364a2a71a541b2515186e21aa20b7c05d01d605bc03b514f8f0245363e08702a29702f40618030841708241058656a293122c229514781d606ec0b481eaa28b123c06551438a8a11a28a0c6450ca213e289fc54f0b0944f62a2846c83eb02c405f81f083df07d405981ee97c72afc1b68be2a277163489cc487095d44de06281f0a26b0fdc24b877b0fbe1e42899c2bf0c2913f627e864709ed16462c985910d5144b62c585890d5136066ba85211b0115be04483b3225915ae2b780c70ad544c60df858d090e15c2897c05d01de10ac03b512d88aa1214225512b8c9a18fc894c5450d51449e24e84a50195449634291238d5e44863e8911f8fce1f9288ec1110325446e3348686a23312fc2608030a22f0b9c1a85115841a0b0412351138972148a888c495196d) (ReplayFast.packedGroup 6 0x48c61728300a45f070c1c24195837206526fec1c11bf948b6165922b857a0272914c2e706a5489e0728dcaa44b0b2c6c0c4890c251f963f387e5233135666c08d58a44712240655221855a0abc71f521f8b82183a90ec3a90025486e34a81c706420e12739c0e31ce5486690c82cb23b2031c309521780be071c90b5219859e027290bc32102b1481e1729206a42b09e405691e10e751ce63ef87389d6f021c1618695051607dc75b5213806a023a908c0ad23722b6a907c7cf0e614836390920b8f9e1b72904c0ad238a0522903c301240b45ec1a952038fce1d72900c0b503d53afe2098ebea3ff037406c8d5ca3fb181463051fb8d2a0d148fcc33506f947de8ca868482df01240b751f5806e01928cbd1970d0947ce2e48e4ea3831f84373409d83be187404e51bf8fc21cea8dcd1bf0e6146d604180e9012d46ce0d6819d235f02b40478e898dda1f7c3724e738106011c04b472d8d2a307a366c4851ce51af639687350d7a1b3436c87831d111b1636291558de202b2770c0ad0dda1bc435e86c50db21dfc744d15500d139f63e7877e9b631cd43d7878288ef07dc145419983fe08d204ec74103be066404e84769b3313a474446c18b920ea41ff409d9c86071c6d88e6503fe027415b8ee10d821cbc6cc4e7381061a4c8e044778332027c0ef87411c860adc6e984771b6239940ff8e7d1ad2035c70291b31ce637bc8c8c23301fe46bc3994e7d8e82077c721864b0c8618ec13782630bb63a3c2dc85c51a7511de6e98199019a027c04e847703be12043a08e43056e031406381cb038606f47458def1c0a03fc06f80d71d0a35a48da82631d1e171402380830d361a5471281f9046a1cbc39a86c10d9a1afc3c19191005e0e8c14580130542011404d845f1cf9464634984531d02353e1d484f107fd066623b808303be12043a08e43056e1a540cc80c50356070c0de8def00fa02b437886c50e6246d474785c5046a07dc0ff828b1cc9066623b80830e82390c0ef91911b6239948ec80c90332353c8dc419983fe0adc0cc8d998b9208d20cccdfd1bde120415b86930e621cd436286cd0de21e0c0568199036a381474591311b323a126d8c695058636c28c8c69500fa01fc6f78e6523220b0c015828aa373120415b8695015a1bc4362873123520c447398385058639940ff82350b8a3a3c8dac26504de47ca8d4c69504662b6c0fb8e6505860a2a739c695062246d223bc1df09021d0472182b70d2a46a46d091b900f639948fb91f923ea39cc0568385017606647028d4f03fe0adc3498dfd1bde06d42e48e8b046a44c423b8e84833306b40d78def0332374a8fac1ff00f60adc8fa86eea3f347dc34a837d1b4203441cb8e04a3ef1d0472191a9237239940ff8da100f6077c15b831104661cbc8fac6c11dc31cec13c4e7380f606ac0de80ad01a238126fec085033111de03d8477056e1cc436286f101aa02b40d587350d9a1e0c39786c10f1636642458e81075211026ccc4770d2615d42738e89081636562e483fc9a9f46cc6fe47418d2a0b1c3a081ab1b611d060ef8e730e820b1c8ee82b500fe1a54125831f04ae0df41c3848123e63b846ca8d991d26353a8f9ce051c4a3a4c6b44ee180fe034c7704e738e8246a48dc8e7303bd47c603280030289476e046874385aa1b9c3f08742a3af02248e8c48501951d061258740a36f46dc05651cd8f9e1c028e2c701237f1f3c37851b78de646be8a681448e931b343a451ab836606d46ef5155800e0fe2770c2b123591d0616386950e821b226fecdef0366374a6e5c083235536ce3ef86fc8e831a6c16380830b6e0a840ef80b30356072c0e381c3037a39cc03f82b50e8238946e58de91bfa38d406e848323b6020c0cd8097009e36ca3a0c1df058e020c2db8e73056a01fc0de81cb03561d047028e8b09063a4c12b8d689d2700e406b8e6180ca1d1e05687470db11d060ef82c7010616dc73981fb056a01fc0de81c3039606ac063869b05421a54730831f06fa0e1c16a87410d7a1ce413c4e6181061a4c06e80e11cc238448e08e0e9ce7399412c86211ce51c3e3e0870e9cc30ad403f869308fa2b7c13c873b0d821bbc05680dd1bce148470b4709890646b22dbc6951d25077e34d869503be1c2404185b705ba0b1c73082a11d2708341454e6185ba371634a83951b890b762db8e3b1cc207e40ef869b0d2a0b7404f80a7035646bc70d91df1d260a84161838507020c441c391ee9b13455416a42dd9cc21a5416e8e93057a36248f481df0e120a4473a82b300fe1a540e58ee108fe02b437886c50e622b6c1888eda9b130b7474991df1c36035c1348d889db70e541be42dd8b6e38ec73081f90e12020c0ef869b0d2a0b3c15082c3051600ac8eb8df900fa0b7475b80dd23ba386a16ec69505861c24041828b00420b74237847f0196072c7704eb7855e1a5405691ad0de20e1c362837d0e620c4411945b78e12077c34a8295053639d4749807f055a16dc0d581cb037a3b8470d847f01ba02b437886c50e623adc73091ad15b60e1c188837c9d6f16dc0d5870903be0a5473a807f05363a4c15681cb1dc211fc0de8e1b01ba02b437686bd0e820b5434a83871b8b0c7c1be45b78d2a16dc16386c9863e0e122dbd1b31bf21c240ef82951cea1a4c2db8e1b23ba0e5c8db80c91bc606cc8df8edb09ce)) (q (ReplayFast.packedGroup 6 0x3aac0e681c707123a8c14481cd038e371c7238dc9038e484a6e4c483035601f42e487089b8f07340e392571be5363e2e4819888ef172492e4289839a06ec0e380d71c1107361c481cd24ae06ac0628dc71b9a377c03e828908fe11dc6e78de71bc60adc2e4870901b2033c6c78dd28e1346ec11a4477839a373415983891bbe11fc14492571b8e01f40d580c51bae47746e480d724290ebe0b88134871307340e481cb1bad0a2606280b90d2a07dc0ff828b1b9d073623b81cd1c120a2406283af1bd20e243848e171bce3aaa70bd2571be601f490981ab0d260adc2418e171cf23a9c11a87350f5e1e0c8f88e9b0a42313a753c5c504d63a9a70bc2b701b202b437887cf0e6247f411a4709a4ae37cc03e81ab073e39e406c82af1bce1c247554de7818e03143094477818a073492b91dd1bce11dc06380c5072a4964301809c8713073492b80c5075e0e246f991dd1bcd0ebe0df81cb1c110e2606281cd1bd20e1c14480c708ee385c909807d0356031c06283891d3a036c23a80ad0de21f3c39883af04690e2676d83150626484c07f9191046a1cd43d7878323e23a6c23d8388a3e3031c05c869308a60e8c278847f07fd464606380c5075f170430b85c91d550e2603e81ab0dea1b2c05680d923e20e24009876b075e0ec43e5c7e30f9618da76dd2130356464406380c51c2f0adc92244778512073406380c50d2a47741be831108ee0adc92c4477835611da6f4cea31b37477470b4477a49a1c0c3e0873308ed0a260e680c51bfe477472341cd839a37a46cd82889bd3073406380c50c2602726dcc2af05a9366e1888eda839b366c0e68e46853700e416a806524161d120e6d2571be601f490980d7035602cc05c8de91b723a740e68033006a00e401d8da31c523a5c04c829b08b639e474d82af08e246b26cdc0d724ae06ac05980b90d2a0e1c144831106fa366c6f9807d1bd2484c6dc8e9d039a00cc01a80390076368c7148e9701320a6c22d8e791d360abc23886fd8e8e01b20e6d2571be603fc0e7813f039a035c0d586990d261a5c03386d90fbe1bf40a384e70b3e15aa6dccde924ae37cc07f807d039e04fc0e680d70356031c05c869323e2019c36c87df0d761bf400981470746139c229856b1d3615dc6dc51f1816602e401980350076368c8f88e969b73495c6f9807d01ae06ac03386d90dba1f7c3e786bb0e42004c0ee83a71b723a5a909c0c501721a540fb81ff247d37a620092131d3a37a474b841d1d41484e2108ea09bd3495c6f980ff00fa035c0d580c7016637a40a386fd0fbe1b9438e8db903ba15dc254845f2426368a6dcc0b30172066c0ce8db91b46013c8f8c45f013137a62778ea09b370e1c34a828906220df4723428981ae495c0d582891bd601f492686fd0e061f7c3e086d90de637a40568d9b1c3e38ee01c80649b37035c05980b900ca00cc01a8d9b0536025c7218295244137a623f8e5b0396391a144c0d724ae06ac9328e3b1bde47c46f4828924c637b28f8c0d724ae06ac06380c503f247248f882b70f5e37e439a92669c7706ac932926101ae493437e87df0db238ec6d09269806a0192932c0d7055e472271dc1ab249a1c0c3e087330dfa1f7c36c80d7018e031493291c900ca0adc00280391c76499e11b8e758b82185a71dce75051238ea932c1ab01ae498e15991c8a4c306ac930924d0dfa1f7c36c87030f821ccc06b81ab018e03148e48065055e0acc15b80050072389411b82910b82185c73a526181ae495c0d580c523920abc1598def052237b292fc2ad1cf1497620483f8a4b7031c06285d10c2d11de06280b90d2a2b6c11984771c0147268f887af0e6a08cc0068005239147c6370870523e146e68dc8238a4b3184c70d525782f206526c7c2911b1d479e8e6870ca3c3004c05691e10d7d1cfe3d7873e9c4b1a547128e65010e479a144c20705111de63e787788f0b1d9c3c2429181061a541488286a4ab0afc3094e899d1202b2929c6ef0159494604391d8851b48ec1c842898d2a021c1468288a49f482c374524d81fe0512925c6950386492615e838084ef01fc13b523d85720a2a8ecc69523b147563f4875f8fc61d7a0edc0d7035e076c0a291cd0e410a6e04180e70536475291dc7d50ed9476610682c1051546964ba918b93a2047c4a846d38da61e6a8c2c4b10b053b6e34a8eda9bfb198c34247a78fc61e9a3aed1850eb91f563eb87d48f2f1bd4056473b8fc61e5a2dbc2e50605065634986952316476491d923d1bfa39e46eb81951c1206bc8d280c5018e0714751873b1cce0a2c2db802f040e391c2298e29055e3a6c040847b1d2635b4309826f1d56491e3108ea68e771cec922c6131d551cee241873aa34b48ec8d2473b855a01fc06e80ad0dde18843f08ea70e76096413c81ff1c8d490e31082591d4d49061378ea6832b48ec3498695032948fe1458e66a47b47646f9523b8d36021c04182a510b1486607281eaa3b3462c8ec92191bdd462e8c5863b0c9647ec12e826b0b7227d28c5cdf30c9618ec12e826b0b7237f4327864304a20cac91e8bc924760b3c173918b06a548f6325863b04ba09ac2dc923d18b5462e1c5918b0eb948f616c8aeaa47718ec325869504ba09ac2dc8c18a4734654180427b84f61cf43e78731246f066491ac5c10c19476691681c323b148ce33685510d61) (ReplayFast.packedGroup 6 0x120434981cd0aea139c1fb83ff0826172472b47019b4249540ef84810d2606040e685710aee01f42078dc70f221c042e48dcf1c8e0ad48ef80ad035a37fa380cda103021a4c0e685710aee49540ef840f0f221204321864b0bc601f4380872c9b9f1a4c34a91f30b9202242298e3f005e48f23c8c4810f221bb26e3c40f1b4249540ef84810d2606040e685710aee15d42738dc5875244d23c8c7df0f22125a380c183015a0aac15b87009b43060424784871b423a7404e81cd01921a540c084871b4247a474e4da98e82188c73c4da18302123c30d81de9b3b1cb42e486231c85366e15882b71c850a1e03082bb0195076e349864b0c861a5492a85e3050e44c470d81db1bfd0a1e1438ed09b1f1a4c70291311d090a1e32586430d2a0a1c7294c23882610247584c1f80da48340f04c07891e1b9a3e1c235000a0192373c2c90c25182e1628e7488ef001c03342878bc6076e2e48c1e8303076c7518181013a09d60e691ea84770af48f441db8302073413a823b03b6035c06780db1b8e0b1c143874083b7076c0c0823b03be0ad423f81b500fa02b437687df0dca11dc3a08e790c4609ec6e34477830209d411d81df039a0aec373861b1b8a3a72148c03900d108ee13a823b08ee036406780db1b8e0af41484477830209d411d80890d26032422983b307460aac23f81b500fa02b437887cf0efe48ac0c081df1c8e11dc74b423b84ea073411d80d701b2033c06d8dc705220a1e37391df1c2108ee0ed8181047611fc03e81b503be0ad405686f10f9e1cc46c7809d1c8d08ee0c0847f00fa06d40ed81df056a02b437887cf0e621bb43ef879104ea0734373823b050e01f40da82b5015a182c380c1cd0d2a47a4723460b8dea1ebc3e182b50b92182a373c0890d261b9a11dc2b5039a1a547298e9d03fe17241c2831104751b9e24280f52322114a143c40f0a9e125a0edc181039a190c34a864d050e494473382c7070a0e043a08311064e0e1c8ef8dcf09fe380407f84f103b605fc60342878302077c321864b0bc60a1c302872d02fe2a920efc1df1d550a466d086cd1d090a1e34a8aab02fe308a13dc035012109d6290827b0302148476382751cd60ad423f81b500fa0a1c05680d701b2383c74091df1d350a1e0c085211d8e09d473582b5036a073434a86f10f9e1c043988e9b070a0c4456d86e71c9d09d60c085211d8e11fc0da807d04ea03640678e81052236a213dd22d1d3509d634a808723b20a2c72781f7056e47cc3844181850e06042468ddf0c250606143827500fa06042448d9b05560b241628e5b04f639ba6cdcd810301302e06c84791bc506061438ddf0302184a602c47107521b1620783f883030a1c7618ecb017a0ea42078ea3030239bc362921b23551c0e56d921f0d791b1634a81cd070a103c1438ec3075211c436283111d8611c406d807d0efe1e043e787c10de21c0c05682b31cb61b9e193924d1bb106060e68695070a0c441c08ecb01b601f48ec828b1cb607dc1038e35007201a436c87df0d76004c0c086e68d8b487c1fc42879816124414382c505920afc15580c9017614840da827500fa1a4c6cd844f0d9a115422983a3180a368430685c108fe1b146ce4da181b2033c6d04d9d8efe1cc41fc84090332392a602c1b500fa367473480cf006a11fc6024d9b858a0b2415580c91cd6393c13dc1ff04f5302e14382cb0556032405d85210d263a6c74e8453074637ca602c4091bd10a1e6c0861304ea0a1c29081b500fa073434c86430d2e1a54326846f091a3a6c8f88ebb070a13fc6ec8c0b01b60c4407f84f10a9e482460282ad0b36477c74042878a4206d4309807d039a1a5405e846f091a3a6c75d8e6b0702036c8ec82871c9e3adc16c8e8084eb05fc0c282751bde366c6efc2cb1d45366e6ef81cd0d2a3a8c1c2838106220e1c0ed8d9a9bdf05fc0c1807d1bde12448dd82ab0596371c23f80cf006a46ba8c8c023019537be03e86990d264644044848d089e114c1d183b308da022c8dd82ab059637bc6e351bba3fa46462908275030a05fc0e686951bb23a6c165838507020c441c381db23ba383a13ac27523763a8a373cecb00fa11c43738e6f05664842373cecb08e201f434a8087050e3adc16c8e8a8d8702b437787e10d7e487213ac521030a05fc0c1807d0d2611fc8c89213092212249128dc71d36033c01a808908a60e8c04786e90dce1f3c3f086c30dde004c13a80aca427148434c869323e20224246844f08a60e8c1d9846d0116484c15582cb1be6371a909c52123e247f62468612a3e346ec74d51e38596184a8c8d1911db6399c8ddc2cb243546467358e9b0586486a76dc695010e0b14145802f0d2612342294ea78556184a747c4891c2f0b143094df380fa37be06d840f23c5374e05680391ba5371e7518e9d1b4614846e34d9d9cde367473685210d9a39aa37bc6f7015937666ef85211bb137a60568dd38dda1f7c6e6c6d900d1302e32685490c8613fc34986951822302c29084f11bb107360e68251039a495c0d580c7018a37346f78e79038e072c3a08dd31d16185c92d80ff0b823a3c20a847f09e2051c8a783fc9bc710547704dd789e248226e6c1cd018e0314309874124863aaa6e4c6ed0159371e3668e9a8513497c73341cd818e031430981cd038e0a241c4ceab056e391a144c1cd038e))) (q (q (ReplayFast.packedGroup 6 0x1a4c6ac91fb13c9023603d80d3007e0232398c7cf0e52086237ac02d07d51bc604281c50d9918ee34a923c88e3166425741df820600c2056c0ad00d2077a1c4c06103760c8c0ac42758376032a11dc02f07d5077e12b8d6c815b06541c48e9b015a077c0e78e471cf201a46b68275037e36a4750823b04c638a211dc693091e15d42738471055e07e41d4840b047509d6751852100d235b431d864b02ea098c13a860b0b7a3a3c34d869305422b72305c04d225d09d674e8e7900d235b43159240815b0e2474d80ad03bf01a46b6826f03be491c73c40ad9cf23824723827508f201a46b682631c5207e424780dd035a0abc03e87090c16399c06e81ad055e01f405686f10f9e1cc424786f484eb38240d6807d1d4611ec13a8e8f091239e406e82af015a1bc43e787311cce1bd6157923684eb3a8c29082748de71c8c3e086f308f202b2377c57703c11bb66d882348dcf1bcc05646cd81ea166e24380ca889f3a2404842898d26190c326828884eb3a8c70486990d261a5c2cd82751d390e2603482691ad90b761ca924a851313ec2ba423b9b8e0fda034c0690329076e8f286d880d301a406b80d90476076c702809d0596477211dc06901b208ea0e6c70b0ef901a60ed8069013a01a4144846f23c506060f5859880d30e24144846f00d206040e6869308f211fc7518e9b0ae236a404486cd0ade113c24f8da318460674531428983b60a2404e8289059601a40e68695070a0b7437682ad0dde3604188807d1ca60c9c3738ddb1c6a03fc0d98dd68ddf0b7437682ad039a0a2434a82cb070a0c44034807d15b61cd43d786f5015a06d471a86128ddb0b740348289059648940e68695070a0c441c083871cda021c8ec828b1ca607dc15791ee851301a43bd807d03b61d049288289015a1bbc3f0878b0dda1f7c37281811d3a10fc74d86cd04f6368a3a0c6430e82192c2f181810d2636823a0c0690e821dee0d68da91c351d063a0838903b6497c03e80ad1c8e1bc43e78731091248da3a0c3891d1e399a1c4c0691d390b760ed823b013a08ec03481db244a3a12034c47303b60604349864b0c8601a41c4874105ba178c31187911c850e260ed806907111c0e36c806c80d301a48f180690dce073434987031c3615d42738dd88e07103c0ed807d0e06497c37e470384761c0c1578e468e0701a4207807d015a1c0c76d82c51cea383a381c07d1c7e48d46ef423b83b639e2034c1db00d208ec6ce43899cf2188c0ef423b80d203240e68695091e08ec70d8701235508ee03480c9039a1a54364848d0192076c03e8e1100d249447334069881e076c034823b03be188c73c8e431cae172435e423b8712366c16e40698192103c0ed81cd0d2a123c03480a7036a386c72d8e8b07020e141c3831104761c0c737423b819202f434a828b03ee47ba034c48f03b601f46e980691cb63a2c1578e6480d3076c0348273047648841598e42847701a40e680c90d2a374c1c28311091a01f405686f10f9e1cc411d8adb1c9d08ee03e80ad0de21f3c3bf823a80d31a540648dd3091a02f420781db00fa392c14582071cca36641578e4f1c3e00e403486d90fbe1dec11d4d998192076c7408e25075200e403486d90fbe1dec6cc83f69ccb032434a81cd07020e1c05686f10f9e1cc48d68e57839a032434a8385062202f48d48e429c97399471f82af1c95374e06480bd081e076c03e86951cae399c14582071c8e39e471482af1ba5395e24680c903b601f4708d25f1c2202b2725d21f1bbd38d624784891d9510fe1d4843e9c3706d47514e11a43e383a0edc25103b5383e37887cf0efe301474d42758afa345a0edc27503b5363e8dc80ac940b0acc56d41db8302076c92a81df140a391a0edc1db1d3a391c0c086930c96190c2448d8e9bff03d46ff4a058d26192c3218a049c031df43f0878a9bff021c15c80ca9be702242274ddf815a1bb43ef86d900d2001438441db83021a4c325864303b649542f18da19c8e1e440ef41db83021a4c32586431c8e076c6c7c1df140b178c3c8c5c91a45076e0648473030201f42468e9b0752076c11dd21f1809076e3be87e10f1610fa0c0c1cd0d2a06040ed80d701b2036c6d4823b1b1d1cb605691c5028d076e0c08693039a36842ba84e700fa076c3c8872d0dce077c3a084811cf23a846d482b1082606b46f7472d8f22076c6d0818100fa28140ef84810e5a366c3bf87cf0de202b40d6809d1b531a4c6d44a059b4237cc6d081db0f223a9c6ef847903021a4c0e685710d36184c05d82cb058a3a7474d86cd2262113c6d182a51c12127c0ce8a049bbf36846ef8df38826478c7504ddf8f22060434981cd1b4215d4273807d1bbe37be05686ed0de21f7c3e786d90efe11de23b83f69bbf060434981ad0c260b2c6d4ce9d226238223c8c1db1b421e443738d9d9b52077a3c8c40f08e6076c3498181039a36842b885770aea139c03e8dd903be366c6ce81830f2202b26cec6430c96178c6ce4dd9881e11cc30982ab05960b147338e4703fe371c1fb83a30752373c74d4dc78f061ebc39a92350469076e12881da8e030c9c1c241db9b4249540ef848100fa07343808dc703021cb43bf87cf0de202b40c181ad03b51cb62408693039a15d4273872d07460ea46e791f31d7e0ff26e7c69308a702242294dc78d2a0aac8f483888e5b) (ReplayFast.packedGroup 6 0x7e410b528183860d740c8527f8cd61aba93ec0f1037a032a93dc0f1037e032a025c04b00ed1f963f287d0a4f3017c27e5277a3b6446a93ad06107ed1e863d086e280271d04009527381e603947d8527188e6103c83083fc9fa70ab41578fd2a4df1ad43545201872e06f49008382a4db021c16180caa4d703ec07f8f9ea4d30af41c15267874e1afc36d418781f6067c0d9818723ce051a932c0590061498e2d592618cfa195a92fc2ad03f609e292ec4810b860fe292dc1c10212058292cc1c306ba0b0c1bd4d9d86ba367292ad16d0ed9493688f86aca497150c26e5247898614d209ec103032104de09e8019026d491626e865122bd490e25e875aa4830b0c1c1523f897a13721f6c5fb0d210f8e1f1801d07d948f6029845b07660f9291bc54f0b0548d629f84bd09bd14ae2aa852aa45f12f4271522b87b6138a27fc67f09fd48961ea92218976138290fc3d509c948761718318a43712ec26f436f86de1aa2909c3db0b7948463b0916d0b6d483633f815309f147f61ea915ea3f716a401851f58a9e149a8f9c075087547c63da87b70e761f54269862f0d0d47be2d485a7006147ae25e8532a3bf196c35451dd86da1aa28edd23b0719476608f81a6a3a7480c38951c585ca0d5a8e1c07d00f646ee0eb81a4a3731f5434351b3896e14a28d7c2c306ba48ba004c7831cfa46f48aa8009046946ae04180e5019546a63538464a323150429c516980a602626f9cdf308a60ecc89e4e0981e638228b3c3a9082a435a8b2c1bf01e6166a0a4c4f10f8e453c0a451578076102486bc3f920c3076c03350198812104c86b4fdba0c240640cf8fda8f2304243c851458ace130c299513b838204240c8452f8a5e366289ac0b7016a184a2cec59d0d3e165a897c16702b1447619a8160a22b130c29e855d0a653b4608181b903213b2e2c881ee873306ec1cc81f29d8f16bc32b4ec3818a07aa75fc4bb09b93aee0fc8e3b234e08ca75bc1f9007238ec758c6db1d571b3c10c4ea788ea1e22751c05f038e032a750c58d03e53a760b381329d3707240ac427580be09d274bc0cf0fc700d43f14e93819e49a2747c0c909513a2e2a386a89d130e0c17891529cd3072c7344e8583ba1c8c3634e8189761d6a73cc3a507ed39be08081609a47071c02f8d229cdb0c44502471f83ba023c8e0871e9cd7123c7074e6985964512733c4210afe01b490681dc8fc71f8c0324e6585ca0d42398c7310dd1396e2a384de9caf0c043a6876b0715394e2bf81dc9c9f45343634e4b816a02cc1c04e47839e05da721c02f07cd38fe27881489c6b072c6ac4e29828e479c0c44e2583fe47b439c823304ee0c4470fc34f06f5386e90580669c23197c32c834c9c1f0b2c30a4e098b1a07c2702c05101ca0a7c04b4ddf8b6a0fa26d4cdb31b51376e1a7838706f537669058064813703a422f809a9baf03cc0f64dd388fe13a41fb478b83f61e2c13c4dc98ee20e326e3c3b7076a195a6d8c065238e36a26acc2cb0705353e0de81ea98171d543a547e78f5616023ebc0d3007e1f5a3f1c6db2382023a3f0cdb107f11f7e8df82788faf01ec8ed444f80f6113a3e7c0d123651f360408c0a8f9306bc749443f810210fa3e3c47b1a9d1f062f291568f7f06bc0a347bb835e4992362c4730d8909ee03d827a8f7301a46ac418780fa061a048c07b012109e603f8278831301f40c4418b80fa062a220c0810881023e03d808e88870204221478f8cb21e3a1c4c16b07111ec63eb87cc8f5f1f5c3df47598fae1d6238ac7e30e291ca63e787288df71f3c37d47898fbe372235dc7df0d751dce3ef87888ee31dcc3b847658ee61d923a9c7730ea51c6e3b9871a8f571eec3dc47a38f761eaa3cdc7bb0f351c663dd87188f0f1f1c3c346378fce18da3b3c7670f611e863b387a28e571ebc39547778f821e82391c7c10e451afe3f086be8e4f1f843bb46cf8fc21c9a31bc7c90c6d004e36780128d971b2c00946c78d8e004a35fc6bf00251aee35d80129b5303fc8e14adb835a2b6a6d1c08722d1368604391649b3b021c8b3430980aa0c226cdc0f32275112e044844a8137020c04d45b98cb616e2187c65f061d1136044844c88a30224228424780c2091a145c08705150a0e0438282850b021c14243618d2a0d82348c6590d21137e32e84de8a6b1a4c29a45378d2614da29cc6930a7114ce349853282b3017c0ac415f80be057a0b0c05f02c101de02e80768133020c04c40978106025a0aec05f02b9056e02f815a8b7f196c2df45bb8cb616ea2dec65b0b79139632e84e489c3197427044dd8cba1372271c65d09c50d9e34a836686c71a541b1435f8d2a0d7a6ccc0852239064e0428192832302140c84197810a065a29dc6930a750b7621e82dc8c77021c31d4d8580c244526bec0691af935e60348d789aeb01a46ba4d7180d235c26b4c0691ad135960348d649ac301a46b04d5d80d235726abc0691aad354e0348d529adb01a46b64d8180d23612691c2cb2445308e02f81bb02d6056260fc1bb00be058c8e94adb80fa03f40cd81868e8b15fc2108c1e8dbb117c25542d58dba1f3c3a282d494c703648fa479180be06ec0b481588f1f19dc348478b8e621cf23bfc5710ae6130c29c473581e612aa16ec0ad05ba1cd23bdc6051a451d063b3878e8e6b09a40568695057a0e541c081cb00d2)) (q (ReplayFast.packedGroup 6 0x4c8e2c6931f9e1a102c78552d580ba3c3c02f8ef90bc2391c77e8f0d081613bc785858d11e1391e02e805f1c8d178620080c3016201742bb84950bc24b542578f0aa5ab15dc24a880d263e144c96a8823068a4c5a98fc4950bc24c7a990c4071ef94c7e20080c30162017498ec4af1f194b56289850d0a0e208c47488fb025e4bbc439867f1122161496a9178a63716942dc47cf807e1f3a98cc6510c8a13ea98bc84303ae22e298ac3f1046917862f085e5092a104c982930ea62709ac86c5311846a0c446ac530f8826178424a8401101a030c0588061095e431413290ad007207e413590d901b20abc4118065068a0cd436c8d5923da08d2986c6050d594c2e33d92eea6130cfc09d45e18826105424a8401018602c425791088bbb178432285dca60f151c90d5305a2c21a22981c4012599377e01180151bbd4c0600583fea45712ec2a3922aa5ff198c35652fd872e07ca7a3c60104d609942e08f651e8e4b260fc92c8a5f706cc94452f9817e007c0c952f5818202fc1c983829dd73bac776819f1e513bae0d0819b1dd5435e3a785b6a08f004400290d6901b4bd4823880d25d201742078f92901b411c24892f90696203297ad04709220d2c97c92f50cee4bca97cc05d0bfe10e272bc2e31cad455e1d29156a5ef19dc97748c39186140428688c09187230c28188f09ab302fc2e490e91ab2442a823d2e9208d4bd640c92f3101a4bbc2868810a5cf030c05f805f0ae64b9c2b852f3903220342838814a5df017c1085047868e411c06080bf066e0e0c8765047a5de017c979904706964bc4209880d1032140440880c3016201742ff8437079e12b2979c4ef25dd4bc602f805d1f2613bc79252ef80be13f4976c34b10294bae02f84fd018602c42579107208e104c27788c0a5d3030c05f805f0ae615c433b92e7898613ea972c01f002a04d2971c6130bc14b8635887e78fce1fb296fd18725bb0e2c96dc7710fdd4b663a68302a5af0b3c13852d5a2da1eda969c81d101a0fcc40a52d18b4a177a967c5fb07d14b3606180b1095d4b2e36f8781081e11da964c2af0e111af635e8234a58f194432a8212a58b0db41b052c3874a10141fb52c183f2386e15b82348f270fe40558234892f125c70d8792808f011c07180768ef31de43c64701858e1c0295fc0b7016a185a95ec45b0766112a95dc52103154ae60db8796a56f02c405783b300ae00c20b1c16302b54ace02b843907cd451628e834f02fe46c479844478a82111c8a24e29836603fc0cd8e28a5630f8402a85bca55f165493c9126a55703cc2cc5175a2ea1d8a4b8c971129a047c4e652a980be01740f3817690071fec408811f10054a9602f815b004a032a8bac7a30a4906968ba81a4a5371a541b486a8a533199434151678976454633f8656a28f1adc8a848458c5e18c44225059897a163429a8ed1246941360de926c9fff198c3414f2d8b4a3cb21ecc67f09e90f1e1e383d900611bd600c86f49fb7020c0438229054d3f1e1ea84369e5b17c48af48df817a02bc0448083255522fe24f859e916317dc21b48a386061d4c3ee868690f719ec27d48618a86486a428c7d30e9a48c241ac4b709a5204e04480850a7e20d2402c7fd100a047c409484589a60c0c420c7530f390a960418087054920d625e85389057020c04382a6863720ac18d48338a92149218dc31b004a02e40ac80bb06f620cc1a5884484430dcc110483382d622c2415c0b9004a056418d834910ba0dc40418087106911ee23c916686370c6c23d88330d4e020c0438835105520ce05c80bb070a20ca41ac2d9054920ce01280b902b2059c0128c23108111ee18d88a308f620cc43d422184420a9a419c6a70106021c42882a5054e0b3c10a838b0ed61d34918822110c111ee18d86a7114604fc041808705ce19a423d883506321d643b6838b059e0a94415447b817202ec1bd88a3004a05640b080af011220cc23d911503e222c60b388418106021441dc841253511ee954847a906719a4173813f255d0c6e05c802502c24a9405d92a9063620ec23d8385106522b633492b0906702e40128161254a486c0ac8083106621040f388df110f406c0cf8fdc90834a647ff819f1f8d20ce041808520c63fcc7de88df0342079c826447b914620ec443866905ce04fc05d80b901060dec458918106324a641a9875f0ead0c6e05c802502c24aa490d88a30176020c04292b306f60c6c419817f1fe63ef40d08c2320990c6e95b813f108205fc33482e70112020c03c8087010a3f6c1a98ff320b23ef43b08763007a06843ac87a32302413418d88ad228e0acc25b85111e5a149445f80cf00ce11ec2ac8746a56f19a4173813f25614ad68b887eaa5374a6c82652b3817200941a28158a5630c6434386d50fb94abe0bf835322e21d821b7c65f06dd4ab682881a11f854aae2578468a553009405c912ea54f153c29252a581120214951c4c30a714a8601a8067253f493c13d4c0b8cd20b9c1818c0b0631237e46f850f1205460633482e723014a763d887eaa5373fcc0d08fbca533066c0ce8faaa52f067c7e6529582a6084625d84fa841f083c1088656a5271e9c3da8582a52301fc1568796a51f15cc05984aca51b11e41d483ff1c033804221528b83f21aea360c47d0d814a2607f872ca50f020423d8788a50b034c06e8eeca507) (ReplayFast.packedGroup 6 0xc5414184131e6e01843e790b720fe099406b8eb721491f3e18a828308263cdc2f0806101b21f3c83b8265035e428401c80650dbe1c8c0ee81e1070e42ec6ec836d06b61ffc82b819d1fa9376606080bf00c204f41bd9057062236c23e7c28308261f3c22a845f1ec637640408fe29ec70abc20984551bb23f347f1826508f21f247e84dd981b200d40488dd90dd13d6e200840908263d7c1448f5a9ebf377c7574f5b80d21aa20ccc2b303313d4633f92949e93142c28188e89aeb4a7c71d42898512162e207841508261fe42c5931322111fe6886826b21b50a2620080c30162018402f80d9081e102420a841305121fdc87c9107209244341328593095642bc84d845f007206bc3f98fe68fef1adc06080bf00be163c2c59095208a1eec188838321d10a26863858b21890a0e2e58315050601743e08d75051210047a88d7b1f1a3e5420184731efe3cac1328f4d1e92018402e8f5903f23e5402f8f23018202fc35b86b50b1e09ac7a08f69035e037c1578f7307060c44119920f22aa1fdc3fc862322413d4602e87c11aea0a24200840b080a3df47a886b70d6a3d6c06080bf00ba0cd41c18f709eb720944118f538fca37f27a8cf2b00ba35dc7a4c59f0d523cde0b8801f002a0c2c0994f2b8046005426d8ef38a8a0f92141c401018602c414184aa8f9f10043e7474380ba0c362028f828507172c18a8d750b1a162414480c1017e018402f805d003e0054141830d0de61d0c7918f591e823d347bf81af008a101c7ca826b1ed20374896830b0fe63bdc3ff8133228e0db419a837b1ee51fce15781f90fe51ffe0588015012d1fce227809107e21ba490782348e870c542e58d7505061bcc1448589018202fc02e801f002a1014896830b0e86451c1b68133066a0dec7b7474380ba1ffc19a92f51edd1bce02e8d7b072710146b7430d80ba09941868d8306b310446bd430d851244b43f98265061a030405f805d003e0054010813b0266492c19a865122be08b41b6837b06b210142088f8286b301747b942838b960c546ba858d0512178420080bf003e0054010845508be377c1c9912d06160a0c1ac825d0e863bcc09d83db045a0db409e86f29de7007c00a81328de7017494280c1017e0cd41bd86f31ee50d662f083150b9635d422a845f0802377c1c98283051244b4185858d003e005477983590266030405f805d066a0dec7b9805d1e2f10447bb474380ba1d0a1acc0c101620db416f83589de70e4c030805d25ad1bce030805f00ba10447938f5b1e8a3e2c79a84ef055e06bc040847925110a0e2c6858b0b124a6c37987f305050a2606180bf00be0a223f9c30d003e00541a281328de70174379912d07361d0e7b584111ed10e4e2008ddf08be11542e583151aea16342c585890bc201741328f2b25360a0c379912d07260e6c7b146f380ba0b746b44283870e0b3c141837105510a0e02e92850182017c01082830fe63bcc7a887431e2e3cdc7a481af0de63d4a3a1c03f0e8602427a9c1af03c13d46030805d055e0ab47a84ef380ba4a14030805f1dda3bcc7748fd3035e11e48d64f2b862a17942008ddf08aa172c6ba801f002a3e04896830b249a0db4427c133109a0d2c19a885b109e3c663348eefa3ee45e21acc06100be01747a98f691e723c647b38eef035e13bc040847901a23d8c1ad83591e563d7c1599288a49b0c542008ddf0b9635d422a8f81225a0c2c05f813d0186493426c83db232215d498592f70c01493600f801502753e0606080bf0d2a0e040564ddf8046005432e865b07d135d620080c3016201747c9927925e2102c20884051f1e3e647c082651bbe35d4350826b0956409e22f82a910a9377e011801508ba136c1f24d75a5e249e42cc886782e220522f5c01f002a197c32e813885bb030c02e80231b9e0b746ba45cb8bc2100406180bf1bbe17ac20784150826172c489930b0ae64baa2e5c40100c2172c96690c48bd7377c2f0880d12320174813924d122617ac4338f94a49b203448c8401018602c402e930b11e2142c7ca84af0f81409e6ef85e1018602fc030805d0bca219c7c98f590b96244c98585728b97203448c85cb0b921a0c3e8924d1235377e2f0880d1232100406180b100ba238428890271bbe3dfc201931c9bbf1784406891911c2144402e902708020ef496687c11bbd409e2f0880d123223842888409082a23846efcddf0d11222605f80b102e207b2433c5e1101a246418a850b103223c409792ef10ce246c33f8dfd11123c3e3e98f098e9a45e26efc7d307571cec26b4315862a10542099029062a10041d592cd0fc7104c20790228757100418a84090826103c1d590272046030c05f805f00ba163480f817725a61f8c91a85748fc7008c00a85f307d11f3e06180b109550eb60ce87e28757409c430855d2046017402f8023002a163480f900502ee0f9422f92f91f663fdc0ce87fa862b178402e8f0f07560c541d68401259a4c7a1d6c05f00ba4c8c0bb431580ba0eb42058411080a3c2c7888f07062a206402e8401004600542ae8861264615bc6ef83e51dfa3c2477f845f25f2020423c8ee70f9e3bea1d6c05d1e190eae96a805d00be3be49928f0c862b01740308f01055e09ac78142038406080431b43138b920adc8aa8e7d07fe003c1d683ab24120c5418986830c6e1f42992c4ef1029)))) (q (q (q (ReplayFast.packedGroup 6 0x101c1358f948fc7018402e8f59055e3da41358f95066e17b4411455b850601742ad830b1f1a100c2398f7f1bbe376475b88890fc63dca444c0fb00ba46dc03d80811dee3e2422d88888fc7100402e855b1f1a100c7bf8ef30de606cc79987e31ae1376602e8dd9018202fc18883831ee5377e030805d1eb20abc6ef4eb780ba3ada779c0bf016237640f84eb781c2377e1358f689bb301741cb8f728ab70a0c20080c30162156c25747678722161c3d5876e8ab703ec05f80b100ba007c00a85770b1a49e47c981b708fe13c46a987070ece20dc2ad851d03263ccc0cf85211dee3e2422c80989afb191c32a832a9ae301747c687c1061635ec6be86a904d61a3c2c78f6924f23e4c27888fb11fa188c1bf46dd818602c436e472b8e5608626a9c1b7118713c40a347d78046005422a856f246a0f92394c1f9055e1f5c04783870dd21ca4907928304660bf4188834c911302c400a80988e8f298c157874686b7030405f835b06f5219e0d080d1011d213e93c88fa8fe7017c91a88dd09fa15242ae880d0e1b238428988e88df7048c37d870c8fc702fc00f835b03211bce01180150a863bca2f0d15f0b2f194427145898a8e12ec27143af80c219ec2ef43ad881a4c8219ec5a522bd0c4e0fc823285bb181493f428385ba0a0c2a492790802008c00f8015062615142a183e5067a0eb409d833f02690e6e3338686867b007c00a833d027604d41a18f4911ba144447d433d80ba104c2028f0686270c4c16e82830a9249e420080c30162017c02e84a908ba151c19e83ad25e60e6c0bb834903e90eb602e8f0d0812407a19ec2dd08020c4c06180b10952151c22e84910506152493c805f00ba007c00a92e502760d0c19e839b075a13c4791840920810eb647888dd106e23ec45791f103ae161a1cdc40111863d2446e431581ae0eb2189c2dd05060c542a48313111249e4200805d0736230c209840b09d2101446e84db1ef90e6e185854924f2018402f839b081e431482285e126250c4e00f80150b3a150c1d742dd8506152493c806100be017416e8313062a1bcc23f830b0b123da47c68f231eb2038415784f10fea099495c8f4d237a07e411983111ee6165c2f585948b2f02fc058839b02e24bf22c4c54924f2100402e840b09d2165c97988f102e216222cbd27910ce165a379c54924f2018402f8413081e431482285e121b10c4e16e82830a92100406180b100be0c4c0349303081210542098f5f0de61f8c7f790392082412c42780d904ca164481a84ab206200e422f81b10fe63eea3f1c40105060b7418993030812105420986f30a9249e43f185e121b91f8e141840105ba0c4c9818409082a104c379854924f21f8c2f090168fc713c4200854924f2030c058884f0956354c3a1c5e120311bce2a49279018602c4030805f201e40dc86090c9109e13c46a984aa8bd7030405f86b70705178623f81b709e21fd42c9c0d9055e1e2439686d9239d0c4e98187e305ba0a0c2a4805f00ba213c2c98f691e4611fc0db84f10bc249e402e8d7b1afa17943fa80611eb2017c79186a9073a1a3c45788fb11fa0b4c18991208bc30a0c02e85931af635f42a487e3109e1aa435a85e08b270a0c2a487e3109e0b7493c840100ba164c3798ddf0822360435486b50bd51bce20887428b2702c420080c309561524427927900c2017c02e847f09d210143fa8d530de63d946b8868f0d6e164c47d88af1e76144416988dd04ca492c78e8f55035e3d1c6bac6510b7935c602e8d710d51354e1329026909f1a8479b85988fc70b74141854924f2100406180b100c2017c02e8d531e06354477c8f011e1a11fc0db84f1055e10442028f111e0e11c445784ab08be0b4c773844f04ca00fc77f4471818602c4257839d8d6e1aa41ce859885bb017416e84711e1a10441358f1088e30b7420a841304d640a218ac7e300ba4c7a16ec28305ba11c418a45898af63cfa238c6a10a92100406180b11e6e11c216ec2dd06290c2e02e830a85bb0a0c16e8401018602c413584af0956097435a85930bc2172c20a841308be427485885891fd11786141854924f2017c02e85eb1e463e5427885e08bd70a0c02f805d09d2104447d88fd1e4e37f499287d3067e0cd43a6886522f2220a2f0c5ed11f5162606b8d7485bb152420080c301620b742f58ddf02e21bcc2cc84af0b11172e2048415082643ea2c4c40f0812104c87a42dd85ba1aa2144c41305110e6e2a4927900be01747a08f8d1e4615f427888f0862b0174135830b8616102c20884131f210c2e144805d0f823e52144c40f082a4422141c4010bc20c542e58283081e10242098589061610042078409082616247af8415051201a43548f37018202fc058805f0736097413590b1213a412c01c80d7035e019436f872303ba0b7c1b6829d027a3fa40ce906a8fff09ac87d45899e5643e42c490f486170a0c18a85cb05123d6c1858f370b3d0c2e18a85cb05063d6c209840900c2017c79b830b211a410486090190f760c4497a90e28f9f07fc384430b862a172c14184131eb63cdc20a806100be0c2c84e90c9209643743dd831125ea43ba185c3150b960a0c2098f5b1e6e1054030805f003e00543e79031207240dc1858265055e40d4427805f0826018481b81f901ae02fc1b6813d205a01f40d68e3b0db247b498a87888f9f) (ReplayFast.packedGroup 6 0x23c2101c81900be1404287881510464ba427e41878b92386a034c05f08020a0c03482390826103c82292cd00be018403482830472104c81b840100ba355c20790450812410420a904b04d640e436e8fbb019e377401b81150de6061c824858d040644b40bb903104ca068481a836f0fc640ec394833706b5061e200805f0472104c204904100ba103c82286dd1f7604540c38177111240c20c3c4010472104c02f840920821bcc6ee805d1aae15241ce80bf016207ac02f80610472104c81b8415209610248208265206a07e42a492790802103c822826b20720abc36e8fbb019e04543eb9043075211e4040803714c61b643c48187036a48d497c902c8473017c02e8d57022a100405f80b11aaa3c8c20584051e423c743eb86dd1e3e3ba498186f3047249e42388f2509d217ac47d86b50b320d2c0f545eb80be017479180bf003e14443f988ef0a42064c789423980be017408a858d02ee222478a4187a3da08d42e083f304721fd435d833f0236061a2d1c54709c5134625b84d08b171e94356456d8da21a22279c51d0ad90fc6298819287df06bc06e872c86d709dc39f929086170c4492c42df818202c41a282de85d3196c8a3423991ba0fcc471418790ca0fcc43640698506045403081870826103c1f880690616431411c92a904d6436406c8a63055e1b648f68265215a3aec0fc9310847310041f88187081e104c204806921ea1bcc03090c506160a0c38691070406167c9898061218a036453182af0db247b413290ad21d23aec0fc83972621080e20784130fee162a034c3f10506061c2048037082603ec08a806100be017427981770fe21c342f58069102a21842ae8811104a205c25b84d10f2a45cc291852508f20ea40d981470dfe1c1c38586bf0f0a0ffc33585a3040618dc83b82e915b501a6141818700ba045402f84f302ee1fc420a8409082601841f7806921821ffc846901901ae06bc3a3406987de0fcc1f8828301f6061c02e811500be13cc0bb870d0bd61fc4200841308123d7c20a806900c21b74896836b1f9a427483b80cf04d641fc53182af0db247b43c4814304710dae02e811500be05dc3f192f9246a1fe4404836b10051fe605f801f069e06423f1c05d022a017c0bb87fb0e8706840cd8fc286df017408a805f02ee02fc00f836f2536064440487fb100648d440b817f255917ae200841308120a0c08a90f90fae1b742f5470d8a9213c493c881489e70fc42008187050603ec08a858d24f21c343eb86dd09e6205427885ea8e1b0fc42c69279030e1054204841300c2430487c87ff0e8513ce141811507e24aa42c69279039e10040c38413082a03ec3eb86dd0bd613c427988af23b61a222f5c415050600dc2098061221a431c7f391010ff201ec1d48a630db24a2c13290ae89e713c43f143f187e213cc2a484f124f2163e3f1881489e70fc4279930f030d13ce48c84f310190fc620080c3016212bc1f844f38a9213c493c88f087e30a0c0c38415081e102420981150802017c18590f507e213f42a4855b260a13cc40c455b80be13f406180bf0bd513ce03090c5004600541f48345066a17cc6ac891287e3061c2078413081243d418584150506045420080c3017e008c00a83f107e613c427991070d0615b43ed92350f560fa42c085f312250fc61418187082a103c209811500be017447888150d1205dc3ed81cf0f56161a0c3c283022a01742ad840b080a13bc1f88f7d030e1c3447885130b1d1c3620080c3017e017c011801509fa1c341f285eba46a15c22c7c4010fc64bca0c3c55b080a102c02e83f11efa0c2c14184ef022a10040c3858f25da008c00a8861259d163e379805d1af235dc08a80bf00be208c47d817709fa21842ae858f108623a448486a9228a047c452836b10e5061e200855b080a102c02e83f11efa1bcc141841109de045402f85110fe6061c27e88610a923d4c4754187822a030c05f80b100be017400f8015102a2374477817709be20dc0c991451e62227c0c38ef5257a025c04c8f8706da1484895858f1f1d0fc6141855b082213bc08a83f1039e17ac403858d255249e4457834b11f60e343b687d51bfa23f2403c401018602c4254870d11e2144c3f1c34b11f51c3602f84fd260e1524406870d0a1a144448c45eb80be205427e85490b1a201a1f8c4ef080a03ec08a840100be01740bb881509fa1524403855d0fc63cec0d781470dfe1c1c8e691c10f0a1c841f885ea8fc71b7497c87e2900f2064406851310451f8e02e8eeb0ff517ae202840101860304030805d1eaa17ac40e85c90c2a3e122f5c0c3016201742e083ff0956001c1d488671ef6116477843f180be13f42028401017e018402e8023002a028c1f8881d261619ec40884fb0a1a144432881dd1046177c0cd85ef0a5e0fa4797455b850603ec08a840100be01742ad8f4102ee06bc2f5847307de11e47c681471f121bfc3eb91c11efe010c407886708b23bda2f5c05d0506045402f855b02ee1fc47a084010fc60c447b985eb100e3e542038f7f0dba3bdc444c1a10ff517ae02e8283022a017c0bb84011f1a100c24a8f7f10321bcc2f5859e900f06bc030805d1eb2030c058826b1ed20abc06e86e70e4612bc06080bf0aee07841c383828fc71fc40d7805d01f6100440387e3236e037c06880dd1f1a3bdc7b486dd1efe)) (q (ReplayFast.packedGroup 6 0x45cc8c453218ee61b921b5c2ad06d5464e3349192a63f14144eb52f7a5ee1d2a98ed18722fa465292ac38d24aa0c0a250c49909414c562ff878ea627152c2c15311816e15ca987d1230d0d4c3606384a8a61717e43c75305821a0572981c0f303e64bf606384aca5f3131432b52f7a2e61492920c24b0bbd0d868a9924106c14bd6245844ca5e7447c97f52f1847e177a8c1c669230613428b0d1610d0d0f9600d802f07c9498632d85a524c14a9e25b92a6a5db089c2df52eb879616f2780c50f0a2226aa1b7c66f06dd324e5e1850d173930a61718669062d307e60f84f6967330a46204b3396662d045b5850d16a92cce59c8c930a262cca59ccb390a222d42614c5131851340e5d285111731322e4f789b30a1a274a63ecc8b18fa3c049754cc785f20d7a645ccc71a06322a663ccc719be142c6354d038a0a144463b4c8b9916140c68152eb999a141c6384bcd8cc619a43328bcca5d316a410e85bca5cb177c2ec82410c254b762f68b3ea5af17b459c436386c20d8c04382f8a10b021404383628af315e4875857f211115e62bd8579210915f684390e90afa43b217cc2f705f200c2824d04908d54b561d9844ca31f463c29247e78aa214243f392fea5a7191c34852cfa5ba1aba966c5e524894b2e08a88a2a57b0f5479646dd8d2a00c417b86dca47f14fc91f52bb8766114295cc4bb1e214ab62f68c90a553415c183529f83ae160a94bc5090a2631ea80cc54f20314a5612985dca52319f42d68656a51f15542a78d02a513454c1b082c305093bd60eb8ef4a50b155467f5283a30a1a1a93fc3b324fb015c1f352718b5208742dc526f8cf6195a926c0dd259148e629f84bd00b2015427151fba2c23ffa8c9c2e30f96464a8f3c1d71e4147762878bbea39f18e431e85d89d13064c7448362a38b16fc2dc83df23f546e633e9106a35f03ec1f750c7a18e446a8d6c1e70b3146561718300a2cf14142878cfe86eb0da4178837506c1451e2879145823e3cba897c50f1e5d44862428594a20f090c2ef4f2f908a3cba880c3bb0b5d43e608f918f09a9341e69785011a0d37266e487eea1b708941504e8983263a22680c5051a01431e1719238a16f151c22a848509ba12fc25e8452a1631a548ee43d987b213f2857c485095d428605b8452970b16dc18182e31709426e0eb89e8a0ef19ec2f14ee586e23b9282cc61d0715415e8ca8688a093114c242846ca08f031c1c150458c5e1ac2813c1d712a1077e04484dd09be0ecc0ef50198aa233d27f3c7611fc7198c8dc4fdb820604ca768ced10b313f4e24a85869f87144c2858d00919701a44654f9380d2229a462c06911893e3e27181151b41128625080ca9f0f1964937428d851a1a1a7c0c15309f93dee33786ae9ed70eec2294f678cf613d27b2d17b1cc93d8e2db91951bf93c762f38f1d1bf337e43f54f5f8bce4a627adc5ed0d053d561e88f2c9e9318142f391209e8f070479bc10903253cce8b18b3e9e6317943444f2f8d0e35563e9874d0e763552795c0f3095d3c9e91c86889e4b189c1c54f218e9e45e278fc5fb1bbd0cf62f7833c9e2b1e6c78a4da385b2368a78ec66b26193c5628684d29e2319dc27a4f0f8c0a33aa783c11f12a93c06284851318d11d1e26386568e7f1d1c39f4eff823e250a77cc11f22f249541c84ef5872248ec3424ef38c721aa2778c7db0fba1eac3b88eeb8b0e18a41c84ee98fca1a1a772c2d905513b6e24f85949d6f0f442de4e678be616e270dcf0f223538561ef8e09845616f26fcc7d51bf937d60dc80ca9bdf45b48bc4ded823e252a6f5c2250b79377e11285be9bb308942dc4da3844a0aa26d0c1d7034536562fb85dc9af301d40bb4d71816a02cc145802b032131f6286850f0a0231f26acc509138d355e16d82a89a9335242bc857f1c2935568c784d29a93384c2be8ed2992714342878b40991f143c4bb449781b6125a38fc0d10e3d2cee06d8e668e8b036c3a24a6781b64b2a531c487251d246606d9270829306dc0a448038ca6200a1ccc0f10731024601f8090875b10541d64913836a4aea478c54320b1238e32e916691c312046ca48a5857a49f2295c4b90a55227e23c843e8bd707142f543f1838a0fc22adc8610ab5219e01e886682c706ec0b14701838e1c02444c1bf1c1109ee067827a901f01f40408df500fe37b49288deb1db637e43258643101d221e1b98fda8a5f0714297481d8b921af240cc07d00fe471240bc48f058a032a407c5c90bc624aa404c07d010212cc25e852912010f661ec8c1e900f37bc000800b24e9200e1b0836706da368a3ffc101003200b41f4930707cd1fe682382368fef036435e47f5874a0fea3f9c48d058a184235ed0470d791fc624787e3839615c23ebc88720c51d0e3a1929720a11f062a184de8ce319c4333866d1a911ebe2f485ed1a791e9664e8605192d1d1e14487c08e7f0a247c8840b1f291ca659d8c6d023e299a0b2cc930bce323a09ac0490202059409a470d897a14d2379c1c502791b7632b8dc70da316b401846bf8cc63b9435646bb870a0e0c1b491528c6703bc21780768c1f08346d0460d864246ba2f5c48b0a6215c22e6c101063a44ba238c205048d0e7630680c90c1d0dbe30286af0fd61d643d783170c6617321add1e703150a0e0f6914703d508e611c88e10a12237211cc50f0a0a) (ReplayFast.packedGroup 6 0x1a1425885848407245419881f500be01742c782030aa21404406882311d2232c0bb9235039e242402e92330fda1eac89f849108660f3c46c42038b1e07d447d880d11de48d446e834b0405163e19881f50b1e245402f805d0aa220344118177039e160c3d9911f24650cc60fa805f00ba20940bb81cf06620d2c49c433180d2233447e891500ba14241cd87d30fb61cec3d5858311de48d442f88ea83eb007c00a81f510ea04cc47e87fb022a2454423834b1272199c451839b05c61f744498771066245fc45d47fb922a142449c84e9101907d600f8015027624540fa88ef101a1fec43288fb1022220c08a9199105b3c243f4481180d2230402e91991ea61fb42f288150f5610e41988491106e22bc0eb85848ff707d447787fb101a24c23fdc811122907d60fa87fb097a2454408880d11961d6c46c48118a123ba23fdc4bd273907d648a8551097a01a4467938c8187030c9d18677101a245402f805d03ea1fec0bb938e8ff7030c00f8015069604ca061c7fb2746245406185090a1e144c40888af1156229c74088a8902324543fd80c30a124e6c9d181f5122a1fec06185130a1e007c00a867f105a04cc2ad8810905b49e42a4805f00ba007c00a81770276213c416887d1d0221fa427c8cd1d02236a416c06100ba461c96f8f530fde0b3c2f2877104e220b410a931c81874e8c48a93170185202e8be85b6818721cc9d1880b0ff6210c0fa884f11f6245406180bf00be4e2c2b984ef2065213e33f88911e424e2408f88e88ff74e8c3fd884f101a24e448a880b27221fb43d5929f1085213e9d187fb018202fc03085491172213c33c86750cee0e0c47a90bb0d1a171c87748b98ff62454273938b06962454273938e9017245445c880d0cee391a3fdd3a30ff6202c2a4891524f2391e45785511175217e8ad93930b0d1fee778891503ae1fec48a880b10be198477881d723360b8c45181151c8d4e9e02f805d02ed466e48a854923361544423519ba3364b2e02f84fd1105466e33f88369de3198448a8ef10d0d21e63ed87ab10c718a42c3485f9016217c43a482da2fe20b242fc549122a017c2a884fd10c9202e40583350cc21a1c3e8911f10c621d48c3885e90c7218c48a86610d0e1f6c3d5929f10164e8c02f805d03ea20bc0bb82e32595218e40593a30cc2017c02e886310f20b8c0fa919b1145202e48a93a30cc2202c34387db0f564a7c3fd53a5890207e43f053a3868a207a9d0c75f27314e7e08f9178a73b01a446788c0a73701a446086470472233e3ad88cea7330b941a95397879e233a9cac837023e045491a88dca7270ef42488432a7231984358490b881243da477c915121615442a788eea71f20942a88814a71b23042a888cca71724e42a888faa71319dc4658e8111b14e1e2a384dca70b04ec0bb52838a1e4a0a9c1c003028d4e0602f84faa6ff07d40bb4dcd80724a2c6e6537d8bee177a9bdc53f0d514de617383169b470dc46d153778a8a3b6a533c47314cd4c9e2fb93268123034c04846f98a7a1be20b1c10102c538961598e248fc317243f08186a6eb06bc99947c38e661b7c3e1527594ce103c8a687bf001e000c93a52fb80fa4bea9b9c5430b3d4dc60248076a6df457c93883c6a6db047c2db536b86e61aa29b4c0f3244545be8b785b6a6cf476c3425365857e49ea3f2c7e51ffd4d8e041808908d54d8604280890a714d7e2e58f7f080e3e529aec15509f510fe290843ea6b74c3c17753598c8e192408951b98b4a46e29abc5a7079a457a9aac25106554d4e2d4821d047a084a9a8c5d70cad30b62a48598972f2e5c61652f9897a1304892528f8b52087c2dc413980ae04e248dd28f12363462686c67f25f119c63388d0c8df3157492341238df2048a9a7c55d0b314d361e684bf09c54d2e31886b0a6930214043915297d302245f45347890e15ca9a2c6470bbd454626191508eff1dfc29b530d81664c320e0c1c1021205625f4c3b300612f9e5f38be90a222fea5f3c50f17cd4cce07d8146a1bb0b0c1454dcf9b9e02b2681c3b908952e5e6818513172d1d3e3a78300a19302cc999451f8ebe1f2c28f8352a09742747ca90dd20961eec864521d8cde48729a1c4f125f54d0697a8538973b03fc1f74b99810211f48d74b97972e2e642878b9ca67f19f4987865697cf144c5f34747821a195a177c67f0e8d0bb617682ef00614c3e179930e8137014c04d4ae9958e2ba42868ad8a61f0bd401849ab934a143c4d54cfb8cc64c3a2c5c6630b15246e2a88cfa9217246c485854b11f9324e1e38c338cfe131c17a8656985b324c5d54b39967230cc623850d18ad2ce659c85110a1e30b299ec15709fd4bfe628854f18ad041608281070cad07ce05b80c703e537e60df857297070b941718b829a1b19946864df39bf24bfa011c015004601741f584369367274428289dc92b726cc4e94445a28637cc222914892b3256c2888958938f14444e3533ba67614442828c7aa67731bc2858cca85ff0bfc26a49b39366140c4ef4e9b89f63a6c27a53398c8e137299bc0b501660e0a99ac549230d4b6e96d86aea66702dc2ba53318946126c065532f8a122762996c50919914cae33d86570da316ac36852f18b5a4bc2994c3c909c52c865918e8116413ba63318ee89fc748cc7f187eaa64f19f412185ab0bbd4c9603a8436a647))) (q (q (ReplayFast.packedGroup 6 0x2ac23f8481002208d41df8ecf0ba239421dfc65d0cb60f8c22a8d9b1d810e8e04783bf0746357c32d865916ae360c30085c104b209ac6b18d67055e07e411a87370f0a35bc79b87f487470efc6af808f0cb619645ab8d830c02170412c826b1ac6359c15781f9046a1cbc39b91c10f0a02446a6805307450efe5ab82651b050e8e32d865d074610142058d6f1aee117c1f143a38cb619743fa83fb1ade0e8c1f4404396ae196c32c865d000a00dc01e80430082360c6b78d4d1abe18041f1923d049e09842e0845f1ae6358c6b38d7708f20abc20586ed07f9023e03a808f1b4a09941df80370082357a1dfc075151204540bb83352762023c6d2825904ca09ac1df84330cb6197402984011b8a0fac6ad85170afe33246bb451780ea2a2408a8177066a4ec40478da504b2099413583bf086610046e286a30d3a167c32d8cb2877f100407484290a2e010c1df45179ade382c7248e7b01ae0abc40e8eb51a463a521dfc4cf01d20e9428b8459077e38343ba806b23ca208c6b945178a2e01ac6b18d5f03f21f846c38d231ad5145e36c86df23ca1ddc961851708de15dc2564e0d8db21b6c8f287270f66208c7564cc980d61b648f28cc89b8b356c22d84971ace35dc6b993950afe11cc6e24497806e01ac36c91e510463ae42bf8473092d356e029865b0cba356c01b806b0db247944118cc91c1a4ebe22d83ea9b4b01d46c8c43708724ebc59dc45f22d1023e2008b5700ea2a246c8803700d61b6c8e086d923ca2cec0478da5034237964118e0c811f00dc6d280cf011d36962008d939046369a6c8c6a50cb6360c6ad8d4d04ca09ac0d082a914112cee544811500ea0cd40bb86390c7e2cec92d881109e92cee544819f080200dc03586db16ae47046c893bb099e3a5c6d78da51b2610a40d68b3b1b5536466f288671b214eee32d865d14fd332641183a307660fdc2398eb89513196c32e93bb151233229ddc6390c7e05ac27d4a898cb62a22638c6a30d3a078e0f185650b3129ae32c865d0cbe31c45a0811f14d54e06351869d03c64d9e0e585989e6f1014209826f1add34f679b836099c719a49b34ae98cb219745744b5796ae2dc469e85ed19c534f632d865d0cbe14443944ce38cb619746364b5796ae17946718d3d276a4e029dcc65b0cb2197467352af8ac64aba9dac65b0bce27ca9c0c65b0cb227da69ed3810cb618f431c865d0c7e17642ef84fb09ea090c16481c9091e05649d88019005a032c0398439086e12841f54ce38bca18f431c93b519c609042ef4ce3a772338c32c865b1a79338e32d865f19c62db408f8a9ca773179c5b853b785422baa9dacb57276a2dc2671c65b0cba179c67153b58bca01d49c086390c7e13ec27a843902a605449d89127068a152432d865d276a4edc5d38c4311b633a29dbc65b0cbe143c08f8b66a76b196c32e8a7f0a1e2a5a9d9c6390c7e13d4243843896e3196c32c865d0cbe339c5b8811f15414ec632086a527614e0631c863f27014ec69a4831a96af196c9d88a898cbe2d5c08f8a88a763196c32e8cc8a75f03a407184388a5b19f419543b9877214b422953ad8de614ca9d5c28106c93d2e2098f4a9c87006c72153a981b238ea9d0c9e90b4a17cc6ec895ea73b045490d539b8a8e0f6c26e535ba6b600c29b2c48f26c94e5e13880750699340e2618d02a72b036406e80e11e7d1b9e15686e6a72719fc9c8c15309f54dee32e869326f51de61d384410ef20f029c7cdcf076602b29c6c4bb2436137402b8e9ca71712ec90651838a1e460a9c4c8610a864cce02b84dc9d573aac397531d8206041c29a5317810e0b149b4481d89022072955c0cf00cd413e2a384e49f934aac2ca419f833e37940d08d90833f067c0cd8d929f7f3efc0cf819b1f913efe7df81a1209d40067d98ff7033a40127facff5033a40023f0c481074a10143f052b583fe12043f04ff9a00e3edc0ce8ff8a0a706840cf90528e6300fc3988090a53b00ac09951d181fe051a8cdc105026545262098415205144fe28e81929e273c4c209902c9d3b040474e5121875211e41fc50bb8166031c2555033821a05827f1c48525a93bc600c8ef09e1307140c84ef1805a0f9a733c02f005a0bec6e34e5388aa12aa723c3a908f2110271fc6b50b3d15f606f8e528af315e42be49a18b4a17bc2dc493180120fe4484c00b11fb004438448fb934227c40eb895491eb169473348ef82ce0576080815c82bf071c0af48eb8abe448429946d3a2b61b4c1cd48e980b208b246ec6b50f1d236e31392de91b314247f143bb8ca214d429c83bb25e9233e94e86b0919b195432484f89197151c23648c1898e13ea45dd14909e922e635a86908fef0abc3fb48af8cde4ad48c348ab8372021407991d0914f06e40c8801f23551b1e1d380450d8d21f60db84ed266521d623f92c2909f11cc27792c28b3703bc02e81cb0b35209604382c10195208e23c83a907ed205607e81ad0311204608483f08ff706dc71f47b3874a101426783be8e1b03a4242845901320074225458fa7421daa258c53f0e190cc606c80668473017c2789030840701846ca41f5922a0cc41018239231a1f4488f923304060cc411c81f510ca3ba4477923511ba4e5479742398662080c331891500d207d402f805d0a1208e44609235102a23bc0bb81cf272e10dc21985e50922) (ReplayFast.packedGroup 6 0x1bbc96d8fb1044201749df891926d14b6e13792db1f6d24660de8faa8ddf3ee41378fb70c424b0a362c6231f71051615e8faa801f17447db80b7016602d4057800f1dce03bc9e393951f61003e2e88fb7019a00e420a80670db21ce4007925f1f51003e07a8fb108e603c47d080f51f62033405b80b31b66479401c85c100fe36346c5840f12321b149d884e7001e1b7c39193d1014e0ad47d58fb90baa175c3a38f9d09e205147da83111c6a15cc1c386ee8e8f0c9c0b0810b0e8d4f463e487891f3a06b47cf8fab064e496a8d3d1a700cd4f3e07a8fb108e603c47d080ed1dce06bc03f80f51f620334207927509e20a447da86d90f120ad47d58e6b1f71376e1ca8e3485370ab414d8ddb04ed4ef627384f127794f169e28ee685df0b1c6c68d8b0056043c9e7865705de19ec12353cf80560b1c2ea831f048d4f368f2831f1b0a17042e883fd279710547db473384963e8a10bc05d0e5e1ccc8df86cf229a051c00180ff24d63eac13181c324da3e8c10b8fa6a793098c7d14783801e00440a391cb046900363c08783229a46f40a3800d04691fe62078e750ff14f1e02e80ed019537fe1908faa829705ac0a54859855e0acc7d48dff1f4d052e0a5814f88e63ec20a5c1530296053c9e380ef10b14f1e0a7805f06223ecc0b68ee706463e9405180ab08de104c23c84811f5e3ee404480cb058a3e9c0ff82332787469c03652659b8e49923c8c1c902b505a60fc82af08e60384247848d1f6a3ebc04081691f4206c48aa8e7d255e4f0a0b4c08108e64abc0b487831cfa46f48aa8233036e06d41888f9d0f223e7a0b4c3a902d20fe42e38fb6a78b4abc7d480e10072019c36c91e5223a3ee4247848d1f6a3ebc9e1d2a110454f0601c847aa77b05847ce459b88fe166c7da4169875211e441183f902d23ee42e4825b1f4905a627393bd254a3e740dd8168a54b13bc7d9416981d605a495293bf85963eaa9dec48f27774a847da53b181b6019a9d7c62325854e563158fa8a5b718ac961c2691f514ad62e38234a55f102c7d952a189d23eca1dcc48b07711f3e03f87cea4b33e9c92c8f9ea35f48448d7526f8b92120473e920f07f2487e0088186a423038415b840f103948067d68fe388aa3f8a8f0c48723c5166e23c84731f5e3ec4044859aa35f098c77351919cd63eaa88ecfa9223a187c7db511d85620384207881d220f09647d24633838e40040ac80191f66102c20984111f623b9c3198fb6a00305b4306cee708ef104c7d941c183823e840b592011f5507060d581ad03623e7c7da8fab0382496c0b684e71dce3ecc209860d1cfa482c23b460d8c1a3e9c0e0873d20023e94163824b068a3e8c1bd81fb069e09da800d25b0c1a3e9c0e0816d1dce3ecc20984e7010a017c8008fb9226a39a2800d2b511c2001c8304f8d8b920e9424083fe842f07ec10b82771e0348449cc4c8b99163dfc20790f49917100c2048f8c9357322c4d58f010a26272a7c1c9471296143c4a9436586da0d9279bc50f1652143c08f8a549e13311c52d811f165d37966f289d49e0f03646d84ecf9dc6172472e4ec1819e4a82756c04f0275382e029865b0cba382a706c0570275382e1d993ae8477196c32e801b047538262e385c31cbd0d961b281c306bd37967838978817b15c405e80ca9b8b03bc9b84dab881e100c7c14da5803600bc1f44d9b83ae467a496c4bb24dd0886110892290b344740bb422190b2089447a82210bce24b23a1c7432001364e2a383db26c5356e1ea8ebe9a47150c90f485d9b92461a3bfc089010611a205ec693017a02e404480850efd1b0e04180870d420a9a110c6c3068208823fec6490ca61762110c6c30106021c110885c8d8724d41a58347017202bc0f58017004a04cc05d80b9010602143fe8337068e0e0c41d417d88f21b0a0bdc17b02fa4782664c5c7217131b60ce81dc98d71a7c3c741cd8f8e073448945978a8e0f6c2cb921298d300b426491911e1214ca5abc3e11c11039e15380e701312cd62d4821f24252a2696d838c8b1f163c1c64a6b9b06103c7664a61a49e09ea52fc0eb009520462f186008fc318f431c91068f67036c06c8e82840307e41008300846f07e411b47778cd247dc8ca451783b6208a021c043092f196c32e865f12e10e8e31c863f0ad2055c27c408f8d461a7495780ca80872d5c021808f00de0e8c32e865b07d20ecc137826902ea095c0b68ec51d1a386472e8de1010211e415791ae8747010c5ab83a304de0efe2028eb28747010c5ab83a304de3aca1d1c08f0cb619742678c6c833f0adc1578e908087023c1d1819f0086196c32c83bf00d61b6436d91e523da1c9c24b860104b2170428b477583f215fe15782348a2f1fd41fe83fb1c9202ac0088234892f2d5c3d98eb2877f3cdc2e5419f8086067c1df84130a2d0efe209865d0cb60f8c22f845500d61b6436d91e52382364c4338de4833f197432d83e3077e108428b819f247a125c6ad419f8d46067c23445178c72197432f863f02d613ec6348b35023e29820cfc1150d4618e434e86590cba197c31f81770b3e2ccc63e8a6b0afe13d42878811033e297a1dfc0430a2e1b6c8e086d90cba196c1f18b571d9a104c132826b077e38bc7418dc50ddb02446d5457f98d6047c5324517882601aa1dfd1ed23ca196c32c86010b82246441183fd07f6)) (q (ReplayFast.packedGroup 6 0x1d0230bc109003e009401581c708de120423f8fb91f6a0b2412380cb05ea044c2658611898e43220a3c1790212051c12c8632828f185c7d881791f560b1c3e781091f3a06cc07c801f004a071c2e884891f6e032c30886d91b66051a30bc2511f5205e47d582c70f9e04247ce81b300fa003c30b8fb90ba24eea3e7c10927c223f47d482550c651d0695292088c674d643fe85d90ca2044a29dc2bd05863ea47d393e10f9d10fe1ae8fa68733003c6c28fa700fe37a212fc067000a08ca086c2511f4904260868109049b4efc7dc4109821a04240a28fa8821304247d2810d04930b1c7d541b5a7c2172496493c88213120411793e102123b9c31086231f6e3ec4133842f049a3e8a084c1b502123e7c03e800f22aa11dc93741b5821a02d40848f9f001e007c012809f036a06b47da8fa11f5639a437782c71f723b9c7d281d588ee2072086c25f1f72009400f81c7021a032c0668fab04923e940848f9f001e172424083991f4206b40ea4399819a1bbc939826da55e2074773425f821a184a0eac07d1b1e24c41888632821b10fc7d582491f4a04247cf810d118623f47d88fb9090e12147da853b1f5e172429081d51dce036406b8fa91f423ecc274841323c233dc641814d093a0e620eacf9f11863ec42428faf090e3ed42908fb90dde3e8406e8fa903aa09b42ee41d58dde3e8406e8fa91f4a230c7d885c91522075412f8d151f461274126443f88de3eac007843f0642070221fc46f04923e940848f9f00fa003c3cb91550dee46f473e8741087e3ee448984851f62172490f846f255e0fe2489c1091f3e3ebc237807d001e1bdc3a083a9088110fe237848f091a3ed421f8fae91fb007c01281c7019a230c06584891f611df647e83fe8e230a2c962828484930c8c12446178902094c773911d081e095477085c31f6d09266c58d8d021a042c01582470baa3ee42e081091f3e003c30b82571dce1df438881b51f6a122c2438faf1f62092488e477d8902230c06c8fb11f52121424382551f5e3ed47db83a90a42105470083f88e23362c6c685d504ae3b9c7dc84810b8201f438846179b163634086810b0056091c2ea8fb9003e00940e380cb0c2e3b9c12980ef1f61185e012801f038e032c0668d8b1b1a0434085802b048e17547dc84810b8204247cf807d001e185c388cee11cc2105401c8fb70e03093c7d14617804a007c0e380cb036a06b47da8fa124e649ec88e4147a54a051a308cfb101de4f747734249848e09242e08ac304aa3e8c77393c11f6d003e388800f1f720ac49e9400f8e220aac07c802b001e1224247848d1f623ed47d78611048e0c4495786171f3a13c43fd914f1045185e01587110556184412383271f551846007848d1f5e0ea42478fb509123ec438880ab01f200b400c801f004a36346c585c10ba23edc20683f90efa1c2c308834f05f2244c2ea81111f3d184600785c1091a3ebc2478fb50e220aac07c81c71f560e14380831102923e72007c7110556007c012802b038e032c30b828b1f4e184400787328c2f0094155801f0e2200b400c8d8d1b160be430b86110bab17549a84617805a0d3c15580f9038e04342658111098e3e742298f9f1f5e185c2e081cd0aea3ed2388c2ab1f4a0adc7dc86131f4a0abc7d48fab0556071c8f482b71f7212347d783a9091e3ed41598fa71f5602ac07c834f06ba3e7c29089130e221d042214859856e3ee40e3848910b1029e0538dff03814f7e01c93d784923e8a9ddc62b1f6d4ebe2e3826f1f6d09367d281f9030e1cdc907878527ae4eec12693af1f614f5e24082b70b920ffc1fe800b27ae3ed412692af1f614f5e3778fa10362455406e8fa91f6609b42088fb6a4470afc911529581ae019a8f0c60304d6177273ac73723da1e1436c83f9000e01aa561c26d252909367d9848704de3edc2088269049a47847d5424d9f6e3ee42e1805d01de071c11080cb055639d4412824d04820a8c5614e759f6e3ee42e184810dde3e847d480dd1f4a177449889af035e05b47ce49198c4a3eda461c0db01be4f7a10bc7f31f5d071e10b8fa9038e09861348ee6842f09847db81c71dce1bbc7d093d71f4a06ac15780dd042e10042e393e51261085e0e38ee704c23edc46186211f72085c9eb8fa5055e4f5c7d280c7018a098c7d181f91cea08d210bd3d71f4a0abc0d580c701663ecc7d5816d03963e747da84ed042d230e05993d71f4a0abc1308fb7038e3b9c03b804b00663e8c0fc85c71d5608d2130c1c704de3b9a0e3cfab03863e7c03e81bd1f42035c0e58fb5038e3e7493588c31f6e4f5c7d281ab08fe13c46a98593229a3ea436f8e3b04c23e8a461c8c301ae24647d048c3882a3eac46191c700d94f9e107828aa7cb11fc7da81cb1f554f8e22a930ca7c3037406c93df9f421bbc77353d79f564f5c6d988c38356071c0e181cb1f3a49ac4618fb4a7af1b649eb93df1f6e09541278fa927523e8a9efd3d301b24f7620a806ca7b71fd47d653d989e20ff29ebc2571dcd4f563108fb6a7a709447d453cf856a3ee41568fa9001e4f3a9e3c41501560284155806104420ea49e385c11b0a091c2388fa700563e8c15680391f52019c36c91e507ee139c9e88f9d09e24f3c7348fb4a7a3071c0b053c7814211ec01c8732a6d303c413a52db84aa3ea2129c2530c463ea2377c26f1f6e) (q (ReplayFast.packedGroup 6 0x28c04f80a103163ed436680611f4a171c3c1800d07f1062e7ce806303c21054051824903164f6403085c71f49092620a87810f0a45343718d53000601aa0f4d3e11f52035c1cf8fa083c33b9c9f08fa901460afc15d82b91f723e947d385c50332105473a418b838e03344618fb104424f847d492231f72032c242814507523eba0a3c7390316051c7d3418b88fa4b6c043808100164f840c58d85064e3e743c481b3036b4a047cf418b858e01848f28081038e36346c585c10b9e174c1d483ff0f120fe427387471f3a1f1c0d78fb51f424abc8b28fb0828f4b6c92f8700828b105492e410f83624a1a084c0f52445003e7d08ee7014602a4055800f00c2043c7d28fa91f56376c18891c8801f003c0e38109057e1b32007c089001d043e9df80a30152002c0e380611f4a1eec23c806906223eac7d7806d1c6a1b7c1c383f1070a1c8c9358f9f069e07842bb810e82133ea47d58fa11dce04247d293bf028a051c2f5800e828f071c9df926b1f3e043c1a786c8828b3b9c09f846f038e4cc48938fb302ee39ac2eb85d1229211e427789a71f5e340c27d4109a77e028c05480ab038e1eec1888fab1c6a0e141c3834f021249ac7cf810f0aee078473587230b821f0a087c0a908de15cc3f884e70a3a0d6c3df410980160fc4007c4791f5d002e0e38025003e00b40a38f9f001611bc240847f08f211cc7dc8fb51f5e3ec4298844b0bd64efc998400b828e3e7c0848f9d001e03e400f8025038e002c7da81b503d209247dc818b091e032c0878fb124e61bc47d083ef1f51043e0f4800b1f6a05140da810f1f4a04247ce800f049a3e840d7927500124ebc77342538f0a1b8c036424d821e3e949578025003e09247dc800b1f6a4d947d486ef1dce1fdc2e09190849307a40058fb5003e051c7cf82491f521bc47d8810f1f4a17240a281b502123e740078009035e3e84377826c8493043c7d285c900163ed40f48145036a04247ce800f003e009400481af1f421bbc8b28ee724223ec20f4c1b5021e3e940f493bf1f7217247d582bd05863ea47d3862303323ec439b87850d823e347d7856f1f5907a612681471f3e002c7da85311f5e14740da810f1f4a1724946414984ce3b9a087c24900163ed40a38f9f0222043c0848f9d001e03e400f80250056071c6c68d8b028a06d40a48fb90baa062c247824701960c4490481af1f423eac17790c90ae6063c0f48380829305241298ee704a244720dac109254a3e720a4c00b1f6a05140848f9d003e00940e38fb122ca121c7d080cb035e03bc77392a500163ed40a38f9f02123e7400780f90e5a201c04084091f5e3eb4298856e828b007c01281c7019a230c06584871f61002e0da80f902123e743fd87070f0a05147d281b709e2003c12881491f520fdc9f0800b241106d60a28fa502123e740db84f1001e0c441288fa927c2095c12581491dce3e8c01c80670dc60e646f487850b824c020a4c25904ae3edc20a8ee6828b05147d081b51f5214ec7dc85c902123e74007814901ae09820a4c1b709e200220a2c1b51f52051429d8fb90b9204247ce81b709e2051c7cf800f003e05244618fb111563ebc00687c68a7706d47d481091f3a06dc278800f01f20afc47e872d0317051c7cf802d005601fc0408fa703163eba12ac5c9001106d69f0814982123e740db84f1028e3e7c007802d005600242e48fb9029201fc0408fa71f5e0b140c5c48d0516063c229414982123e7400781b709e203e43964009801224241ff414782123e74007807d0366051c7d286331f5214ec9f085c102923ed4278847f0dee1e143be41499f5600943198fa9036a007c0e393e10c2e032c0a48fb9028e3e9408481791f3a00b400c818b08e6166c9398ee71f421eec1888e1704a9062e7d580250c663ea40da801f038e4f8430b80cb02123e740d9807d02f2003c07c802d0032494c38586bb06220e141a782f90316044c28e86108d7701f40a38fa502123e740d986331f524f8429d85c1001e363a319c1491f7204247ce81b300fa003c07c801f004a071c15f88fd0c2e032c07a8fb108e64d0c8db8fb50622376c7d5461782923ee40848f9d036601f4007846f091a123c24486f71f5e3ed47d887850c6514ee0a48fb902123e740d9807d001e3ea49f086170dee1e1429d848d091e12247d78fb51f6218ce1d484f1255e0fda29dc1c702923ee40da8025003e14ea30bc1b502923ee400f8025038e11bc29dd2bf019509561c282f90d7507367358fb4836b09340a4c1471f4a04247ce81b3001e172424081490a763eaa0a4c1471f4a17240848f9d01f2007c01281c7029206d406688c327c2032c7d88fa9090e12147d58fb51f5e0e5470f81cc836b12040a38fa502123e740d9807d001e1e5c8de82551f5206d40c38ee7050f0014730425582123e740a38fa5090206cc007807d0f2e46f42e4825d25823e8a0a4c481028e3e942e481091f3a06cc03e800f0622363c0848f9d01f2007c01281c7019a230c0658fb1090e12147da81491f5d051e0848f9d01f2007c012802b038e051c30b80cd11864f847d88fa905760a1c91186cd048e12147dc8fb5062209547d78fb70b86052230bc179028e185c0848f9d036601f400786331f72096412b8fb71dce170c6f1463380fa04247ce81b3001e05e40a3861701f200ac16482470622) (ReplayFast.packedGroup 6 0x6cc7cf8fab00023e9400280a91f52033405a81691dce002c0e392811f4e1ccc0fd829a80073eac0008fa5000a02a47d480091f3a001c06681691dce39840198003007600e48db8fad1f460c440864005801601fc03e81b51f4d000600380cd01ea3ea4052838705aa001c06681691dce01940a380010009029607a8fa91f5600247ce8007016a05a477381c7014a00140d981b7035e3e7c7da8fa124e6051c36c91ed24223ee471a83110702281421f4147800e00247ce81af1f42043e0879272800b03d47d480091f3a001c06681691dce1e248aa8e610b261b64907800500da0fcc11a40a580123e7400380cd02d23b9c03f807d014a3e9c7cf830b239103d67d580091f3a001c06681691dce03c47d081af23920c441ca80a900fe01f492c40a980123e7400380f11f4206bc07a8fb1019a05a477387890db202a2086c205000e02d405881691dce002c12385c117d23ebc12787cd1f6d02861029264813f47b411940098292051c8f68007001203d47d880cd016e02d40b48ee701420c440868fa5013e0adc3fc8fb8813f04347d280a10622001c00480cd02d23b9c75d809e8293001c00480f5029d043619180a1801204340a391e5000e002407a8fb10142139c06681691dce103c23988e110460ff47dc8faf0b821fcc7d382b30382201a0a3c6d9000e002407a8fb1021f03340b48ee701533ecc210806c80133ea40548fa5055e0284273810f0db247948f681470292002411a801107f5052605084e7021e1b648f281471f5202a47d282af02d2001c8f6800b1f6203dc23983f7002208cc1888c22828f05a4306410f82d23b9c00380cd04923eca054c00b038e02a419181588153001c06681691dce02a436c8e3b1f46093c9e5806c815302847d484e7000e03340b48ee7001647941c49001049603dc4118fa31f5e38ec0c581f68143002c0e38dff02c100360d78fa0800f002c0e3800d0152051c00384e702b6052c0b0400d81423e940878fb10012003415781691dce4f8423b86bc801317240a44007828e017c0048479000e3eba004c10f1f6200340508fa5055e4f8400482550293171c0518fb8800f043c7d881691dce071c8eb8477021e3ec400680a11f4a0abc0b48ee727c220747dc80a3058a171c7d381990e6e47b43c286d907f6001c1984147821e3ec400680a11f4a0abc0b48ee727c2071c7ce81470b8205247dc80a309121794110824d08fe3ed4007858d1f5639a42b99319075d05260b48ee7001a02847d282af27c207520a3c00d01423e9415781691dce4f840a38fb90b92120449582870e11051e0878fb1001a02847d282af02d23b9c9f080a30b8e10543e68faf0fe63e9c9e18198821f00340508fa5055e05a477393e1038e48440a4840f08e63ee435e85c1028e3e9c04382c50196017c7ce81cd021e1bf20e6c1cd1f55051e0508fa502d23b9c00682af08e64f8420786bd0b8248447dc814903fe3eac1658147039a3e74751808501123e7c7d783a903e61cf43c682770306110a0e6c1b70399051e0508fa500fe11cc0b48ee7081e003415793e10df9029e01c80670db21ce492f40a181420b247dc800d04b24f52050c061038e029c7d891d71f5e029c7d88061038e02847da8487019608840518fb91f6e121c00681691dce11dc0f48700814305a47738477014e3ec4030800d27c202847db80a31f720ac40b48ee71f56051c38140a188f200349f081691dce071c11080cb09123ee42e182b101421f32053c00d059e09649ca8fb68143029c0db8f9c801b3ea400680a083c31dcc22040c183f200e475893b0801b04342e3800c813f09747d1400d82d23b9c04f841500c23e9402f800d01820c4412e8fa3021308dc01c91a68183027c7d580c1038e0e541c1409f821a04247dc822102d23b9c0e382b7013e032c0f084810499027e15b81691dce11bc04f824d882a1af204fc1691dce027c0064109844205a477381c702120afc7d880cb1186108c2468faf180a1e14371816900da3b9a0b4d2c302d23ec4077826f1f6e088402e81c7049a3ee424493bf0195093613793d482d309bc9dd41499f4a05247d181690d89052615788c308de002c0e391af1f7212342478faf1f6a02041d492af049a24c43cb878922aa171c8de86d91cfa3edc1fb93bd0622097c0a4424d83623e8437792a11dce094c4114169859e05a49e241f78db21ce47d580b504963e8c06681c7063e091c6c281f705363e9a10bc00b038e139c2778f9d064e05820f9d3e1241601b20f4c03905624f8440e80671f4a1b640308739038e0ac492f881d1f4e20947d2410f8fe602047d740a39f6e441c7db80a11f52028c7d093e1038e0abc13782651dce3e8c0fc8ebb1c760c4436c873923da08d49df85c11f5639ac14d8fb51f4e043c10b40a39f6603cc9f0848903d209347d386d90e7207cc0518fa4849b1bbc7738249882601b20f9c1c71f560b2c1cb8e2483d31bbc77380f30912071c04382c5262e09d40348f9d1f6613bc03681db10463ebc3f9818b8b823f8c9ed40a3838e0184412824f1f4e497c7d140a184d63eda04fc0d71f4205ac11093e11f52230c7d881c700c6078420a80cd00be488c7dc85c30d9a035c7d093690bca002c0ad815903d207cc33f84f5224e19442ec89ae801b3e749528f9d04424f847d488c31f62071c03181e1082a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x127c1e884648667409c4ce41958bee45da066c3ef08e62da40ca8b2d066611cc5b48195165a164c5bb80cd16a6143c1cf92990fb61eac2c386650c520a321cfc59307b22dda066c59316ee0e7c06692dd257a2dba1cfc39f16b22d240558b6e873f164c5bb866708e62da428486830fa61c543ed87ab143e11cc5b4859316ee14240ca8b2d03ae4a7c2c393130a9212545b084b116922cfc25e853f02f20f3c7c743498eb20c5a199c1d7143d06562398b69032a2d6419985090b350cce2398b69032a2d645bc8551068e2ddc5a4843f0d7e186c8fd4195832a175c59f833316a63a045a44333832a11cc5b4850f0b3506565bc83490c0a2dd433d8b49073e2d84261854106660d1c28092470a662ddc355817908920ffc34187d3156a1d7c0ca886f10e22dbc32d85a50cae385417082f906a62c6a199c54906650e7e2398b690a9e1402199c5d5073e2ddc3378333160d14065a483490c0a2dd41a38b7707fe1f921a4c97506922ddc5a48663224614021cdd185073517662a792e08baf11cc5b485130b37166c5bb45d58a922de4331839e8ba7188c1c845bba272121c059857287ff0ffc96e45019eb63d7c59f83ff16e90e7e4ba85bb16f20e7c5bb847311b22da21cfc5d5167e11cc2dd84e70ad6174c3f487ed0e761eac2ec849108e62da42eb8b530a02456c1de839f0861176623984e70ad62da42eb8b530a0216022ebd23f07aa2dba2eac4730b762da4283916316ee0d2459685d30fda1eac94f8a1e8ba72de4239923316d117363018df28b772d645bc847316d22dbc2c98b770b7617942e68b750be23cca2e6c47316d2181435f850f16a602ac5a445bb8b262ddc5bc847316d221bc43885bb16ea033430286bf0a26143c59f8b5312ea48941ea8127025a47bc8af45bb8cf616949688c070bb1166e1a4897488e711cc5bb8593869625d229dd0331cde137a0e0c5fd038112ae1e284dc88e72de41ec84730a923d4a239c473169112361e884778bfa377a239c39916de2ad4112847304a717f4129447396de2ad40048b7516f21ad45bb8b3f08e62d4c2888f4888e72ad45b7844b844a1106909865127350f661ec80cc87fb196c8944399873225d21cfc5fb16dd0e665bc83991692110476d8b3f073e2d641ca859916a6073c0f38b2d06962ddc28891db1ffd0e7e1cf83fd165a2c1c1cc84410b32073c1a58ce316ed11065a4834b16ee10fe96e80cd07ff3d545b743fd873246b21cfc39907fa0e7c59643fd96f219b419c8b7707fa1f4488f87dd0ee22de482c86ae87fb2de43368b490732165424f8b3f0a163d6a1fdd23f1fc647aa1fbc5f50f1d0fc62a18594873f06541cf43ef96ea0f665b7800915690f1e914819b24ed0e7e5b782e915690e662a28b48872b4e2c43084bb0575071e10e81c6832b287c34a8693032a2c6c0bf8b6087130dc416c90da870b3f242558594850f0a1c6c2835e86b7047c0d143299a5205fc55643278c0a351a192c489095d0c2e39791c101210c16624811f14b90bfe2d6828a85df0bbc28589c685df269428289a685db01fc90a42d5866a0cb409b42c5897a21842ae91151fc60afe1ec859c8577307c2cc42b989f6040474d429b85ca0c12143c2c7048d056625d921b09ba015c1f3802d076e0ecc27a84fb0392059c90b81590b9a02b4471427785ce1f2a13ac73b05fe1f2a136c8af0fd21fbc3a6875f0ee216dc1c68e2906a5099e428918c84c3311c19c899484bf14241cd4255821e16bc8b5801b0265094e1e885be849f46643f4875f0f4e468a0c8c191032e0714299424d816a3b0a124c02b005e0f948e283e8846f253c11ac9cf023e25ca10bc40903ef4184411417d810205f20f9d3ad254507a68f782290b790266027809883c7197c1768dcf0cad07562a792930a49073648d8d3882cb1ebc0b241c7a3de16ea0e0d36f24e247bc1e392ec836b46548be8f7a83170dcc176830e82d30f742d1414f8d3e11b20a5c2431b29052635086a703c5051e3318d210cc619946928669177a090c33085f325a1043e016801d0265043624f913c81eb03d44f789d30a02277a07ac0f5263e272a07ac50f1ab1037e4db89bb0a1e270a066c5e716e902ae25d939a8153047c8ce84d6814b197c9b540a38d2a48b41c040a1879e413a032c64523f9003e8be9186801b0c6427691868017072c2b94009844a23d2003c45b2575001608181928007037c75340019f5600147d2825100120c440028fa502d23b9c00180010156001c0668fa901ee0ac41568fb91f4e028c6c293c70b823ebc8ab9200801300247ce81691dce000c0008007019a002c0068fa901ee0ac41568fb91f4e3eac051841500da4a0436c8da91f3d00360028fa5000200247ce8007001a3e9c9e793d6801b3eac0028fa500123e740b48ee7000e033400592811f3e4f7c6d840058002001c05888591f620abc7d4826b1231000e000800701e23ea47d582ad1f4e0ac47dc82af1f4a02ac0b48ee700061b649e682171f65000e0878006800300040048f9d000e05a4239848108fe3ec49398fb9001e3ed2000c0091f3a000c0068003028e1b648f2873900123e740d98f9f1f5600047d2800501523ea40058065064a0ca40508fa324be4a047d340a1800e49cc0048f9d016202bc0058d8d1b1602847d6884f1f6501960038003028e1b6439c80091f3a) (ReplayFast.packedGroup 6 0xab40fd804501ba05ec1b5411986da46c402f83710231045e1b691b106e604dc1b88117023309348d583810fad045e1b6837313220af40bf8805236204dc1b886a70d42167c3a1870d052e0a7c14e80e901960aac828906720ba416c82a80dd008207ec08b896912d6074408c817c822f047c08b899503a205f215ec9c9023e25b2141c36d00421efc2b291b106e604dc38384e706e21a9c350828306fa392c1c082bd062207ac15582cb0b3e1d0c386847d13221f840bf89e488fb40147fb8fef202e40ac810807d035a03fc06e847d24110a0e1b680210f7e15948d88373026e1c1c35386a50d361a843e7859f050603943eb41f383e6259a3e7c36d004246c41b9813722621f3a3f0d051205a419c82e8b9920d91f3e80d90630f9b066c84347858b321e140c047cb8976492a3e3c17f13cd1f0e0d187170e2645b48b9918e8e5319fc108470786e60db41b887291446284c353870714421f0c3c181368e0f1a9c35087068f87218446e83370f8506067e481808f870df480d85fb12e11e3e1b88a588e530db401086a10d4e0dc41b98728869b1e3c108867f06991efe350869b0d4a1a9c7e4859905061e160dd84fc8efb12ec27b4729929225044aa87290efa1e0e25d878e8efb251c8d286ea8e8f0cdc49f47299286254c383c4491dd21be60e78c2c8c3f037430f46eba33a20d230fc35306a2060c0fd8e848c371a9c352869b0d423f242cc81b9050517ae4e98953023e25da2c5cb0d24522be218ed16d0639159e8cc91d5273113fe16782a2888f4d2c1a9431d9e1216dc59742cd949a143452a40f7928e26548bf89ca81bf037c83e86212131037e315861f2105008607b8337059a13fc2ae854906da03dc33f802109860dcc1b8939101be0c743c187bf1dd21d1a166c2cd09fe15740108373091a1c0a1ddcaab1a6e451c67842cd81ee19fc261939106e603dc27f855d00421a9c16683371356159c14f8447254648f41dd86f8888f0db407b867f0986111a2b3c37106da0dcc01080f709fe152416683370aba26ac18e81ef026e19fc26184470e850c7653c8ee914ed0b36353836d09fe15741b980f70e0e15a42b3877d06e207bc01081370a9219fc26193610a3a1a9427d913b02aa4a8c19b831d06420c8c4d585eb0c361d0c14b8093012a1f0c05e91ef059a180c37588fb0b161e145a046eb8e52401230dc9ab128a1f0c0f78137210e406c375861b20c51bae38786eb10ce3f723e1c04708b248f41f747bf9dd22d323c2c785184216dc3ddc11f19dd1e163a887ab1a6a4a7c62f478399462d2c08f87828e8f32e453c914719490eee35383bb0b791cf67f393988df325c465f8c9f1e5e2d1a27fc0f709860db43539247227613fa224d1db23190fb68b7835a875717ec6ec427d9496300c8a38c2483e7250408f898c81ef00841b9836d06e20fb407b8be10d4e11240f9826d84fa03320f9cc15019a479c52340f787da0db41b886a700420dcc0f98c6101ee30d45918a4f0e7a047c2a4800f0b6d03de1f6837103e6318417384c301ee191498c826d09e903de07b848d00420db41b886a701ee07cc1f6837318c2112417384c30e8e2ce41128dd90b7a17941de86f9230e1f943f48f090756311a3a3c67709ea13ec136c549027e22ba0f9c36d06e6008435383ed0e72139c28e873d0a9209b42ae81f284db0b9c13691868e730dcc06646f98a921cf21f6c373019a0db401080f70df21a8439c8b81144a451c1f68b888e730dc45c8836d00421be439c8a33023e2ea239cd0d703ae28ca37cc6a7178211262ae873c81ef00841b9836d06e21a9c35080f6888f44ec27d427d948e047c5ff41f3819a34dc5558bd119e20b8c0eb811f24a903de62d8b6f1792306454f8ce5023e435c8f381cf269e34b2010c4c30d4e0dcc3c787850e72111c353836d0892130c9b0837306e21a841a6921b0e8e137437c938d03e605cc0b880210436116c22a84f70ad21df407b82a304fa032a3d7c09502651e5e14582a28f0b0dcc3c2473986da1a9c91a81150d421be439c836d17e61e5c1b88c3914e6435c0eb8cb28f2f0dcc5a3478f8cee1e369c684fa8f0b48d4261867f1ea213ec08085868f072d2c53b8bf7187a1c2c65b47398d4e48fc1ed873924351e066b882a28efb0b5c16d80bc8e8f130c9b0921b0df21bbc061c0c325dd1d0619989ec8e7b130c923913b09ed1ce626186a709ba0f341b681f306e64e3497a84f68e6f192427d43ed8cee0fb2399c80b23311cb60cd838c8e470ef4054470b83ae435a383c0c325cd1c0e54f80cd1a5a35048a38ce48df31be42ae8ed08e032c645fe8c13148a451c60d46fda4520d4428091cb033106460c885388def19a43318bb28de3246c69446ef824e04b401840d1835a03421cac54307290fee29f83fa8dc710346d546c98cba24b2362c5f70fc111262248c688d8306fc75046bf8a7a23aa35dc65126891aae2a393288ce300d4955463389d221d230dc19b1029175e34085d68c2f12ec9c4461181d22cea306c54309c917ce06c847a8bd71a4c8a845d78cc619c2177c2ef12b517562a288be8b370bcc948459398ea32142a88c8081a303446364587826604dc02b923e8a0306cc8e8447382e6371221fc0530766116c1f343ff890a394a0e1c1c324d90fbe6458413081610147be43d98a861ad42ca439f8a8a)) (q (ReplayFast.packedGroup 6 0x404108434d927a086c4b64305804a04ca14cc337066a0a6214ed1ef06290a66353867f06e60b841b6829913260db44c6836d006e1a9c350859f0a22262424f898a85330dc414e888900420db414c81e501ca11144c5411382aa044a170c4bb0f190a6614c8371066a07aa14ec29906e21a9c350833503010a662b2826182ae13f2007c69b06e20db40078299053a0aac35086a706e600843c18861022a0984181874b0ea6480c3ee82e1069a0c1452d434d86061d4c3ee87510e321d2c8b98dfd14ba314c8cf817f039e16642a485250c5e465a170cbe51bfa2f8a155c2e105c60b944718b7c84c30dc41b6826105562f72182c30518a10c566198f51026509860078861022a0dc40108299053a09842db874b24060aac626830582fe4e62155c5e5053a3762130c5e506e2098214fc147232d0a7614e800f0c8a4bbc3e583b70d421a6c35286a706e20dcc4308617097622dc14f85af04aa083c1058149072a08448ac859f0c220a8c16b86cc853f191497791ef02024c6214ec3710b4a316a14cc37306e2003c59180ab16550a4e2cc816b03760602007c371001e05f2147c17f023e0fb20bec6a70d4200f62cc803d0f09003e010837306da0dc42a4800f132e26544a1817d130d074698a8bd282fb12dc0bf85250f5245b49b68968801f0dc4622800f067205f401b837103a20a3c2888c5e851f0dc461841d186e2127c61d400f80420db42a4837306e207441a5800e850705fc25b92f70b6d09de0bf84b7051d003e1b6837306e2003c13b8a53144e296c5288f5305ce19bc25b85e50506233a13bc293171e09dc5c642938526311c10d8c3e852719bc13b8b270d62047c416400f86e60db41b88a3916fa2f5c007824e84ef12dc0bf85250f5a1d949cc858a83a32e5452e8be51662314c6248305096e05fc2928def0f5105f62a4802106e60db41b886a70d42167c0e781d10d420dc419a80370d4e167c0e7802106e605f41a58276851f45d4914427797c6296c5978c51188e2e4c0bf835b23a648a2127cb7d273e2c320bec3710cc615240108175049e05f45298a2714a23d4c8cc84b70bca1fa413b82838b4209866ec8a5682fb0dc41b9854902f9093e1b9836d06e228e45be8b0d17ae0b8c288811f232e2f4c2f2843882fb05f4593821b82fe093a0bed1990fd21d7c9cc817d02fe30fa0e8ca5d17ca2cc4629830502fe1f0a0d9c09507a604320bec11f0e65045e1308b2f18a23c243754037806e0cd408b40ff823e300201bc1170d4e1a8401b859f06da00840a491b106e20df40b5817501fd05ee57b8a25023e2e0208ccb1f1496047c60140ff89ce418c874903b1ee614048a68a6681a32c2c51b811f175900de08b8335022e0db40108149236200dc1b8811880c7086c1118030806f045c35086a7006e166401ec16b09f900de01e858d00fa05ec08b857700420dcc068803700c63f34802870d052e0a7c14e8ead0c22424483d907120fe03e484681fb0072499c9d440638aee045c2c6803d01a200dc27380d701fe018c7dd85010e0a45348de86df02fa3f6414c8e3b1fa105f61b6837127523f447ee829304960df47eb8e6d1fa9018e2c6811701a2018c01e8577006e03fc0bb817b0042139c1b9836d06e21c3414b829f1d5a184407c91f900fa40ec87290cf2152438c28083a703f600e472740ff86da0dc40a9816706fa406a01bc06306da0dc408a803702ee054c1be908701ae03fc390920b00ce3f74308840921c503fe0d6819b01ae0772068c03d0b1a045c2bb84e701fe06cc0be914d0a0203420d9c577022e163401e80ff01fa01f401084e706da0dc4390871d239a14040d9815302da0df47b941b39e463eec386829f0c22410c81a9041074e01049458257206d05f62bb81170b1a00f407f817d01a306cc0d6819b03ba0374068816d1f760a7481c41b39e8205b4818417d81fa045401e858d0aca01f408b857700420db41b881b302fa0744386829f053a184419a837d0f9a0a0c84890710d8e4232141c1dd01ba43520e8c17906da0dc47e6874303ba03747ec92491fb905f60d9811502f215dc0be8fcd0e86077406e8fd9051e0a647eb81fb1fa105f608a813f02ee06cc2bb836d06e20a5c14f829d066a095c1be87cd02fa41c418a90a482fb07ec0fc90b481ff008427381d10a0247348a6872101fe05f40b98ef7052e0a7c7b081fb1e9905f60008297053e40440fd900a81ff05f40e881b301fe01f41558173200a0a0c18ac0dd03b90aae77b870d053e18447c48f4d0d8e3dfa141c07d02f21d0c386829f0c22408480586c7203d05f6068817300020a7480b40d19dee0a747b4403d822e15dc273817d033a06b4068871f0e4200f401a91cd0a0207460e8816702e63c8a0e8cfef02da3c320bec58d09ce15dc045817902fa1404818816d02ce3d043a18e9682fb022c0bc86ff02fa47040b9826904c61d0c83f808d20e105ee08b837306da0dc4353938d0f961a841ca858d10c215dc0b9861109ce05ec7a8837d1fba05f42808f23062a40c20bed1cd229a1c8436f80d11d263d020bdc6f31ea204661be9062822f0dc41b981170d4e218430b8133020212ec1a641178e0e00841b9836d0d4e1a8409b87bf0aca158c8d8828300be045c7fb807d0232167c3a190050e1a0a5c14f829d0c2206b481090112016405c80f84790752) (ReplayFast.packedGroup 6 0xdc0698669022a003c010921b17f62fe40eb817b0d0a00dc1b9836d03e6153c08c41f38d4e0dc41b68373006e034c31285850f7a1dc4313839082f700dc007836d06e20dcc35380d317f6075c8ed414983ae49da069c11514722c3408f921b17ad00de1b88373001e00dc0698f37004219a434387d30ebe1e3c08f8b27023b05fc91440d3806e045435383712436311201ec6a7273900de173866909ce00f488d9277115a1f4c3e893750ebe1d5437f8037222d00f61738669022a003c27383730d4e486c08e875f222e48a401e82e70cd204743af9229222e1a040cd8f8302920c6436a87590fba1db40694149839e1d3408a813f26ea05dc37f86cf00ea2ccc8ca804103f6086208ec6690ed61f4c069c38b01a3189c342403d871a46043b685010eb21bfc01bc317237e0acc0ff8278801f00841b9836d06e200dc007823d01a205ec01e826101a6052408e41dd9b664dd20a4c6a70d4205240e785990a920dfa0a4c66903e62a2208ec6a10d4e045443080d3019a19a4173811d152a0d3454184b7099e05242cf81cf19c60e343a785e50ed6085413a85a10b722a8a0a4c49f14f1047635086a7022a2184066866906fa0b841b5811f07021d5c3b587d302920e340bf8c2907161a148d881cf240e08bc16785e50b3e20ec10a93970c2231cc20d905e81a7045443086a10d4e0df427385eb029246c40ee8b7b16c628845aa866f023a05fc13b84cf245215242ac855720be1d943af85950b3218443f7876b039e3ef4357838f01a60ac422741dd83ba33cc08f8aac83bb07741db858e83bb0b9c2bb81cf0b3215248c392df115e1fa406e81af26ea1d7c8e692290e420e9c0ee426182f6003c01e82e70d421a9c068802109ce0dcc1ca826106061d2c3a6911f0eaa480c3b5911724522064194866f21ae1abc8c3921d0716120c15a8b9c84c32dec5b18a2102fe48a43b187650e321fbc13086f9230d0e560bd800f007a008435086a701a2139c1b9830107620fb41ca81cf050646042a4813f09f90e5633484e70b3215248cc85e707290fb65118b6502fe48a43af876b1e490ec63348ce30d0a073c3e987d10b321d7c88f854924524664511817f16c90e5617387e90fd61d7c3ac83170dfa0c62180c66905ce302c18191970e961d549018c290bce1bf201ec17b06da1a84353823d01a2003c1b98301072a19a401e83b1163e0b8c8cb83ed0bda2fba1f6cd5b18390ec643084bb057615248cc8f530fd21d342f683b11ab62e1458c43b1a2f22c3a01ec00f02f61a84353836d06e60344180803d07290dfe7a9861906fd0e566128b1d02fb3c848bc81cf0e96166488f9334807b00f41b9836d060205ec334817d0a9218647a98eef163d05f61b8817c807b03441b9836d06021a84353837102f60ec401e83948763309458e882d1ef50e561b9836d00420c04007817b0cd20dfc6088b1f18060b8c8bc84b7232e1d2c31b85e50b42376460e437f91b637ca180c36d001e03440bd8373022a218408c866f01fe0c04357837f0fde1dc479243018602152496f86211ea503fe58e80ff14910c0635386a10b32073c0f9c61919c505ee0078373047a008401b80d102f60db45c3417b97a205ec2a4830103e61ccc51a8bbb02fe162c9cc41f3860215dc08a886103e50c065808a0f04362c220f9c1f3023e0fb45d5819b0acd07ce1728a2d106228d45158663233212dc08d81210fd21fac3f787b10e9a1d7c3d387710602148c1c6838b0762187a0bdc6a10d4e16640e7817b022a21840f983ed146a0e54331861915110fb608f8ba3073305fc2c741f3822a21843508b0915fe144457d937715f905ee86b839881a308f4010837306da05ec0f98b8b07da045443080d087db2c2c1728a37177a05fc90285b683e705ec010837303e60d2c4bc836b0b6e1d2c90183ed24510dae08a88611bc90b86173874d0ebe0c0c914811502fe21841c041f382f623741b685fb183905ee1b886a70d4205ec01ec549007905ee33b83730d4e0b841b6800f09ce0dcc0bd91870cde4b7c3f487eb0ebe1d640f982e726f2445c91488af055e07fc28087df0dfd07ce8c387e90e9a0d2c0f9917912cd05ee1b6823d00420dcc0bd836b069604da0bdc17b09fe2c045078aff02fe12dc29287ad0f461d943f6844689ff0b9427f8a2b174605fc1a9858b8ec61d943d187ef208a149227fc11f069624fa1b5c36d047a2e1c007823d06e613fc1b58a0e89ff0db411e837106fa008480e856523623fcc0bf834b12fd13162b2933c88fb31cc5368b43051e32121f6c7c712a90f4e04182a2876f2aa41d3c17f19ae047c5b14395871a48ec6fe438199b2047c5b2423d866a08f21a6ca830a2229b214cc27309fd0a0e86b838d0ed61da438a911f233209865b1919f144108f614c802106e60dc435386a1042208f41a6828304c20602141c54912aa279c4ea828312f10d361b98de4847b0dcc0078337042208f42f5834d0a9246643f787710716189c7a9434d86e619fc1b886a70d4216640c08157037a23348a0832b04b237644b8423d8532003c1b9837100420cdc10881370cfe0c4435386a1069a15242cc92790c36060405c8157037a4cf44668ff31fda0cac26384c504ae094411e80311e0a404c0198f06869b0dac1a6897686d716dc3a5874d223e1dac82c86b2842319fc30b88610266))) (q (q (ReplayFast.packedGroup 6 0x52607b80d1006e0dc40a4912f185e310c7408371187105261b880f701a200dc35381490976356c9cd8c26829344bc62240f78292003c48a80d102220b9401b802109ce065c0e9817f1902240c0a3919706022ed407b85e71a29074e0688037022216dc3a8879b0292003c01086a714ca2a346ad8a7d096e13541de8476832f034401b8f01022105260688111006e003c0108a971a2605fc78041198e96480c9cc411186da003c60a814906da044401b80d1001e04642878be70d020dcc380848d17e104661b68f2f147e075c08c414982220db4068803706e244bc5eb411186da00dc068869b0d4e0dc408881491132225c0cb8bdf0cca228c15589872436049c09691ef17b9065e1b8836d022200245ee41498a262f4c7408bd482230db40688037022205242898a3b1d0228f20a4c94102921f4c3a6830305c63d4451241899d0232f20a4d18d14950446068803703ae044408cc11907220a343b5863125b1046631381d710f21a22088c51302221a9c90d836d06e6144c08c8127001e030c25d84dd00ae034401b86a50d3645fc3b5874d22f205245bf829d17d505266ad8f51170904664c48e81131504461b6889b1d022272068c037001e00841b9836d06e204440e980d1162e2c3458a8119162605242898b0f1d022c420a4c1d7071a49dc3b78af70f564e2c2a4929e8233075c28791f102910346007802106e61a0401b811916ba03445a881890f2a20d45998b45091a2d9a0c4c6a706da0dcc010800f006e04440e9811901a206245ae8b51096e05fc8b9920323661494914843d0a922c0c0cb87d30e2a069c045846b1689065e0ea920d098e065a0eac681166607520cbc869122a07045b3418996ba2d4425b817f0d020ef426a87950f3a45cc38d91b30a4a069c21e854901162d14234818903b2065c7fb8b330a223b042158efa83b3131c0a684f683ab4b5c34441899c1a131c08084f681a30444007802106e604645ae817f06e22ca40e986a70d4a1a6c25d921b024e04b40c4876b0fa60e2c0ea8315160619a406841d590d224548f78b6683131d7c3d3922906a62c0c31a8833241904660e9811100420dcc1b88681006e062459381d7023207542a4828316c9075625d938b160246046719277027e179428984f9166e01945af4119822200841b9837103122c9c0eb800f023211245b2418986e20dcc01b8111031207540eb837106e6044410d8b3083ab075c0ec4189a33e1c5c38d87190f321ef43b78189071a2c940ea81d98a9e2cc20eac5830a262c820e9c111001e00841b98371006e0db44b3896d12de25a40bf8da10e321dbc8bf40dd81ba3fc20c4c50f1069044600783730d4e286c08885130a1e285450b8d5b1439044601083731432003c50d836d14220dc450984e70222283c173911b24ee22b43e987db0fba07643af87ab0ee2445c914838b055a4bec2a684930b0104461b98335127903760cb8111031100de01e80dd00420dcc01b81d503a60af450c41d586e6037401e803712d5074e1b9800f01ba00dc4b78681191e07ec4bc4037866a00da08ccb5d0a1e2d3a01bc0dd006e0dcc507803d15fe00845808371001e2be458181d7023205fc28784b703aa2c2a0c4d1b1038a4cf208dd0531f9e066c7e240dd822a1a9c90d837101ba00dc08d8b8d066a265208dc37101ba047c52c40dd81ba1a9c08a921b023505ee2f8931a81bb037408f8021001e1a9c08a921b023200dc5d28ba303ae0e6208dc335231503de2f8818881bb037408a86a7243600dc07b850f14560cd44a340f7801e0454353921b006e28bc53e83351bd9037608c82e5001e008408d80f71536198c2248ee9231a155c133873d035a1f4c3ee875f0a3e1dc41a881fd07160ab406e82ec81ef00840078119023603dc01b81fb108e212c51b817b0d121a1c2f28665154e2a8c0c4c6a50d364a3c79685a5192505ee08c8021001e046c0fd8037146e1f6c3ee87ab0ee23bac0078371066a23ea08dc2e510722a3454a84491dd246342a9873d03a607643e987dd01fa062207bc11905ca045400786a7243603dc0bd81f3023e046c1dd84491dd246342a9873d03f6074c0ec87d30fba01f40c4c1890ebe1dc438783510dce0e2a0f9c17b01ee1a9c08a921b004207cc53d8a8303f7153c77441f382f603dc01086a7022a486c0eb844919b203dc08c817b03ae112401086a7022a486c1b9817f03e617b423e41f383ae0b943448f270fa61f7410a87150ebe1dc48dd83570722022c14c417b8d4e045490d8119001e00840bd81f319a205fc53e41f3801e047c54c417b801e03dc08c873d02f6047c54d417b8232003c3538115243603dc39e8ce081ef1a9c08a80f7243600dc340800f066a2e5a07bc1150d02003c35380f7243626aa07bc95102f6075c22489f9022a05ec08f81f303ae0dc4007837301ee002408a8235245626fa07bc449022a46843ee8771138a48ac07b41f3935a269491589a282f70464007802113c2252c0bf873d13e1046608a86a7243604620a4d237163d04661b9836d04d900de007837306da00dc08c81490a1e290c08f8b1682930464353837106da0dcc01b80d3001e05ec08f8149162d05ee266802106da003c3408373148629045089183096e431c1de9193042a1c042d085bc82331a9c1b68037022a046490d8a3e82331a9c1b8836d06e6) (ReplayFast.packedGroup 6 0x133402f805d003e00541a5892f10b6002419f85f7004604ec21c849f26fd08e602f805d1fd63c0c0d481a309de07d633891c70a01030e12f81f50a924b2c061805d04710a3e28286d283eb030c02e81f511060d2c448823984720a3c21c42398cce17943428239051f127c43f42398fa61cec02e8433077a0a3c44083cf10fd07d6449825f00be4c6413e8f1d1119030e06181f5122a0a4c41781d70696224428482390735097e1a58890818707d4149891500be017444192cb0a9205dc40681151122030c440850f23e24a7c41740c3825e030a0fac91500be073c0b881f511064b2c98c855b0a92220440688912506143c3328583111a1edc1d787d51e6107d60b881cf122a139c12f8891068607d212fc05d04be14243e987db0e761eac9898885246a217c44042939f26017445985fd086e0f44454428f8a0a456a141c1d5207509f603083af20ee17942e64279897a366213bc6e312163e4213ac08b21e509b61ed85470bc1099e2fc83d50d221a7c92242058b5208142dc4261951a2a1c2aa8a9a849f02146fa423d8d3a1a8c2ca4235847a4c1c11a423da6360fa211ad31b07cd08c687d84032211086e03d80811f8105260a4912483fb0db41af41d98cfe13ec98c864d0caa07620fdc6670ded07ce88c84e283b334349ad41d589e213bc87641d38d26195c0e8c4cb099200c20cbc07f0102434a0c4c53d0d6a130c33b855d052613e20bdc59f037e16520a4c19306cd04860438816823313b428041178166031c2574111a50a34c207bc54f0a9631fa06ec65d1d15034e02683ea81a30df417c836081170c9c6a5403d9b920b7201bd24b09ca47cc2608132804313043d7400f807a00dc554800f006e008401e873906da022c60b86a701a2337c06981150311034e68c817f03a62f0c7a889ee81a3034c68c408b811600dc01e80211a4d022e06e80d10116075c01b803d06da05fc07b873b0f6a04445f6850d1fa5044601e803706da2fdc01e803706da123460d40f7807a00dc1b680dd02fe034425b8739023e20d426a850d077a2fb423b8c1a81bb1ce4068811f099a022c0eb8037004200f41b6835b0e2e1c4c8b6879922e60374953827d032e0a6a06ed36d181d034604581d7006e008401e836d01a2335c600817f06da00dc01e808b1802163c39c40d181161ce435380d103ae486c08a90d681a30db401e803713261a9c90d811506da00f401b808b0e723d440ec403d81161ce4007802106e60db41b886a70f0603dc08b803d069607bc09b86a106964c540eb80d10222047c08c898912f605fc06e4119896e075c28684d30e761ed47e9411186960cdc4be40d183ae0b8c08880d11319044625b811f051e0c0c4c48f150ea100f608b80f70d421a9c1b68373007a1e0c39c931506961d1c4a38941129e044433986eb024205243ca879d0eaa480c3a99379222e04648ca414989a20ef478f894c823308c43c541178042045c1a58948822f1a9c1b987830042045c1a589c8822f1a840109315069626a41b986a70f060d2c09b8739023e03dc04581d706e2003c0f7850d200903de010800f06da0dcc39c80f701ff0d2c4f040f78d4e1e0c07b834b131d03de07b834b129503de069834b1395034e0bf811926d9022e39c8037001e00841b9836d06e21a9c0698bdb1896295462b817f0f0631049b6811f096e1d2c3a891730e321e6c8d991d909aa10f404583bd08d630da069c02106e2034c62680d300420dc435086a706da0dcc01b8c510f0630fc5ec8a530e724c2c615850d0e463c7a069c371006e317c06983710d4e0dcc3c18c4481a7003c1b8873906da1a84069850d01ee19dc34881d101fe17fc16640ff82fe0a3c9b6857b26461d2a07bc4cd006e003c010837306e22f8c52d817f03aa462418e87a881a71ce401b802106e60db41b884cd0d4e034c07b8339022e2f8a07bc0f70f3a1d4c77f85b7130d03de77f883481a7133406986eb01ee3c22069ca3901a6093c420883481ef047c1a5894281a305fc0a4403d806e003c010837301ee00f45b58b6301a2153c5bd40d186e600dc07b836d007a2c74068802116c605fc1b88b2f001e2dac0eb86d6807b003c01b802101ee03441b98371007a2f8c628817f01fe3c2462381d523121ea48b68799053620d410a8b3902f631720ead2ff18c503fe1b8803701ee00f462e80ab187900f6007803701ee03441b6803d03aa305c07f81d9a3ce2e2207fc36d01ee00dc0ea80ff1ea2264a0eac0ff007a003c01b802101ee03443858d1902fe074c5e18f512741074e8bc917b2451065e25b8835231246cc26a850d0a9a01143bc40ff807a003c01b802101ee03441b680ff182e303c60081d7032e1dac1c64197896e1cec41a84d50a1a0ef45f68f2d183503fe2db874b0e9a480c3b5939902fe45fc68c403d801e00dc01080f701a20dcc1b686a7022a047c0c481d7007a03fc1d3858e8313486c66f41498eba48a2088c50d1289034601b80d112a603de35083f681a300dc1a58009154100de07b80d1022200dc007814903123d8c69b41898bda03da0a4c5b70ea61f7428985ed0d1103de0688111006e139c35380f702920c040cb870b03a6356c0c441d394523d444a2419781a200dc08881490b6e1d4438c80f70042074c6cd819683a700dc06880f7225e2a020cbd12f0b6e1d343b5917f14f5)) (q (ReplayFast.packedGroup 6 0x17941cd854306f213dc01b83cf1979034e06985e713f60e6c27f85e523e6179c27f84cb1a75034e27f80d31eaa159a069c3b512e2156424983b512e2154c1cd84ff044217941ab8431087219ec06983c3009a01cc9788031098e3d9c27d85490ac615742b28f4725ca032c12085dd0c06478c4018b8513f24bcc3a545599e5e33921dac5e509fe0e6c8bb41e78d6e079c2ea40d38dea10e433d83b501a5154e2a985e7073613fc2c585590ab6330a2c5c55909fe4af42a9455989fe154c65e8e811a5a189430c85588aa703342f385530b1516061e891f28aa7160427f8f550aa516062f385811985162e6758aa5228e34ca2c0ccbd0acf0024566455b87aa17942a3846d086a123473944ad822a01821cdc55b09fe159c7aa839b0959159e1cd8acc8ab70e6c57545599a861f9c68244a18cce19a45d7439b873613fc24f84a1079e179421b80750b01128627f848d0ab50e6e250856709fe15641cd8581879e151c3ad80a1248612fc26087af20910e6e24c822101421d6c09384bf00c60884173823f258e385c1cd4567801213fc2b3849f1979159e004855b8d021c0a2acc009197912ae26f84ab05cd0ed61da8e9a8aaf143c2848cca831b0db4016801905660a6413f818d01950bfe8b382fe8aa733946969147153d15367f1843689ff17b427f85e7192d05360a693188a7b064491a42e18cba0b82292c4bb0a8e02fc173921a8a3f34842a58d0889ff4ab400485ed15890c7e18f827089fb131c24144f787aa150c96644f18982089a26ac3d52649132e1e88cc28927132c2f38cc30926179c1a684cf891a2bc2265c34d0bca46e2264c24325a107460e88532895b179c57844a18bce330a249c5e70bda325a113c227043a00c209cc1070271122e05a80c90959120e33f935c88fb253c0eb89ea889f0f2c8af428f8b7e0f2c14741f1816e031c0f8435786ae2762223c9cf0a0a276a21dd16b18650fde4f4850f13990fb610782a08223044468943bb8962122c0c843b784aa466a1d8d2971911064625e853f0322040c29c43af81664c421d3c65d0cae1a6426f439b8bca17721ccc36b00610de61eb843b0092139217fd32d19b50b0e16182fe86ef0ddc1bc80ca872b003c15341df86d6077a094c13102510e462a3838f09be13741e482e6871f151c25f81a905ce0f74272437f8b5a0dfa1c0c573038a14e21bfc6510b560b9c26f436ba666137a1b1c1cb01950d7e0aa81d8825304a4018435b83520b9c3e043578a0a27321a9c62107150d4631286270ecd0d3619a89f4867312ec2a182bb10c10ca62c9854f0aaa31da190c11f232d0c762a280a4834714240d141a5834a14a2170c4bb05c10c560d484de86034c742c342f985ae0b6c06542ed816a44da0f9c0b7018e07aa00ac01503e5048600a8120849f005412741d9802a07620e9c01503a5074600a81d080c7005403142e7802a1bba068c01501a1070e00a81c2831700540c541e9802a07a2124c01504910b9600a86d085c3005499541e3802a078a16fc01523ad0b3600a9264811f005404742bd802a4cfa15ac01523dd02f600a80bc8567005466341c1802a0702156c01517d10aae00a930e853b0054250429b802a0be214cc01506c50a4e00a86dc851f00548e241df802a077a146c015209909f600a927a84bf00549364239802a2292101c015235507d600a916483ab005473440cb802a032a0e3c015224d00c600a80308353005488c41a38a960e6a0afc32102bd05de00a81c6827706e40f540c3802a020c7568031223202fe1e49386802b4e8c00a40b1874a4e92034c6550e6d018629f922e80bf22e432387c080bb47b436c8330804743cc2e390be802b207c19a80151189007e0ea903c802b030c0118015003e0d2c19f821500ba080c301886b036a249a02ec925123e179c3bb886a803f0994112885300ba3f1a00ac06100be017400f801500d202c419f85fd04e20b7c23b83d5270902c6469806900be017419f80b10bca05dc02e801f002a04ec1e7843681630cfc1a580c30162045449286690d0a1f4c3a6917910d502c69d38069818602fc05881cf02e207c403487c11a460d2c0d189250352179c48f41a999c60a4a0d1c6510c8e01849be406991ca008e061805f04be0a3c14c8023106e13f498c8549108e09f478e883c804719a414984cd00be0174146850f122a0a6c1c8876d0faa1a142f28439093e008c03482df1bb20cfc98c8ef910c901a602e84cd051a0a4c334829b07221db43ea86850bca10e43b5871500d2017c0d181770472222427e811f067e21920d1c06900be017408a8171034606a481781f51e710a6e266805f00ba007c00a829a851b0a4c334805f00ba007c00a828d0537073c98481768533097c061850522361f743b8828f07160a4a147c33f0186097c2668015003e04ec1678293017e02c402f805d02ee073c0f8828f05361794671428f899a005400f813b00ba017c0bb81cf017e02c40f882990cd20a3c2f286850fa61d348bc884c851f133400a801f0276017402f8177087210dc44483bd09fa0a3c42a429b80c2017421c829b04e10a66266805d05320a7408f886d0bee213421c8009093e008a14ec2cf00c2017441e85f7087209c4414829b893e089401142998526179c671425f8186097c1a58843067e21cc08f91790e96447c16e893884bf) (q (ReplayFast.packedGroup 6 0xe3e2a3838f09550ee624f8545079e0fc4925860d0b3e0ee491384668e3b282c3818ad68e231544542400da23e1d54006470f865a2d1a2c7c4df06d61374778813284cf14fc2c74177803605da05fc4bf017d019603282668187013c06144d58bfa13520bbc02702ed0c0629f8301246914de2888702855b27b428489dc810b0214044853683a30ab40e8470d82c61e442cc470b9952141465043c7878e167a1d8cfc3076108467a882108e031c044e047098c1214443d24701866a1c02383c3e1079a0c3a0c8c53d246a48fc1d981908e0b103c06044838976486c1b5848302651c0e08f88451aaa1a0a380c11d068a270237fd057273d1bf65308e928df309ac15446f78d4e0aa20c3c1f90616061a379c50f13e10f0e1e189b48de302cc97e46ef9b8e1b8a375caed15ca143c56a429d853a10e2373c5470142237c0d446e384163b1a009c3a90026227a36fc1c70b3d1b766838ce68daf150c9a646d59a023372369cd2f1542075c62e46d1818a0e82366c05307751b1e1f989de8d8302bc03b463b8a8618ec1f846bf892a29c2359cfbf1fea0002355ce431b8e16ba339d049009e46d404b8465016e3daa31dd0c90c610cee8da8464865b0cb419d4341879e232a19fc11d19890cee19d833f068218de08e8a008bf317e44a945cb8b963bda29dc04d00ed06ee0dd853a8c6305ec0f5859e8be318c420285f08c633dbc20990e28c3f07c4795461ba15e11aa30cc0c9208d18267878cf0869319bc35783490fd508c61188411080a102c87b42318462101c20690f481cf039c15042758c02059413a4607a222319a2eac5d51a8917e64f781d7133d03b607682a888fb11f44cd45f188123dca2f1cd350aa2343a2eac5e71a7d147e045910e8223044480c851e839b246c0e686f10a9634422e6cbcd0d09085e06c821685cb19ec17285e28b97103c7f245c78a423e2a186d35f08220c322cec95912c9164e01683e88b234c642de458b9ed2103c86c4213842604842f145818a8e11aa2bfc5c70b863d722aecf4d081e42b226bc5911bad12b6209840b1ead07b60f68f58875b3d6420790c486534cec6878cef0a06326a0f6c4092181031605a80c503d903de194859301ee323213bc3ad04ed0c362e5830c878f121c2cc432187b6129a18bc1f9061615fa187c2b50556238a169d0c90b390af60bd92188453142c4ec41e980ea127c21941a3879e1572092d26305ca0af208ec1e9023a28cc09280cd0452162c16985a1175245142888241173504ae9cc872d0b6d049608e858b17820b4c11481a30be22ea428780370d121f4c39d8abd06e6049409541a384520b4c08e8b9114662f040eb858b006e03348a38ba901560f6c1158bb1042a14240d192a9095a2ee2169c11d174108ae6c985972426049c09682b4845304745e4418ba3ba2e9a08ec58b067e062c08e8669006e033417182290eee465c10a81150b2e282c08f8ad68453047456641e9867e162a0c5caeb023b162c19f811d0cd2162c01b80cd05c607a42d5818b0d0a465c3e887dd223e1dc4114811f0b0233c2114c83f0cd200dc34287dd0ee21f443aa911f0fa61d341718aab05ba3dec1c5921d22ba0e34304860705a606bc10087088317162c08e80cd03d216ac1718669006e062c52c41e9819a0b8c08e8669006e316c8cb81e9153e047c67241e98cd200dc34287d10eaa1f4c3af80cd05c6465c08a8777042a151c050921b153e07a43e0904f07ba08a46488d051832142c1e342298caa0db49a4831683d319a401b86850fb61eac3e8911f1a5a17340f4418b8642311208ec58b067e047433480370d0a1f4c3a6818b019904761148669006e1a143e9874d019a45e408a8777042a0b8c3e887550ebe150c91a87c109ca32f41f08a7511ae0c5c656811d17e908a633480370d0a1f4c3a680cd031632f43348c3b006e1a143e9874d019a45e408a8777042a1f6c3d585d514ea32d463281d71dea144c43141e983ae218c77a418b94ea4e7c65040158b2e0f6c59a822b002904ae114830f0316194c9754125822a04ac09281e909ad062e1148887061e062c3298e14858b0b143e545f1825e17861ed904e8bab0f546ba84e085ef0db49a482f705cd17362e68cff0a2631e22e6c50b190e48cc64a45ab9b262cd41c7939a8b43364c1ed939b25d20e3a2cac36d05ed07a61de81e885ef0bdc140915306ca00122c7c4bd268212c22c5c9850cd200dc4ce86850fba1dc43e8911f1406160682c8f7a862f156411783168acf087c2de43678e220d9a2aec49f24961a848d483b907e1156e2fe83d5086e098c2df455983520a049634553929a426c4cc42418bfa09020c6c025031906c601381b08273136409c40658bf2019227fc0f30d81113e2d3844e843701f410d42a7897e1aaa124c69b055218ec153400d8cda00320acc67702b1085e01d82168363006c12440038362000a223c44713f90ade15b881c83d3221c0f442b3a10a0aca049c0931aad13de00e809500ae4122267c09507770aa415382d7051506460c8844d018e04f41dd44cb8a1627721e1c51113a90ed61da8c7f0a0a31ca1dac50b0a22333a1cdc6b926f50de699789e8806f00dc1bc833f13e90de62f384ff0bca0de47aa931b044a2b321bcc4cf1985090624f858081a748fc92184bd0d7e14f41e2844c806f03342a984ff01a6) (ReplayFast.packedGroup 6 0x13c7ed428f87f60f62143c11f146109fe19a8aba814f03640534237804a00ac1af422b86ba4372113d3210885081e1c0856a8337147422940fd81fa066c37d8ada840b14742b740f580ea03d20ffc5e713ed07b620984ef0a2e19c2083c1370266041c26e41d3865a04ca0e6c295040d065e6e08dbf0d5102a62f780a881ef1d2c8bc40e1889e089c14740a98cf21964349833d0b4a0f7c399865703a6081435d4013865a0024112848d0026376432280e101521a443ab8137001e0bbc0a691a5205102a611280130b7e038432d800701520d2c246800901ed053601b8d470bd2326a07bc00f066a04740cb8c9a81c3196c0038225002616fc05483df1bb2194c3ab928f091a002419686a907fa024c3d8845d08c60eec070813700ee03dc19b89ab234a094438240f7865a0a1c07b813703de08dc23e8ffb20063ff477e90070846030207bc13703de46943a090071ff6400c7fe8efd0bd20302070c225002616fc32d80070d52150441583fd015203dc1a580e081ef0cd408e40e1844a1d5c004828f1bb212340f640a986e20b643d84013891a0894004832d000e196c2fd80a9002603dc1b88da30d520ff406e882b012a150415a81cd029a03820cbc1971a8d03de00985fb0012351c24680070cb603dc2a081ff0d5103de2fd80090026351c24680f703ff003c64d819787e6343a07bc197044a03dc1158013015216a42fd848d0012001c1fe882b099e07b60a681cd98fa07320cbc65b21621504003836d07fa089407b822b001217ec00980a90b62194c24681ed032e31f20f6c1cd032f164419a81511a7903de2fd8013015216c42468225000e196c07b91290882003c19681370bd6326c177901f04de102478640f78bf600240098d47091a03dc00786c7193503de00985fb091a0024196800701ba038609b85eb13561ce2009c0a90b5208940038013001e0ff441580e1099e03dc27e811c81ef16a416c838921ba0a2c1a286d081c30894009800f000e03741fe865b0d5202a42d885a90bf61234004832d01c2368c1c4846104fe09bc1978247068a04dc4d591a5201e402c7869023203e106406040e18026003c112882b0152047413582a9012a13f415a4013844a1104004848d015216c42fd80070cb6004c1ce80e106e2368c35483fd0a82118463e856b221643f4887840301ed03861ce811d065a0cd416a82ef234a40aa009c26b001202a424687a50b6216a4112801305460aa41b690dd04de17c2009c22503d20024054848d0e1218243d285b10bca0cb4003865b012a0ad407c826f07de118422c86a906e20a5c08e81970f161a243e98259066a0b5439d81ed0e8e20d40ff900b2042407c0228012815312341128009000e196c70a92130b7a0f2c13581e90f62003c1b88731052e116c22f80a9023a0aac9a9803101f203843848259065a09bc19a82d50e8e1c12070c5e5073a175c34287d1223e038435783b481c3065c88590df21664414137825901c20ea47cb90cb081e3732054c2250b7a196c003826b0f62484c2468009077a17ec054800f065102a65548d4706da003c1968c9b07e602a4666473184d617ec398826f0f6902a660480a916b51ed6112865b000e16f43d8836d06e2002408e839d06fa022c7f086fd1ef11cc6112826b0cb6001c2de87b1001e484c2fd848d0e620cd41774731844a484c196826f04b20cd416a87b5234a0004398900a8f6b1ed47e881f91fa91ed63da81f90dfa3d323dac6fd1eb11cc639890168e0b402c8118f0d0e0a403a3d8c6a908c60aa2003c64b0d261a6c00482251bb20e742de809d015a001c37c409d84d602721ffc22507750f4e05f854706da4b141e98298850711542b783ff1c860f8c77892b72469007e00f828286c7121c1b147af80364a723d1c32d019912b62568f3f08163d02256c40f082642521d6c4ad07591e7628e856a8cab195455b47998396097a3cacf650b6d1e4659a874327351dc62d285ef0cea49022aec55d08163d2a3a9c5f511711b0600b86c082571dc43a9876502551e163428dfd0cca3262189c2af06251b3602c86cc845b101c3c24207840e0cb4116478f86fa02b222bc4570d51007e274801e8f1b00b4270478b9ec210248684785882a3cea3c1c69506fa35b23bcd08d08123d0218ec6b50639164e00c85928edb07cc39a4767816a3a3a185c2af06151d762a38aca8913122430a425384a61c023abc3db0b7d165e2cb870086170c2c1894755a3ee0c1a3a3cde50c0a08da06fc0df212e427c3119080839b15ac0e647118ace1d0c925451f84060aa2173c4dd079a0b9a267c2b50b66133a0e6c1cd0a3d153e2a787108d7f1afc53245678b52159a3a1c65116ae06a239ec06305450d6e2a1835b03520f3426e406f85ea01ba39cc08b073a40aa39bc22b0e0113c605f844109e24e6a264c6790bde1322391caa30e462dca399c3cb07be0aaa396c6051a851c8e08f8ce88e431eec554465595b2047c506461b8c36129a153c10f054d178e16c8aec8a3f0e7428f44e19cb60f9c2704581841e039a19dc54706761602089c5e31a9501be263811280b701bc02d43d38caa0daa014c01700520fa49b1405b812a04b41ee805a83d3021c1e94021865a0f3c3ad80a1021a07a4010471f809a0fa236ad24f0ce1155e2ab86d48de71bcc4ea44ab8c863bca233c5c92179))))) (q (q (q (ReplayFast.packedGroup 6 0x32f2037c32d04a900761978181003a0cdc2c480538e02331200ec06f003a17040d1818110c20cdc18884bb0cba027434c854724c607bc38082350bf2014c0268243094e181c06a9095212e3cfc8379075084a042204ec4bb0302137a037c18104fa003c25d806f0d32138c37c831101da10fc05680a31bce0272076c38705b20a841549251008e10fc6b28d611ad202b418982af072e47fc6c4406f801e01bc13582a080df003c415801d0346238c2e784bb0cba166c13e8337030201bc1708169042501be33f815500de08ac195401d84fa0cdc300801d0976060472d401d801e068c0c0886104fa0cdc33f84bb0cba0a2c27180610e021a6464888e30876080c13b801d0ece4c3426b80ed01ce064c9f383750bf208b2145c18104fa0cdc0d182d502ca0a2a16ac67f0cba1aac471428b801e12ec34c8d8109c60134076427784fa068c33f865d11c61aac0d188e304fa19fc00784bb0cba09dc076801d040506060c08728824b12ec32e84fd024906060c0828a841f083c1ca428b84fa0cdc91f82870426151c27b428782aa074a13ec007066e003c25d822504fa0f8430b828723be138c0278380850f0cdc34f854707be331213ec00f044a20ac0d1800711c6169c27e830e849f0cb427e8132840716bc371801b0b01068e32982031bd6068a109c7011a81068e17582f105e60bd41018cbd0a8e4d8c0d1852502661622101c20305e60bd4109808300620f2432787071979084e175821105e60bd41098cbd05e60bc400783fe842712ec740854711be0ad2101c2f305e2003c36641a3801e12ec04a816900aa0eea076c04701da01da0c0c32d027304dc26d8482821719ec00d8213226a0b92078c4e704c21544231404989ca012421140e58a5e0dac7ed84de805b12ec74d802d09f5034e0668795132100b608584c7005a006491083a70b621382052c2871609026604c86a106e207bc35380a50f8212fc26080d30c6202bc03140d386e207bc35086a70b1a060405c8062814b0264350869b06e209340f786a7014a003c0b180550846034c2c6860b030206f407286a10d4e1a6c0528055084608941b8818102720c24087800f0cba379c0788329066e1b8c238826505a903c613284cb04961772072c1a30761034e35086a70d36029404c805508460dc40f980d3021e114c70281ef22860ec435086a70d36029408784532286089493e40d381321a841b881ef06da034c4788a5f0d420db406982650e7e26c204cc6a10d360dc412681f303de0db435380a5049e026440984b10ac209f410182a3246a0a2c015858681330fc407280990d421a6c1b8824d03de0db435380a50c62108c078801b0f2d0fc607286a10d360dc40f786a7014a1634211860d030213dc1d890ba81cb0dc40f780e50b1a0fc435086a706e2060485d82ef87b627d216ac649099e0ca46f384f105de0b52278d0ef09e215fc20a8c9089e3007c68544cf8c6e14b4265c1650466070487743f187aa068c65e40e586e21a840f7800f0c7502661b881ef07e2039404c43f18d420dc412681f3040606fc0f78095099618441f844cb8d421a6c35380a50845026604c91690c19093e12788a701e21e02156c64d271e492a0e0c1c1055a132c68285a11951132e285812703820ab42658c9118ca16ac56244cb80420ec665e88d707822b32010c3cf004107061d88505038233921d8cd0503834cec09382ad04821c2a093c557065a00dc26581150762049c28484cf042a10646964127855a049c47c81c11a09133e33387550199132e26784cb1969133e289850918f6028465444cb81420ec2156c2ad13ea26cc26589b110420f044b140218c1a00840a7447d8b6e3052231c54b15290ae625d82b881b724ec4ab81d712bd035623180db01aa3bb2231cf3f019e3f2a230d231182911761a589d088b748d413c878d032511061ed85e108820154211445989261a12221c0370d09108e08384e488331104380438980ae043c099927d0b620412116c22d071108de00c823687830f5438840159b26005213acd9309e105de015817684670e7413a42138b5a084a0e8c6e71cb50406080870c810b02140e842018802167204fcc6b243500465cd8c91066e004464d809f158a00241ed83bd09261e143e9873b0e9a31bc87c8a68813f1c0464d401199222e6c11985a5066e1e941ce809f0b7e080412c801104de3d3c7c28f5d062601141e0872e8023036400890c32146011403386db07831c9c1d283c080230abc02e90ab00760044198405d8072017418942018bca32442d2826b04de09648538f6d217208043e287d50f0a326a100c0c10c59027e2d2839d0f4a0cdc11285b3013e097412590e1092633246a3409f873a1e94131824b158e124c3c290ff1f3643343e9803b06620abc3a686d90402027a119cc910b7a09948af40118db21b6c8f68727046600441e043fb842a04542cb43df80261c021dcc4931bf90b4e29b8cdc829f0f3c740849f24960ee40a784bd1b96489c16940158a8e00521e5c5e915390ed66c184091d650e6624981ff1a8d0e2684784091e890e0677286b886bf399c93e435d820e1944958433d897a14d403092391fb50ca633a875283db439c81f8f771fbe07b487742ef88263c5a16ac01f18f50ad605f8398852f17841ed8547025a02fc2d58097a092025c850833a852b) (ReplayFast.packedGroup 6 0x8ce0088c968303150c0c040118f46004456282330e9a087c6328c91173629a478f939f07b631ba119c7e905ba3272008c31100221e8a10fcc9b043e2b143d18c9118ca001c0c4811c84571ddc1fd8f18843f2b146488c9b065a23246448c6514d208ac3c88c6e81cf0a0410f80e68457451c0664223819a0b4c54b421b84c609bc2dc40698a2201a210bc32d1561068e39581a284231514014849f0efd083e881910d0a4241aa105cae70a1e2b5a0a9c01f1a16008e0a9802281e303c4130854f1515082603185cc8367118406641538b86119a085d0f10af6422a003c545000e0ba2031c49300c60704344406380c600742498dfd15de018c0558063003a124c6fe8ad080d3144c66e40638412116433284930d1237f40318ced0a2232640848d3e80c7124c3448dfd00c60cd41e14063a64e124c1078dfd0416082403189f9001e20ac22c866102a63e0403488c10aca06cc0188245021506ce0d9870080c7083c2498dfd04121b1411b892900c5083e00482088417124c3448dfd066a1bca104c4931bfa2bd2101c63d0cb6204203cc0792499000e03c800283c701e46f441d980f237320e9c0792515069e03c8788834b01e48aa41a380f21b2a0c9c0790f91002e247800a83130c4400841818e860b9c26f415999a62a3c0aac11f053d04fe68b8a93228e3352092cab9140e3c6408f811515a602843804109844a094a082c125020a2b8c01b8109190a243c690865b027e336438083d1152a159c381811f228e141478c8d1b13ce33f45de81b302a607620a5c11f060e051c8fb413f9a4232c40848c85121e0f542b387430eb5042608481259a520d2c4f3410995c604241968b65152a451466c89e71a42089439b410993ce04241a58d288213348448785110a26142c66c8d1b19fa106430b821d06b504161968b6481ab42dc22640c58d3a1a941d08e1081033adc380407f86d24a2203ec0c503e901ee1ed85bf22be113c19e867280f3020403d8387023a01e403e807f124224dc1dc87d30e2a1d7c1aa88a10d2a0bc406a8857065a041441f88e72386007459a891711ee1d0c1e09261118e0fcc49540d58e02020203dc07b0102110c04086630cd2035444a407b9242215c3d187d30e2a01f403d883f23b2069c08a88e7002a2352082c07d0e2a01ec06691d9107d035619788b4815304dc32e919a810302040a58800810302a4499807d010201ec09f890d1092035447691b30f5a1c6c8ec8827068621da06ac933021204fc48e86b5109202a4486810500fa020403d854301aa23fc25c8529034a1eb40e7871b034e0454092413f821202a4499807d010220fc0aa890102b233740c087170e261d648b9852b0a4e14a440488f30a9218bc31a8677003a13e4445813f063106060848155107e01f403d80a9034e04540ac8cdd122200544684159920224cc03e808100f646cc3d6871b23b2206c1a180cc82ab24cc35a80a902aa01f40408907236614ac29388e711ee152400e833882ab24843d6876512661ad4082807d00fe0d54450836d07fa2352084c83f021202a4499807d010201ec0aa890d117a470c0eb8713034a45cc25b84b90a4e23b447f854925710556054807d010205548e1871322e647d448340a9815224da0a5c34b126502a6054814b107e01f403f815523861c4c90183551141055608488b4829704240548933020a01f403d807f107e228448b835503121d8c3b288f70e321fbc33686b10a92235418e80cd23b20a3c47340a991aa042445a89330a8204141b68f870152130c48b88f70aa219b40aa40a98152052c2a489330a8204141b68f8702a9052e4998541020a0db47c3814b0152055641f891703ae470c389871b0e32447c3de876f0d5a174c2c240a98cd619bc495893300f2223c054892082971504499810506da3e1c48b85511e2223da092c54326e618343e086110ade1664297821a82130d1c4994105a4ae203a076cdbb1b6a188c6e140d1802e0c1204ec0cd0b6e2642041c47d01990016002801d01560cfa002ccbd058a21843e5809d0976001421f8455088a0afa002c01d013a32f416288610212052c2b28005001e185c05f808301a20f4c2b181250a86047411980ed06fe18da076c67b0c2e218425d865d020a078c17c80ec829732f43e5845f10c212ec15f4109803a049465e800f0a861974234912d023a0422092c6950f1d04262a182c50c2e21843e5809d003a003c25d877d05761ffc7a386970212021c05c80bb1d120c6a084ccbd017e027400e84bb0cba0ad4037837d046619ec105820e81db007400784bb0cba19ec36482fb04120fb206ac00f01ba02748ef81588147099421b409d813a3a0423b8cbc813b3a041ea8cbc80df00c414d93aa803b12ec33f81a304fa00747a8806f00b20274325824f074d027601281a304fa00747a8806f078a016433f84bb0cba082c377887b02aa0b348a580bb0c26052a037cebf24421a6402a88e300de12ec143887a804b0cbc7a8865d097619fc0d1827d003a009419b809d0dde1f2c471820b2202098c0f784e704ba09940b2874121263d14847821721010276196821103de098c1328d5d013a124c2fc409d84c63602012c01d0446068c051809d004a049204ec0a3013a151c0d18f5105c2237c0e9886081470074325867f049609942ef401d9ea20074740809d84fa)) (q (ReplayFast.packedGroup 6 0x115422f8e2d1cfe064c6d34089801601ac2f28d9100b2023c352808785521c04122407d80b201f46b98e0b08aa021a03ec00b00d617946c8807d00b2021e04786a50552196c32e86f50cb2197c70687010caa354203ec3a908f201646af808f1ace117c6a6809103c21b92035c00b0bca0044035824f00fa117c11a86fd06b101f66b784251d5d01ae00585e50cb6004432e83e3061901761648488808b196432d808f0d4a0b04150803b806e2bb2014c00b0bca016405e400b801600a432d84991979002e05c80290802011402c800b1daa38c42148eaf0412072401c808f1d0e0cc436c91e5074a482c06c86390c7e0abc02e80b103a60c4476c80f91cd63b4c27a847f27a2069473c81431bb9002e05c80290802011402c807d010e10a401d80cb0016026c035808f23ca47b404680890eea029c71e408d9c3a0664710400b8802023c05d86d923ca47b40058e231c3a023406c82b7059638e2005c401011e002c044ce411cf60e940f4400b88021dd472483a522421fd431983f91c9a139c72c84810112002c72f40cb80b200a402280b900fa096404340bb811e4a541988e02813703cc146406b8db201aa046c4011c560e9489087f50c660fe471684e71c66120404481f5001638e2043c401011e3a3471b80d90072019c36c86db1b6647b48e087751cba02bc1638e37011e3a34352820d010e03cc0748e19055236bc6ce808d033a37da043c08706c63a8c0e18edd1bc204646fb407d805201f402c85c1008a10dc04784010d4a0c7c1388d850542026c0c4407d8cb6196432e807d043e01f40ab863f02a24e4c1a2811c80fb016402280290b82032c252807d0396097c32d808f0d4a4eda03ec0290172011402c808f0d4618e434e86590c7e13d42cc807d037a071c16380bb038203640458e908197170470740b9805202e46bd86390cb218fc243849d1afe13d409384e91a1d02e60148d830852016402284010bee383c6c38259029100a602280590cb6196400882110c0217040a08d7b0726357c6bd808f1ace0044351865b0d4a196432e83e308be00a41548d4d0172024424d84a304021ba49c0920f01961dd41638d628283196c32c8059042218042e082110022023c32d865d0282067c0ec42119b06067c76a41c584b2360a022c1c5008a10a47524045808a22c40e2406b880201aa104c4010b82023c76a8d7b1d0e10a401c80d91d5e019c1d286d923ca47b41fc84811db2174472a81e983f21e4a0e2c0450b820164047865b0cba00440a081c51daa35ec0ecce8708123abc1f1845f1b5a0c5c0e4c2591ca907166b5819f882600420a0cd5f082638c205cc0110cba01a457440af814e39c2022c0450cb632f2022c059011e196c352865901720aa422f819f0c7201141ce8059011e18fc2008ea509ea02bc12c80bb01b20504748419f802218041da41938daa02420a4cd6f1abe02c46b14141811e39ec71180b11c81033e04780d9019e367a05ec08f04e102ee200839d00b218e432c863f085200ec27a80670db2479405d808b03820adc72a40bb9db23ad476f83a51ba502e632d8aea815f0e7432c8d7b04a2361a03ec08f0cb607a457540458d46196c32c865d090e011405780b9017602f4108870112690116752819f00fa016401d865b0cb218042008045039236dc6b58e27011e1a9434e83a11c0e196c32c86010802036403386d91b66190474a83a504b2391402e82b7055e07641888ea901f238440b38dd50326050428084791be23a6429881c50fe605220e4ce9f1c4e35ac74a804309de036427383a51baa072412c8e4500ba076418880f902c101160478e76807700ec6b780451abd01f62c681f500fa0d14176419f8cb6196475284290c010166132824b0cb218e431e85df00b2351c1ce80a39c123b3a02cc0a3049618e4132863d00b2177c12983bd011e196c32e8037073a3b146c18e8d1cba3b8c0cf8479075203642e486090d7a1004288820907c61f4c22f873b1b5e1344113827a80171a8c34e82cb03961b7c00540a38146099400883b5046e0044127c41f049d08de13280111ade08dc75742538cb619741d9845507d509460e0808a849f106c6bd4237884a1074759403b807600e471542359b5e10546a6421f85fe1b72047c26b011d06266c18ec11b5d055e32d86591a81023e047865b0cb235040e080371da9023e047863d0c7209ac12885de811f09ac04741518cb619741fb408f8cb6196410f85e3043e023c32c839d01163b8a047c08f0cb2087c6a381890cb618e431f816502ae09441348e11276644cc12282f902a213e42b487e31c8a17147544157846a0b5c16d808f031218e4320863f046e032c0ab83a3267a1f8c9aa42378cb619640b28269276508d632d8659043e2bb2047c21f0312196c32c863f046a059411b8e11098a091416d82d7011d091632d865915d908de32c821f1a8e196c11a85d50cd605940c482cf00ea31c49d982f9064e4b3c55f4235846a0cd463892691d4908d627386a30d4a1a74119819700863b52119c65d0cbe04da10fc037073a3b8c32d8d3b0cb61cb20c4c65b1245003617184b506061d2c3a8800d0f36134a008cc910022087c119832d03122cf210fc2330992087a119c21f068e30c464e8b9b0466087c11a8ac11342085411b832d155d08de0da861d1cad08d611980091921) (ReplayFast.packedGroup 6 0x2b242f681e70021011602280110bda085c0348ab9140e1bfc5694045806e049410b404380760cb401b8ab904562ac201dcbb715ba00dc1b8832d16be0b8c08281591e3204543808547243633d446c8d130d6e44ac3e04035829e0282014c3110239002e3a5874d223e1dac1a986ae800718fc32e86590d3a1a9431c86a30006002c014803500ea011421791cf008600d40018045085e002c8e7807500750116001826f006a10c40018035085a002c8e780290d4618e4352869d0cb2197431f807500a2010e27384fb008604d46e18197276a0112028c003006a01d4216800b239e00ee01486590cba111c12b80a2806b00a400580030c72196431f803b006a0144305816d239e13ec12b81c10146351a028c00b0006196c31e86390cb200d402c805102c9016600883bf005100ee00580030c7a18e401a803b00a3095c2ed40298052023c743800b1db2188476a40458b86351a01ac00b000618e432c80348077002c047865b0cb205947718e8d0c463b3201ac25b040500a61378002801719640148a01006a000c35186a50d3a004401d817304de002c6de8411032d002e01493b90076000c02c808f0d4a0144154834501c60a94022801100521a8c32d869d0cb2002c7098e9f03aa1664369405984c6000a028c029048900ee014803b00050116014800302ea00ee1318047011e1a9415482448053000c01481750076196c4fc403b8c0633ec01d8003005205d432d86390cba18fc27a83568077180c2a4803b006e37ca01dc08f0d4a000c014826301d606fc09082a10cb62bba014c65d0c06197c0148549007601446f98de5006a0112028c0450052000c0478221092601cc0ea80750189011600885ed00760044022800304de3b52022c50b008500ee01d801100061a8c352869d008a09bc2f68196807700a42a4865d0c06000c35186a50d3a01146de803b006e065c6f9842f0b3e1bca01dc04500b2000a014c03b0c7218fc014804509ea0144022865d0006196c32f897100b305b46bc40518006196432e80f51b790116001865d0cbe05cc09b40298076197400186a30cb618e432f863f002201a40148ed31d9201146a48eaf19ba0334026859307d2383401784f51b7a021408f80f0808b1974034865b0cbe3b246a48417044500a6014800280771a8c34e8598806b01d4001402981de0c92005c5030085000e047865b0c72196432e863f001600d401d80510f66017403686d9000605ac01482d100b2011427c821f1d9237747698475036e069a022c00b007601741a2800302e2016419a811d008a004403581f11bf101ae32c84e7032a010c1ce808b1db10166014805d000605c40e78345066a002c32d865d0cbe08f42a480450e4621740528ba6808b023c0768e351b6d00a602e800302e20d1400586590cba197c62280591b763b240228f08800700d431480290076002c001808f00a21ecc03686e10e9200d46dc8e50800700ec008808f005201ac13885f7001601443d9806d0db61b3c36c8035000600e410c81f90c523942001c2d11bf638bc3118003012101ae005803504ca189c3148ecc80bb002c02c8233092e36ea02cc6290069014601a800b0c5235da01dc00b007635dc2058d7a8077002c20784131d9100d6005808f1d06359c01a803b0016023c6b3865d0cbe04dc19a8115011e3a0c351865b0d3a19641a2816702e23a1c6e88e030b3e06bc3a2838b019a1dac3a686d322f2062a01dc08f0cb6197432f8db512e2023c6da803b00b22dc201dc335011e01446cf8db500163a0c6b387b300761b646d9865b0cba197c3918a7f174e0684701816b068a3a1c6e88c4510fa2172028c08f1b6a01445b84059808a3a1a028c08f1ace002c74187b300761b648f680291c82196c02c85e504e201442f38199039a398a02cc08f1d1a09940608e22808b1414021403b80da023c01ac4211d0d00a6047800b0052196c32c803504b23b3412586a500760a846c28335073100d612c824b011e00a432d8659006a361418f833507323a9201ac259011e00a4352824b054200d401dc65b0cb200ea01ac08f1d1a188c1ce8ee2805300a40e28259011e002c02e8035005217043528ecd14d60164125804480bb002c02e823f006a00a432d865f04b229ac02c88e91c6e183c057405d8052071202cca6b086a0042022c2a91c6e382c01c83311d8a076c60240358052002c0478e8d1d06359c20785f7002100a604780290016189474140298b8200a4315800b0bca10540088435011e1ecc01a8039052211ec36d8eb92382382c3764035849638ba014c00b0c5635da005c00b0bca01ac21b8059006a01140148ebc808b023c3528e0b08aa021a014c06b080200d46bd808f1d0e0164718803906621b648f2802900160ea42f981450b82017476c4035806a002c2f28d9100d500d6046823b011201f402c800b00520114067809b0162365c01a80a6816308ec0228039014f196c32c85f30b82091c19a81fe813701640058029008a01ac200808f1c4600e40fb847b09de17046e88323048d0236044807d00b2002c0358029008a100411085e5011e196c32c865d093e117c14e80cf03560234711803903ee139c10f408d819e02346cb8479006a078c2f981f70562170427480919c72389c7358e32811b00e419886d90ee6391a044c07d00d6100402c808f0112))) (q (q (ReplayFast.packedGroup 6 0x22e0018ace810b000c28a40818006146a03cc0030a3101d60018aa880db000c62f4063800633ba02ec003179d016e00189348093000c68740458006308201cc0031a9500560018115002a1c8201bc3450053000c500402580062bca00bcd41000700a400182750e01000e5758701002e089401480210022011401280a70452124c188824b04ba099413180032096057c8774003805201142498017044a00840088025014e08a413182651f2a3b5c01b82890132000a00bc05b005200e4022804900ba0cd400b405d80520114188802100221cfc2ae825904d60eb4185858a802f00a42a38039002e01e402e80450926008401b807701d6167c2a9808a809300e401480450926008400880a70092172c1378fe880930cb401480170a8e108c01c807900de01740228021006e020421f853d011900e600b802900ba011403187d90f0e124c1888021004a00442488049077a18440538229084e01b47f48fd104b209ac01c8fd51fb207e4755831280db00a40108011008a124c00b802500920ef424880630fb21e1c02e80a704521bf4213405b80520114010802503810126014806d0089005e01480bf00f201740228021004a00442a38037065a006c00b801900b60f7404a836b04520124236846b09ca0924186848500ea02643bc825904d6154c39e84a3020216643cc8d7c80f300a402280af048619f436180a507ba0f2415586a101261a5c02e8493004200940088037065a02c40538229017204cc74e80a9020614b46a780850552184403c4085806e0b3c2b6899880f3090c29685c105420b0c1bb855d075a162c256846f010a01e205cc029008a008436180a507ba0f240578243014e017403187d30ebe151c19684e1062a15649638273019a39944c840b18052011405283dd0d42024c01080b0815f00a405283dd0d42024c02e8045004202bc058c33500ed02be053802900420114012849300221a04114860100221cfc7ca86110dfa3fa2053c029066a0112052c029008a151c196923f09ca13dc19a8106814712f4003405d84ea00a201bc32f00520114380402980ba274401480a3021200dc008805d0f4614dc4a840a393ea0176014805d068a0d3408e405d866a0172014c7a30052082c051402995ae00a456689630482004428880a30f4500a656a80a700520292053c7a3023e2822014cacb0d021bac4fa85110022079c014827e814b3cbc3d1405d82120172046c0630fb61eac2a980a5003a0de40888583011902962a9800707ee27e491b808c814700dc38e40a1861a0042030c061000d026e2998006812f12c4003409381261c02048c1bd0472147a047c2310021023662a84491a61022e137909c81130fbc2198010810f0f2c0084085835e06b47894081857a167a001c0031d9501fe00183b680fb000c1af407b80060e2203ac00308ad01ce001829280df000c858405180061aa2010c32d004100d67808c14804300841a5806e80430cb403d80731d02008402884a1248600d41bc8007079e151c08886870fa61e9c03a407b806a0f3c2a384dd06ba0282028ca01006b01ec0398021079e02840968051067610f401a854709ba12cc08a9243000e3a0413a81110a461ea48b68b8480f70284097805104ea2aca028c547079e4d8c1c7856701420454097802100e63a046a081c100a2386c0664035a4860f3c03d80a1006a492c05f810d0b2a130404080c280f7490c03983cf0a8e4d8c03e807b00fe18dc050838f0b2a2bb203fc32d00fd0206098854726c604a42ca809680ff151c03d807d079e01fc050842300aa013c7728aec80ff151c1e79363248602841c7859515e501ee9218e810ad60cb403d83cf08ed01ee2a384d50bfa01ec136407d8006151c039807d2536047203ec0731d0207ec2a383cf26c6490c00386b9038200dc34187d30f4e01f4088807501420e3c2ca8aea80fb490c2d0832d0bc2151c1e793630f5e0a9c824804f052a0a6c23b807e80eb0de44f491610922119421e911313b101ce19a832d00df0f3c2a3806f0032108a037c32d0142151c1e78133009e0d0485b846a80db151c1968335084501ae08786d680bb089402e404584ea0112034c73f00210176022841900ba04741a289d080bb00dc0088511023a0cb4066870314663c641a2918a80b315040034045808a0472028cbcb177e23645d74045868a27d201dc5e90021001e4f2803b0696001c570403b800e00ec02286b51a4d011600380451a3e001c0098cae808b0d2c4f240438a8a1102003cd1d00862a4c0038cd509261e8c01d91450296144410a80110e0202041cf86510c8a169c45d81c0800f0cb4066803b028e001c4a48a8f0e6e085401b86850fa61d3418381150c1a0f6c5374007800e011456485a112b9001e56e805113c62414655839105e6018c3ee8007189a01640958c0c80b30e44015801b017e0bdc140806f06ca028422d4051800e00a45db4043800e047201dc03b01fe010a01dc32d019a041401d8a930086001c0288c4f05c6075c8bf874f0ed2085488f89a10ef63dea028c0430696278a01dc03b1771010e003803b023a349a01dc03b066e349a01dcd17065a2b7c066810511b233e400e813e800f0cbc1a38d27065a03343808051008600ec003813e80a3010c01d804588961c02021c32d008601145588ab9140e2b4c171815512ba) (ReplayFast.packedGroup 6 0x8746d2405b818a00bc02e801b018204bc00e806501b60f9c039808900b6129a06dc0b300ba0304097801d015a00ac0b08065065a02d406d80b7021e1ebc05784f3003e2762087c4a3021d04be6d280b3016a036c036405d81e602dc097801d065a02cc098811d03ca01743d780ae826302b406c412f81e603ac05e8da5011104b607380f8817b030410e80bc81c3039c05592f0812b03040704017802e0252035c01700d504ae00b8d4e8253005c98140038ee2000a093c0170aa5049600b81f28243005c09d405f80be000a08ec3d90005046e00b83328233005c1264113802e23ea088c01709fd043e71f8002821b22e4001410991ba000a083c0171c95041600b933682034b4c00140ff802e0d8207cc691000503de347800281eb1ad400140f18d16000a076c6790005039e33a800281bb005c1be40db802e0dea01dc01703d500b600b89988003000c1a580e7202a036c812802d04ae098c806900903f203740238001007e00ec3ba40dd81ce037480a40db8006408c2ff826f033e3c2a01fc03f1d5500b60018f0b005a17fc06d40e784d609a401640dd800617fc3139024805b10e401640138026270206dc19f2045036600b81ee80e701940518073015d020600b899c80cf019c3d0808081930a6c14081fc8163031c05b80c9090e02c206ac5e5001201a2067c01703e606fc02e40cb88ba000a062c33700050236359808d02363fe2061c5ff000503062fd8002817b06c40bb40bb8c1603bc30d40b185be023a04ac36d01b5016602c800680db02c403680951ee502c6871819f1edd02a6001834701b5027e032815d260a137a032c5470a86027c03280551595019600180a9013e151c058806900ca2b2a058c0030d3e02a434885470c8a086c04f8aca8153000c2fd80a8815b0d2c00140ab8bea000a054c75d013f000c2a3834b013e17ec4de409f80060d2c2a3869f0d2219141d589bc812309bc04440558006019425340538d1a000a027c0030a86014c1b6837301221394211924b022a01540278647117209ac151827301a50246177800300a60dcc2a186b501321664024c0e500b60122029c0030d6a150c1a3805324960224051912b0eda016a029c003068e150c35a832d013e11048ef83cd095600dc02988b900b602b42da824d03e6024204fc003068e0cb404f80a9066e1e0a054c00311721ad42a1834701ba01ec057805b03e61cd41c2817b00b9016e00186b51c7e42ec02d409f80061ad42a186470c8603742c7409b8cda1ac42a48555012d023e051809a81174d9c02d4073a4fa1372016cf0b011e409200ec003069601cc90d869f262a027c33b801d005901ce1a586770572007619b801d015601ca00ec01d011501ce196833700e6151c1094073a4363afc7a8813880b716641e3805c8093028c04b80072496012496a40459f32171c79a40298052425c0478f3e8053024c0538f44802f0d1c00140098bca002c00486751172008c00b80211979005e0398487002e1794004800b0cea22e41108691022e129c141869f0ae6016c1e480290976027c022813c80e71794004800b0cea22e403983470c3d01ce039800901520d2c00440a9868e1794004800b0cea22e42a9407380124ae403980090162025c10280a881630d2c30540a98152023c79485211e7901ce2f28009001619d445c84a7022e005c039913f0056040c0e840a9811e3d0a039c5e50012002c33a88b9022e09e41419347013501160228072802f1794004800b0cea22e41eb83dd094d002600b83db00160024045409b8072026a005c00b0152008c058816480d74cdc30c84ae80470f54190400b8016008c01083d5066e2e7a011c00b015200ec25383db066e2f1a005c0a90922008c01d84a707b60f241ee8d2b00760cb45b683471a7e3164337800b22f2045498384e11a16028c03585d8804702a41ea802281730454057c0a30072137a011c0210e1e008465d80210bca122c24483110de20d1c1c182e3198218141a4822f004502a605483d5015e02e4010870e817302c42f2805f022a0d1c35a8543017203dc88f82dd069627e205ccc5902fa34fa057c0a907aa02bc19b80b18042084a057c021173d02a60a6834b029a0d1c2f2832d00be22e433c86610076266c4ff8115019a260c005917880cf1004033408588020212040c401010100462018010814f103400840a58816004204ac4090021024e2078010811f1054008408d880e004203ac495002101b6202801080d7141c00840638a1a004202ec51d0ae9016e28e857080a7147422840078a72001a024c55f000d01160c78006807314fc00340378d26001a01ac48501a900a62b992a30ae1009687784ef207d00561168010801f10c40474005806a0332001c029004a000c01b801500920014007839a802b01d401b806d007219b400a8053008a1ac43f7812b0f45014e00180290a7e12f40128017006e016c03786b9065a0174035805327360394133405d86da017200ac4e7000600a429f84bd004a005c02d8549011a00541b6805300bb16840c0836b01cd014e0018029065a0c0200ac0030052152425881790f4601140148017004a000c7808015032100a6001801700520a5c0294003804a018c049805d002e000c03a916d273e1e8a001c0390fd60b74004800281270cd401440038006351a046c0030225)) (q (ReplayFast.packedGroup 6 0x41bc83e8fcb04ae005a00cc00b014d0046004800b04c6011c0008023001e425c84090731f9e0044847853b04ae02d483c81870c2a427a00bd075055e07e401f92b48003002c0048023002a003c002834f099a02dc06380ad009601dc29d9371008e16fc00c803302d2018489f808d094e016c043800120d203f484b400b80ca005426f8009001e09a40b9801f0ab6008c1ce800a801302b400e832d00120054032836b09be1e747ed8065002e002400a800f09ba01a406a80270089005e0078439002e000c00780f90c9203b4010855b000a1bc40398aea802f005403284df0042002408186f1227d00260078017011e002421b83c5006a10e2004c017011e00e400a802500121374013c45500aa49fa004c015001e138c0048282804b003c0344017801e005c0588069001e10e200bc005003a00941b683af0ae6005c013855b015a2582013c00f095201a200bc0050046003c0108117015a005c01440258072000c002869500a1008e00a806509ba137c02c8036802b003c0018100801f02b403280c1000a000c0378960801309b402a4005818a02b400280090aee0362004c00f0ab602b40168005001200742bb879d015e00540568115065a02743a5874d223e1dac919811307190056007801d004202b44dc4009801e001406e80c30af2019400180f9002a191c00484dc803f0194001842f08564ce407c400f800a15dc001801d00ca003c07c864701ce137c477801f00d205cc12b9371016a02dc1d786150055007e001800f01f2019432384dd000a15dc06e801d00d6002400ac10b21dd003e00e80050aee037400780150f3a15e402680ad003a008c4ec401580ca00142bb80dd003a028c057826f004e01ac04b808f27c604f2007c0dd04de01b2002c0dd000a007c01d8025099a150c017800f01e6163400a80af09ca1f04102805700ce00c40294067a1ca43b4290906280af06e497c405380f21e7c6d9819f1eea3c6c43e8f04802b00dc00a403b803e037401d802500ae0054239800900a63ddc0cf90ee80af015c02f403b8036009600e8005015a275a00fc01d000a008400f80250036329a012c0650006016426e8647012203e200fc00501ba030c0328003003a133407c864709be1374477803b001210ac877903f1eee422c04280d7035e1e7c0338db32705001606e8003003a0014012807500ca007c47784e509be10a4080401f80420074531801e80eb0134002406b890e4d1c9f18206809b007401280dd015a027c2dd801e804b03740268009004a015e05680c113e9014e214832d00a603740018543078e0ab408a80ad018209ac13280d300fa09cc22f82a312c1009600e805f11de0092026c0dd00061834925864701f2030c00ac47300d9001606e8005002a003e03d805f001e015c01b4015800a037400e802f002a016400f8027075e00c60ba853a802b019400e84dd01461e7400f40058f46006c60a80dd099a0bf45c18015000a00c4026817f0306061469b8555013643b484490eb0fd21d340d980830082048c2be404da0c641949cc855509d613b43b09171178900c600e925b003d001600d8097015e05e408a80048037000c9b94015803a1e742a482fd1a6e19b435887e90e9a02e40414003800600842ad8cbc8017049c06f40058af20012001c69f01ea02b400180470176000c13182690d4202b402382a90d82095c00e80c5013e03dc07a800f0a76013405a80b7020a0ebc00d81a90c26024c015801500164d5c14282b2802b1a8434f80bf08d2077c14c400b81ee02b4001853b00361b0402681a9065a1a7c2c74003802a03d40058003015a01d407b8127005100560058003015a01d407b80f501e24bc40188127002900c607a869f094e237c05f801d022e4d1c07b83dd001211540188315011e040c022400b803a0314056809f01ee03d4034806b094e0284005845508be07b203ac0ad00e9000e07b8003263501ee061826f004d016605680d900af00ec03284df0c8e030c086403b82e2015c21580eb0242025404b81bf0075015e01b8021078a156c06192b302e2008402b80ed0c920444079801d065a02241ce81710242058c08c87af0256091c1b3802a80af0434094403780ae0f6c0b7832d02e2049439a809500d200dc029807a80af02240b7805900d2014c196805702e2026401b807e813301640b88095803a0364067811c80b302540b784d902e201940798455001204440908059008a1ee407b80510132258204ac32d09b205c4032858e811302ac044409381ce4b8a044c0ad01ce03e403ac0f501b101ce1b680fe80e3019426f405d81ea1662017c065003a06ea015c0dd02a5009e01580a5004d00ae7b8819f21d1009e0498f728037009c00d80ef005e003c05e871e804f006c1968027005602ba013c027018249c202dc0750d7d009e0138e43016e006c0778065005e038c0cd8468805701c43d74027803603bc137800e8037006c0628104803700ac02d802f004e006c0648aea80570304050801b065a00ac02e83e500d2129c02f80ad0265017602e80270056025202ec0a11c86369400e806908aa02cc05b805d00ca043c2b9808f001200ac89f8045808a067c107405b815a038402d807300d203a40508107016600ac0ad80891b4a0a0c00581ec811301a401780a1017a002c01a81ec80e7016c050801d0362) (q (ReplayFast.packedGroup 3 0x204196800113a227b44e0813701b2469408d900706a212340314003865a25340628003019a047c4fc802d1302479c00689e902122762001c0cb0003000c007812d000e008c000801b002a492c056860b003a0014196800f00be0344027804315d5001e0118001003a02b4002832d0a86012402e40058046000400d800f002a492c056860b0a9a12942a1855b003a017c1b58003078e0174002832d01ca04cc003808b031a2baa000c015001200040b98070800300040058009002e09a40084017802a11cc077860b0b4612a2008c0090016098c02380050006004405486f700dd0046004800b04c6011c01180110032) (ReplayFast.packedGroup 2 0x32d000a00040558003015a27ca001c001000a03140568981000e18142f28005015a0334001802c800f00146a14003807a000c0da400581820002001c36f05ba07e43f487eb0e9a1d648bc921d008203ec10c81a30e4a0fd40ee4001815a258c001800101ea004a000c9630006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32114 : (runProg 6 (evenMask 217) (s32114,get4 s32114 0) p32114).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h31 h35 h46 h54 h56 h64 h78 h84 h92 h99 h108 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s32114 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3983 u12 12) u22 22),Z7074,(R u1 Z4 1)⟩,⟨(R u1 Z825 1),(R (R (R Z4899 u12 12) u53 53) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1818,Z5549,Z1818,Z1818⟩,⟨(R Z2713 u120 120),Z6304,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4330,Z7442,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1054,(R (R (R Z5017 u53 53) u78 78) u117 117),Z1054,Z1054⟩,⟨(R u35 (R u7 Z1996 7) 35),Z5680,(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,⟨Z3071,Z6512,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z415 65),Z4623,(R Z7837 u108 108),(R u65 Z415 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5319,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2243,(R (R Z5798 u53 53) u117 117),Z2243,Z2243⟩,⟨Z3425,Z6735,Z3425,Z3425⟩⟩,⟨⟨Z612,(R (R Z4807 u12 12) u50 50),Z612,Z612⟩,⟨(R Z1603 u127 127),Z5421,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6020,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3647,Z6860,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4036 u12 12) u53 53) u117 117),(R Z7159 u108 108),(R u65 Z26 65)⟩,⟨(R u84 Z901 84),(R Z4950 u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1836,(R (R Z5582 u53 53) u117 117),Z1836,Z1836⟩,⟨(R u56 Z2885 56),Z6354,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4407 u53 53) u117 117),(R Z7497 u108 108),(R u7 Z305 7)⟩,⟨(R Z1124 u118 118),(R (R Z5045 u50 50) u78 78),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2069,(R (R (R Z5713 u38 38) u53 53) u117 117),Z2069,Z2069⟩,⟨(R u126 Z3203 126),(R (R Z6588 u31 31) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z460,(R (R (R Z4679 u50 50) u53 53) u117 117),Z460,Z460⟩,⟨(R u92 Z1373 92),Z5340,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2310,(R (R Z5827 u50 50) u127 127),Z2310,Z2310⟩,⟨Z3471,Z6759,Z3471,Z3471⟩⟩,⟨⟨Z663,(R (R Z4837 u12 12) u127 127),Z663,Z663⟩,⟨Z1656,(R (R (R Z5460 u38 38) u53 53) u117 117),Z1656,Z1656⟩,⟨Z2507,Z6060,Z2507,Z2507⟩,⟨Z3729,Z6886,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4108 u53 53) u78 78) u117 117),(R Z7268 u108 108),(R u1 Z43 1)⟩,⟨(R u84 Z950 84),(R Z4971 u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1894 u38 38) u53 53),Z5610,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u121 Z2953 121),Z6406,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4478,(R Z7608 u108 108),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),(R (R Z5252 u22 22) u50 50),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),(R (R (R Z5742 u38 38) u50 50) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3320,Z6662,Z3320,Z3320⟩⟩,⟨⟨Z509,(R (R Z4737 u12 12) u78 78),Z509,Z509⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5361,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u126 Z2382 126),(R (R (R Z5858 u50 50) u53 53) u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3545,(R Z6789 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z4855 u12 12) u38 38) u53 53) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1735 u38 38) u50 50),(R (R Z5490 u53 53) u117 117),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨Z2613,Z6164,Z2613,Z2613⟩,⟨Z3823,Z6926,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4256,(R Z7364 u31 31),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1009 84),(R Z4993 u78 78),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1965,(R (R (R Z5649 u53 53) u117 117) u127 127),Z1965,Z1965⟩,⟨Z3018,Z6448,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z344 7),Z4562,Z7732,(R u7 Z344 7)⟩,⟨Z1235,(R Z5290 u22 22),Z1235,Z1235⟩,⟨(R Z2186 u108 108),(R Z5773 u127 127),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3357,Z6708,Z3357,Z3357⟩⟩,⟨⟨Z545,(R (R (R Z4778 u12 12) u22 22) u50 50),Z545,Z545⟩,⟨Z1496,(R (R Z5393 u53 53) u117 117),Z1496,Z1496⟩,⟨Z2431,Z5976,Z2431,Z2431⟩,⟨Z3593,(R Z6825 u108 108),Z3593,Z3593⟩⟩,⟨⟨(R Z783 u12 12),(R Z4876 u12 12),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1758,(R (R Z5517 u53 53) u117 117),Z1758,Z1758⟩,⟨(R Z2664 u99 99),Z6226,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3868,(R Z7008 u31 31),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3994 u12 12),Z7090,(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R (R (R Z4931 u22 22) u50 50) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u35 Z1822 35),Z5557,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u56 Z2834 56),(R Z6316 u31 31),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4342,(R Z7458 u31 31),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1074 u117 117),(R (R Z5023 u50 50) u78 78),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2013 71),(R (R Z5689 u53 53) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6520 u108 108),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4642,(R Z7844 u108 108),(R u65 Z424 65)⟩,⟨Z1322,Z5325,Z1322,Z1322⟩,⟨Z2248,(R (R Z5806 u50 50) u127 127),Z2248,Z2248⟩,⟨Z3441,Z6742,Z3441,Z3441⟩⟩,⟨⟨Z621,(R Z4814 u12 12),Z621,Z621⟩,⟨(R (R (R Z1627 u28 28) u30 30) u31 31),Z5429,(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R (R Z1627 u28 28) u30 30) u31 31)⟩,⟨Z2482,Z6028,Z2482,Z2482⟩,⟨Z3661,(R Z6870 u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4054 u22 22) u78 78),(R Z7168 u108 108),(R u65 Z30 65)⟩,⟨Z908,(R Z4954 u78 78),Z908,Z908⟩,⟨Z1856,Z5588,Z1856,Z1856⟩,⟨(R u56 (R u54 Z2894 54) 56),(R Z6368 u31 31),(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4426 u38 38),(R (R Z7535 u31 31) u108 108),(R u7 Z315 7)⟩,⟨(R Z1128 u118 118),(R (R (R Z5052 u53 53) u78 78) u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2078,(R (R (R Z5721 u38 38) u53 53) u117 117),Z2078,Z2078⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z6598 u31 31),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z476,(R (R Z4692 u50 50) u127 127),Z476,Z476⟩,⟨Z1385,Z5345,Z1385,Z1385⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5837 u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3491,Z6764,Z3491,Z3491⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4841 u12 12),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u35 (R u1 Z1672 1) 35),(R (R Z5469 u53 53) u117 117),(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨(R u121 Z2542 121),Z6080,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3737,Z6890,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4119 u78 78) u127 127),(R Z7287 u108 108),(R u65 Z63 65)⟩,⟨(R u84 Z997 84),(R Z4977 u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1902,(R Z5616 u127 127),Z1902,Z1902⟩,⟨(R u121 Z2957 121),Z6418,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4500 u53 53) u117 117),(R Z7628 u108 108),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),(R (R Z5260 u22 22) u38 38),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2126 121),(R Z5755 u50 50),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3324,(R Z6674 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R Z519 u3 3),(R (R Z4743 u12 12) u78 78),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u92 Z1439 92),(R (R (R Z5369 u38 38) u53 53) u117 117),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2401,(R Z5868 u127 127),Z2401,Z2401⟩,⟨Z3550,Z6800,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z749 71),(R Z4860 u12 12),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1743,(R (R (R Z5495 u50 50) u53 53) u117 117),Z1743,Z1743⟩,⟨(R u35 Z2632 35),Z6176,(R u35 Z2632 35),(R u35 Z2632 35)⟩,⟨Z3833,Z6938,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z4288,Z7390,(R (R Z164 u3 3) u20 20)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R (R (R Z4998 u53 53) u78 78) u117 117),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R Z1974 u118 118),Z5663,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3022 57),Z6464,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4582,(R (R Z7787 u31 31) u108 108),(R u71 Z364 71)⟩,⟨(R u57 Z1253 57),(R Z5296 u22 22),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u35 Z2194 35),(R (R Z5778 u50 50) u127 127),(R u35 Z2194 35),(R u35 Z2194 35)⟩,⟨Z3375,Z6714,Z3375,Z3375⟩⟩,⟨⟨Z577,(R Z4786 u12 12),Z577,Z577⟩,⟨(R u126 Z1530 126),(R (R Z5399 u53 53) u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2440,Z5988,Z2440,Z2440⟩,⟨Z3614,(R Z6835 u108 108),Z3614,Z3614⟩⟩,⟨⟨Z804,(R (R Z4883 u12 12) u50 50),Z804,Z804⟩,⟨Z1762,Z5525,Z1762,Z1762⟩,⟨(R u56 Z2672 56),Z6240,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3882,(R Z7032 u108 108),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4010 u12 12),(R Z7114 u108 108),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R Z4938 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u35 Z1826 35),(R Z5565 u127 127),(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6332,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4362,(R Z7475 u108 108),(R (R Z270 u22 22) u38 38)⟩,⟨Z1105,(R Z5031 u78 78),Z1105,Z1105⟩,⟨Z2030,(R (R (R Z5694 u50 50) u53 53) u117 117),Z2030,Z2030⟩,⟨(R Z3118 u108 108),Z6530,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4651 u50 50),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,(R Z5329 u38 38),Z1341,Z1341⟩,⟨Z2256,(R Z5816 u127 127),Z2256,Z2256⟩,⟨Z3449,Z6746,Z3449,Z3449⟩⟩,⟨⟨(R Z646 u78 78),(R (R (R Z4822 u12 12) u53 53) u117 117),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5439 u53 53) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2495,Z6038,Z2495,Z2495⟩,⟨Z3689,Z6876,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4063 u78 78),(R Z7198 u108 108),(R u65 Z34 65)⟩,⟨Z935,(R (R Z4960 u50 50) u78 78),Z935,Z935⟩,⟨(R (R Z1865 u99 99) u108 108),(R (R Z5594 u53 53) u117 117),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u57 Z2941 57),(R Z6386 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4440,(R Z7562 u108 108),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),(R Z5200 u22 22),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2082 u120 120),(R (R Z5731 u38 38) u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),(R Z6616 u108 108),(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z486,(R (R Z4714 u53 53) u117 117),Z486,Z486⟩,⟨(R u92 Z1426 92),(R Z5351 u127 127),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2336,(R (R Z5842 u50 50) u127 127),Z2336,Z2336⟩,⟨Z3501,Z6774,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4845 u12 12) u53 53) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1678 1),(R (R Z5477 u53 53) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2589,Z6100,Z2589,Z2589⟩,⟨Z3757,Z6896,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4196 u22 22),(R Z7303 u108 108),(R u65 Z67 65)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z4981 u78 78),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R Z1922 u117 117),Z5630,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2961 121),Z6430,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4527 u38 38),(R Z7663 u108 108),(R u7 Z336 7)⟩,⟨(R u56 Z1191 56),(R (R (R Z5267 u22 22) u38 38) u127 127),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5761,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3333,Z6688,Z3333,Z3333⟩⟩,⟨⟨Z526,(R (R (R (R Z4747 u12 12) u53 53) u78 78) u117 117),Z526,Z526⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5375,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2407,Z5958,Z2407,Z2407⟩,⟨Z3569,Z6806,Z3569,Z3569⟩⟩,⟨⟨Z761,(R (R (R Z4864 u12 12) u53 53) u117 117),Z761,Z761⟩,⟨Z1750,(R (R (R Z5505 u53 53) u117 117) u127 127),Z1750,Z1750⟩,⟨Z2646,Z6190,Z2646,Z2646⟩,⟨Z3858,(R Z6955 u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4300 u53 53) u117 117),(R Z7407 u108 108),(R u84 Z184 84)⟩,⟨(R u84 Z1019 84),(R (R Z5005 u38 38) u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u7 Z1981 7),Z5670,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3032 57),Z6486,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4594,(R Z7794 u31 31),(R u71 Z368 71)⟩,⟨(R u121 Z1274 121),(R (R (R Z5303 u22 22) u53 53) u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u35 Z2207 35),(R (R (R Z5785 u53 53) u117 117) u127 127),(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨Z3385,Z6723,Z3385,Z3385⟩⟩,⟨⟨(R u92 Z584 92),(R (R Z4793 u12 12) u50 50),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R u126 Z1541 126),(R Z5406 u50 50),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2451 u127 127),Z6000,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3619,(R Z6851 u31 31),Z3619,Z3619⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z4888 u12 12) u127 127),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u35 Z1771 35),(R Z5532 u38 38),(R u35 Z1771 35),(R u35 Z1771 35)⟩,⟨Z2695,(R Z6258 u31 31),Z2695,Z2695⟩,⟨(R Z3895 u12 12),Z7053,(R Z3895 u12 12),(R Z3895 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4022 u12 12),(R Z7139 u31 31),(R u65 Z21 65)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R Z4944 u78 78),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1831,(R (R (R Z5573 u50 50) u53 53) u117 117),Z1831,Z1831⟩,⟨(R u56 (R u54 Z2879 54) 56),Z6342,(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩⟩,⟨⟨(R Z295 u78 78),Z4372,Z7482,(R Z295 u78 78)⟩,⟨Z1113,(R (R (R Z5038 u53 53) u78 78) u117 117),Z1113,Z1113⟩,⟨Z2057,(R Z5701 u127 127),Z2057,Z2057⟩,⟨(R u126 Z3198 126),(R Z6578 u31 31),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z447,Z4666,Z447,Z447⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5334 u50 50),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R Z2265 u12 12),Z5821,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3456,Z6753,Z3456,Z3456⟩⟩,⟨⟨Z651,(R (R Z4832 u12 12) u50 50),Z651,Z651⟩,⟨Z1640,Z5447,Z1640,Z1640⟩,⟨(R Z2503 u108 108),Z6048,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3710,Z6881,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4091 u78 78),(R Z7244 u108 108),(R u1 Z38 1)⟩,⟨(R (R Z942 u3 3) u20 20),(R Z4966 u78 78),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨(R (R Z1869 u99 99) u108 108),(R (R Z5602 u38 38) u50 50),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u121 Z2949 121),Z6398,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4462,Z7587,(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),(R Z5214 u22 22),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),(R (R Z5737 u38 38) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6654,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z490,(R Z4730 u127 127),Z490,Z490⟩,⟨(R u92 Z1430 92),Z5356,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2346,(R Z5852 u127 127),Z2346,Z2346⟩,⟨Z3517,Z6782,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4850 u12 12) u38 38),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1703 65),(R (R Z5484 u53 53) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2608 u118 118),(R Z6136 u31 31),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3762,Z6900,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4240 u22 22) u53 53) u117 117),(R Z7334 u31 31),(R u65 Z71 65)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R (R (R Z4987 u53 53) u78 78) u117 117),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨Z1954,(R Z5638 u50 50),Z1954,Z1954⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6438,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4546 u38 38),(R Z7723 u108 108),(R u7 Z340 7)⟩,⟨(R u84 Z1219 84),(R Z5275 u22 22),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2171,(R Z5767 u127 127),Z2171,Z2171⟩,⟨Z3351,(R Z6698 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z540,(R (R Z4772 u12 12) u22 22),Z540,Z540⟩,⟨Z1475,(R (R Z5386 u53 53) u117 117),Z1475,Z1475⟩,⟨Z2417,Z5968,Z2417,Z2417⟩,⟨Z3575,(R Z6814 u108 108),Z3575,Z3575⟩⟩,⟨⟨Z778,(R (R Z4870 u12 12) u50 50),Z778,Z778⟩,⟨Z1754,Z5513,Z1754,Z1754⟩,⟨(R Z2660 u99 99),Z6212,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3862,(R Z6988 u108 108),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z194,Z4318,Z7421,Z194⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R (R Z5011 u38 38) u78 78) u127 127),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u35 (R u7 Z1990 7) 35),(R Z5674 u50 50),(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,⟨(R u121 Z3048 121),(R Z6500 u31 31),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z387,(R (R Z4608 u53 53) u117 117),(R Z7812 u108 108),Z387⟩,⟨(R u121 Z1280 121),Z5314,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2238 u108 108),(R (R Z5792 u53 53) u117 117),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3413,Z6731,Z3413,Z3413⟩⟩,⟨⟨Z599,(R (R Z4798 u12 12) u127 127),Z599,Z599⟩,⟨Z1591,(R (R (R Z5414 u53 53) u117 117) u127 127),Z1591,Z1591⟩,⟨Z2459,Z6012,Z2459,Z2459⟩,⟨Z3635,(R Z6855 u31 31),Z3635,Z3635⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4893 u12 12) u50 50) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u35 (R Z1788 u3 3) 35),Z5543,(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,⟨Z2706,Z6292,Z2706,Z2706⟩,⟨(R Z3971 u127 127),Z7066,(R Z3971 u127 127),(R Z3971 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3986 u12 12),Z7077,(R u1 Z5 1)⟩,⟨(R u1 Z827 1),(R (R (R (R Z4900 u12 12) u53 53) u117 117) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u35 Z1819 35),(R Z5550 u127 127),(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨Z2825,Z6306,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4334,Z7443,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1070,(R (R Z5020 u78 78) u127 127),Z1070,Z1070⟩,⟨(R u7 Z1997 7),Z5682,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6514,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4624,(R Z7838 u108 108),(R u65 Z418 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5320,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2244,Z5800,Z2244,Z2244⟩,⟨Z3427,Z6737,Z3427,Z3427⟩⟩,⟨⟨Z615,(R Z4808 u12 12),Z615,Z615⟩,⟨(R Z1604 u127 127),Z5424,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6022,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3649,Z6861,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4042 u12 12),(R Z7163 u108 108),(R u65 Z27 65)⟩,⟨(R u84 Z902 84),(R (R Z4951 u78 78) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1837,(R (R (R Z5583 u53 53) u117 117) u127 127),Z1837,Z1837⟩,⟨(R u56 Z2888 56),Z6358,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4408 u53 53) u117 117),Z7500,(R u7 Z306 7)⟩,⟨(R Z1125 u118 118),(R (R (R Z5046 u50 50) u78 78) u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2071,(R Z5715 u38 38),Z2071,Z2071⟩,⟨(R u126 Z3205 126),(R Z6592 u31 31),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4680 u50 50) u53 53) u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u92 Z1375 92),(R Z5341 u38 38),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5828 u53 53) u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3472,(R Z6760 u108 108),Z3472,Z3472⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4838 u12 12) u38 38),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1659,Z5465,Z1659,Z1659⟩,⟨(R u57 Z2522 57),(R Z6068 u31 31),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3732,Z6887,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4114 u78 78),(R Z7279 u108 108),(R u1 Z44 1)⟩,⟨(R u84 Z952 84),(R Z4972 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1897 u53 53),(R Z5611 u50 50),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2954 121),Z6408,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4486,Z7611,(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),(R Z5253 u22 22),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2121 121),(R (R (R Z5743 u38 38) u53 53) u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3321,Z6664,Z3321,Z3321⟩⟩,⟨⟨Z512,(R (R Z4738 u12 12) u78 78),Z512,Z512⟩,⟨(R u92 Z1436 92),(R Z5362 u127 127),(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨(R u126 Z2386 126),(R (R (R (R Z5859 u50 50) u53 53) u117 117) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3546,Z6790,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4857 u12 12) u38 38),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1739,Z5492,Z1739,Z1739⟩,⟨(R u35 Z2619 35),Z6166,(R u35 Z2619 35),(R u35 Z2619 35)⟩,⟨Z3824,(R Z6928 u108 108),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z141,Z4262,(R (R Z7366 u31 31) u108 108),Z141⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z4994 u78 78),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z1968,(R Z5652 u127 127),Z1968,Z1968⟩,⟨(R u57 Z3019 57),Z6450,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4570,(R (R Z7772 u31 31) u108 108),(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),(R (R Z5291 u22 22) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2187,(R Z5774 u50 50),Z2187,Z2187⟩,⟨Z3359,Z6710,Z3359,Z3359⟩⟩,⟨⟨Z573,(R (R (R (R Z4780 u12 12) u22 22) u53 53) u117 117),Z573,Z573⟩,⟨Z1497,Z5395,Z1497,Z1497⟩,⟨Z2432,Z5978,Z2432,Z2432⟩,⟨Z3595,(R Z6830 u31 31),Z3595,Z3595⟩⟩,⟨⟨Z791,(R (R Z4877 u12 12) u50 50),Z791,Z791⟩,⟨Z1759,Z5519,Z1759,Z1759⟩,⟨(R Z2665 u99 99),Z6232,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3875,(R Z7023 u108 108),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3998 u12 12),(R Z7091 u108 108),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),(R (R (R (R Z4933 u22 22) u53 53) u78 78) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u35 Z1823 35),(R Z5558 u127 127),(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨(R Z2851 u53 53),Z6318,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z247,Z4343,(R Z7459 u31 31),Z247⟩,⟨(R Z1075 u117 117),(R (R Z5028 u78 78) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2018 71),Z5691,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u92 Z3104 92),Z6524,(R u92 Z3104 92),(R u92 Z3104 92)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4646 u127 127),(R Z7845 u108 108),(R u65 Z427 65)⟩,⟨(R u92 Z1326 92),(R Z5326 u127 127),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2250,(R (R Z5807 u53 53) u117 117),Z2250,Z2250⟩,⟨Z3443,Z6743,Z3443,Z3443⟩⟩,⟨⟨Z625,(R (R Z4815 u12 12) u38 38),Z625,Z625⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z5430 u127 127),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2488,Z6030,Z2488,Z2488⟩,⟨Z3663,Z6872,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4056 u22 22) u78 78),(R Z7169 u108 108),(R u65 Z31 65)⟩,⟨Z909,(R Z4956 u78 78),Z909,Z909⟩,⟨Z1857,Z5590,Z1857,Z1857⟩,⟨(R u56 Z2897 56),Z6370,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u7 Z316 7),Z4430,Z7545,(R u7 Z316 7)⟩,⟨Z1129,(R (R (R (R Z5053 u53 53) u78 78) u117 117) u127 127),Z1129,Z1129⟩,⟨(R Z2079 u120 120),(R (R Z5726 u38 38) u50 50),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3228,(R Z6600 u31 31),Z3228,Z3228⟩⟩,⟨⟨Z480,(R (R Z4695 u53 53) u117 117),Z480,Z480⟩,⟨Z1393,(R Z5346 u50 50),Z1393,Z1393⟩,⟨(R Z2321 u61 61),(R Z5838 u50 50),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3495,Z6768,Z3495,Z3495⟩⟩,⟨⟨Z705,(R Z4842 u12 12),Z705,Z705⟩,⟨(R u35 (R u1 Z1674 1) 35),Z5471,(R u35 (R u1 Z1674 1) 35),(R u35 (R u1 Z1674 1) 35)⟩,⟨(R u121 Z2547 121),Z6082,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3739,(R Z6892 u31 31),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4120 u78 78) u127 127),(R Z7288 u108 108),(R u65 Z64 65)⟩,⟨(R u92 (R u84 Z998 84) 92),(R (R Z4978 u78 78) u127 127),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1919,Z5625,Z1919,Z1919⟩,⟨(R u121 Z2958 121),Z6420,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4506,(R Z7629 u108 108),(R u71 Z333 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5262 u22 22) u38 38) u50 50),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),(R (R Z5757 u53 53) u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3325,Z6680,Z3325,Z3325⟩⟩,⟨⟨Z522,(R (R Z4744 u12 12) u78 78),Z522,Z522⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5371 u38 38),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2402,(R (R (R Z5871 u53 53) u117 117) u127 127),Z2402,Z2402⟩,⟨Z3563,Z6801,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z751 71),(R Z4861 u12 12),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1744,(R (R Z5498 u50 50) u127 127),Z1744,Z1744⟩,⟨(R u35 Z2633 35),Z6180,(R u35 Z2633 35),(R u35 Z2633 35)⟩,⟨Z3835,Z6941,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),(R Z4290 u50 50),(R Z7393 u108 108),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨(R u92 (R u84 Z1014 84) 92),(R Z5000 u78 78),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R Z1975 u118 118),Z5665,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3029 57),Z6472,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4586 u127 127),(R Z7788 u31 31),(R u71 Z365 71)⟩,⟨(R u121 Z1265 121),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2195,(R (R Z5779 u53 53) u117 117),Z2195,Z2195⟩,⟨Z3376,Z6715,Z3376,Z3376⟩⟩,⟨⟨(R u92 Z578 92),(R Z4789 u12 12),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R u126 Z1533 126),Z5401,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2448 u127 127),(R Z5994 u31 31),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3615,Z6837,Z3615,Z3615⟩⟩,⟨⟨(R Z805 u78 78),(R Z4884 u12 12),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1763,(R Z5526 u50 50),Z1763,Z1763⟩,⟨Z2674,Z6244,Z2674,Z2674⟩,⟨Z3883,Z7042,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z4012 u12 12),(R Z7119 u31 31),(R (R u1 Z18 1) u3 3)⟩,⟨Z859,(R Z4939 u78 78),Z859,Z859⟩,⟨(R u35 Z1827 35),(R Z5566 u50 50),(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6334 u108 108),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z289,(R Z4366 u127 127),Z7477,Z289⟩,⟨Z1107,(R (R (R Z5032 u53 53) u78 78) u117 117),Z1107,Z1107⟩,⟨(R u56 Z2038 56),(R Z5696 u50 50),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6532,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z436,Z4654,Z436,Z436⟩,⟨Z1355,Z5330,Z1355,Z1355⟩,⟨Z2259,(R Z5817 u50 50),Z2259,Z2259⟩,⟨Z3451,Z6748,Z3451,Z3451⟩⟩,⟨⟨(R Z647 u78 78),(R Z4824 u12 12),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u92 Z1633 92),Z5441,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨Z2500,Z6042,Z2500,Z2500⟩,⟨Z3691,(R Z6878 u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z35,(R Z4064 u78 78),Z7199,Z35⟩,⟨(R (R Z938 u3 3) u20 20),(R (R (R Z4962 u53 53) u78 78) u117 117),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨(R (R Z1866 u99 99) u108 108),Z5596,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u57 Z2946 57),Z6390,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4446 u50 50),(R Z7563 u108 108),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),(R (R Z5202 u22 22) u50 50),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,(R (R Z5732 u38 38) u50 50),Z2083,Z2083⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),Z6622,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4715 u53 53) u117 117),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u92 Z1427 92),Z5353,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2342,(R (R Z5843 u53 53) u117 117),Z2342,Z2342⟩,⟨Z3503,(R Z6775 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z716 7),(R Z4847 u12 12),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),(R Z5480 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2590,Z6116,Z2590,Z2590⟩,⟨Z3758,(R Z6897 u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4214 u22 22),Z7305,(R u65 Z68 65)⟩,⟨(R u84 Z1002 84),(R Z4983 u78 78),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1923 u117 117),(R Z5631 u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2962 121),Z6432,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4530 u38 38) u50 50),(R Z7674 u108 108),(R u7 Z337 7)⟩,⟨(R u56 Z1202 56),(R Z5269 u22 22),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5762 u50 50),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3337,(R Z6690 u108 108),Z3337,Z3337⟩⟩,⟨⟨Z529,(R (R Z4749 u12 12) u78 78),Z529,Z529⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z5378 u53 53) u117 117),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2409,Z5960,Z2409,Z2409⟩,⟨Z3570,Z6807,Z3570,Z3570⟩⟩,⟨⟨Z768,(R Z4866 u12 12),Z768,Z768⟩,⟨Z1751,Z5509,Z1751,Z1751⟩,⟨Z2648,Z6192,Z2648,Z2648⟩,⟨Z3859,Z6959,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4306,Z7409,(R u84 Z186 84)⟩,⟨Z1023,(R (R (R Z5006 u38 38) u50 50) u78 78),Z1023,Z1023⟩,⟨(R u35 (R u7 Z1984 7) 35),(R Z5671 u127 127),(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,⟨(R u57 Z3033 57),Z6488,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4595,(R Z7796 u31 31),(R u71 Z369 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5308 u22 22) u53 53) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u35 Z2209 35),(R Z5788 u127 127),(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z3386,Z6725,Z3386,Z3386⟩⟩,⟨⟨(R u92 Z586 92),(R Z4794 u12 12),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u126 Z1544 126),(R (R Z5407 u50 50) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2452 u127 127),Z6006,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3620,(R (R Z6852 u31 31) u108 108),Z3620,Z3620⟩⟩,⟨⟨Z809,(R (R Z4889 u12 12) u50 50),Z809,Z809⟩,⟨(R u35 Z1773 35),(R (R Z5536 u38 38) u50 50),(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R u84 Z2696 84),(R Z6260 u31 31),(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨(R Z3907 u22 22),(R Z7059 u31 31),(R Z3907 u22 22),(R Z3907 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4023 u12 12),(R (R Z7141 u31 31) u108 108),(R u65 Z22 65)⟩,⟨(R u84 Z891 84),(R Z4945 u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1832,(R Z5575 u50 50),Z1832,Z1832⟩,⟨(R u56 (R u54 Z2881 54) 56),Z6348,(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩⟩,⟨⟨Z296,Z4376,(R Z7483 u108 108),Z296⟩,⟨Z1114,(R (R Z5041 u78 78) u127 127),Z1114,Z1114⟩,⟨Z2058,(R (R Z5703 u53 53) u117 117),Z2058,Z2058⟩,⟨(R u126 Z3199 126),(R Z6580 u31 31),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z450,(R Z4670 u127 127),Z450,Z450⟩,⟨(R Z1367 u31 31),(R (R Z5336 u53 53) u117 117),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R Z2266 u12 12),(R Z5822 u127 127),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3458,(R Z6755 u31 31),Z3458,Z3458⟩⟩,⟨⟨Z653,(R Z4833 u12 12),Z653,Z653⟩,⟨(R u92 Z1643 92),(R (R Z5450 u53 53) u117 117),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨Z2504,Z6052,Z2504,Z2504⟩,⟨Z3713,Z6883,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4092 u78 78),(R (R Z7261 u31 31) u108 108),(R u1 Z39 1)⟩,⟨(R Z943 u3 3),(R Z4967 u78 78),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R Z1870 u108 108),(R (R (R Z5604 u38 38) u53 53) u117 117),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u121 Z2950 121),Z6400,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4466 u127 127),(R (R Z7601 u31 31) u108 108),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),(R (R Z5216 u22 22) u50 50),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2112 121),(R (R Z5738 u38 38) u50 50),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3317,Z6656,Z3317,Z3317⟩⟩,⟨⟨(R Z491 u78 78),(R (R (R Z4734 u12 12) u22 22) u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5357 u50 50),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2347,(R (R (R Z5853 u50 50) u53 53) u117 117),Z2347,Z2347⟩,⟨Z3519,Z6785,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4852 u12 12) u38 38),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1704 65),Z5486,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2610,Z6150,Z2610,Z2610⟩,⟨Z3763,(R Z6913 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z87,(R Z4246 u22 22),(R Z7339 u108 108),Z87⟩,⟨(R u84 Z1006 84),(R Z4989 u78 78),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1957,(R (R (R Z5639 u50 50) u53 53) u117 117),Z1957,Z1957⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6440,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4550 u38 38) u127 127),(R Z7727 u108 108),(R u7 Z341 7)⟩,⟨(R u84 Z1220 84),(R Z5280 u22 22),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2180,(R Z5768 u50 50),Z2180,Z2180⟩,⟨Z3352,(R Z6700 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z541,(R (R Z4774 u12 12) u22 22),Z541,Z541⟩,⟨Z1476,Z5388,Z1476,Z1476⟩,⟨Z2423,Z5970,Z2423,Z2423⟩,⟨Z3579,Z6816,Z3579,Z3579⟩⟩,⟨⟨(R Z779 u12 12),(R Z4871 u12 12),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1755,Z5514,Z1755,Z1755⟩,⟨Z2661,Z6216,Z2661,Z2661⟩,⟨Z3863,(R Z7003 u31 31),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4320,(R Z7430 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1049 u53 53),(R Z5013 u78 78),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1992 7),(R (R Z5676 u53 53) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3058 121),Z6502,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4614,(R Z7813 u108 108),(R u1 Z389 1)⟩,⟨Z1282,Z5315,Z1282,Z1282⟩,⟨(R (R Z2239 u99 99) u108 108),Z5794,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3415,Z6732,Z3415,Z3415⟩⟩,⟨⟨Z602,(R Z4801 u12 12),Z602,Z602⟩,⟨Z1600,(R Z5417 u127 127),Z1600,Z1600⟩,⟨Z2461,(R Z6014 u108 108),Z2461,Z2461⟩,⟨Z3642,Z6857,Z3642,Z3642⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4894 u12 12) u53 53) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u35 (R Z1789 u3 3) 35),Z5544,(R u35 (R Z1789 u3 3) 35),(R u35 (R Z1789 u3 3) 35)⟩,⟨(R u84 Z2707 84),Z6294,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨(R (R Z3974 u12 12) u78 78),Z7068,(R (R Z3974 u12 12) u78 78),(R (R Z3974 u12 12) u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3988 u12 12),(R Z7078 u108 108),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R (R Z4925 u22 22) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u35 Z1820 35),Z5552,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u56 Z2830 56),Z6308,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4338,(R Z7456 u31 31),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5021 u78 78),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2007 71),(R Z5686 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6516,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4628 u50 50),(R Z7839 u108 108),(R u65 Z421 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5321 u50 50),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2245,(R (R (R Z5803 u50 50) u53 53) u117 117),Z2245,Z2245⟩,⟨Z3428,(R Z6739 u31 31),Z3428,Z3428⟩⟩,⟨⟨Z618,(R (R (R Z4809 u12 12) u53 53) u117 117),Z618,Z618⟩,⟨(R Z1605 u127 127),(R Z5425 u50 50),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6024,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3651,Z6862,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4046 u12 12) u127 127),Z7165,(R u65 Z28 65)⟩,⟨(R u84 Z903 84),(R Z4952 u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1838,(R Z5586 u127 127),Z1838,Z1838⟩,⟨(R u56 (R u54 Z2890 54) 56),Z6360,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨(R u7 Z308 7),Z4414,(R Z7518 u108 108),(R u7 Z308 7)⟩,⟨(R Z1126 u118 118),(R (R (R Z5047 u53 53) u78 78) u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2074,(R (R Z5716 u38 38) u127 127),Z2074,Z2074⟩,⟨(R u126 Z3206 126),(R Z6594 u31 31),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z469,(R Z4686 u50 50),Z469,Z469⟩,⟨Z1378,Z5342,Z1378,Z1378⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5831 u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3488,Z6761,Z3488,Z3488⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4839 u12 12),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u35 (R u1 Z1663 1) 35),Z5466,(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨(R u121 Z2535 121),Z6070,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3733,Z6888,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4116 u78 78),(R Z7283 u108 108),(R u1 Z45 1)⟩,⟨Z958,(R (R Z4973 u50 50) u78 78),Z958,Z958⟩,⟨Z1898,(R (R Z5613 u53 53) u117 117),Z1898,Z1898⟩,⟨(R u121 Z2955 121),(R Z6414 u31 31),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4498 u53 53) u117 117),(R Z7623 u108 108),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5254 u22 22) u53 53) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2123 121),(R (R (R Z5748 u38 38) u53 53) u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3322,Z6666,Z3322,Z3322⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z4739 u12 12) u78 78),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5366 u38 38),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u126 Z2388 126),(R (R Z5862 u50 50) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3547,Z6791,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4858 u12 12) u38 38) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1740,(R Z5493 u127 127),Z1740,Z1740⟩,⟨Z2620,Z6168,Z2620,Z2620⟩,⟨Z3828,Z6930,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),Z4278,(R Z7367 u31 31),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R Z4995 u78 78),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R Z1971 u118 118),(R (R (R Z5659 u38 38) u53 53) u117 117),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z3020 57),Z6452,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4574 u53 53) u117 117),(R (R Z7783 u31 31) u108 108),(R u71 Z362 71)⟩,⟨(R u57 Z1242 57),(R (R Z5292 u22 22) u50 50),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2188 u108 108),(R (R (R Z5775 u50 50) u53 53) u117 117),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3372,Z6712,Z3372,Z3372⟩⟩,⟨⟨Z574,(R (R Z4782 u12 12) u22 22),Z574,Z574⟩,⟨Z1498,(R Z5396 u127 127),Z1498,Z1498⟩,⟨Z2434,Z5980,Z2434,Z2434⟩,⟨Z3596,Z6831,Z3596,Z3596⟩⟩,⟨⟨Z802,(R (R (R Z4879 u12 12) u53 53) u117 117),Z802,Z802⟩,⟨Z1760,(R Z5520 u127 127),Z1760,Z1760⟩,⟨Z2666,Z6234,Z2666,Z2666⟩,⟨Z3880,(R Z7027 u108 108),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4002 u12 12),Z7102,(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R (R Z4935 u22 22) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u35 Z1824 35),(R Z5560 u50 50),(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6326,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4350,(R Z7464 u108 108),(R Z268 u22 22)⟩,⟨Z1103,(R Z5029 u78 78),Z1103,Z1103⟩,⟨(R u71 Z2019 71),(R Z5692 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u92 Z3106 92),Z6526,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4647 u127 127),(R Z7849 u108 108),(R u65 Z428 65)⟩,⟨(R u92 Z1328 92),Z5327,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2253,(R Z5810 u127 127),Z2253,Z2253⟩,⟨Z3445,(R Z6744 u108 108),Z3445,Z3445⟩⟩,⟨⟨Z637,(R Z4816 u12 12),Z637,Z637⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5433,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2489,Z6032,Z2489,Z2489⟩,⟨Z3665,(R Z6874 u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4058 u78 78),(R Z7184 u108 108),(R u65 Z32 65)⟩,⟨Z915,(R Z4958 u78 78),Z915,Z915⟩,⟨Z1860,Z5591,Z1860,Z1860⟩,⟨(R (R u56 Z2903 56) u64 64),Z6378,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z4432,(R Z7557 u108 108),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5056 u78 78) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2080 u120 120),(R (R (R Z5728 u38 38) u53 53) u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6606,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z481,(R (R Z4696 u53 53) u117 117),Z481,Z481⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R Z5348 u53 53) u117 117),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2332,(R (R (R Z5839 u50 50) u53 53) u117 117),Z2332,Z2332⟩,⟨Z3498,(R Z6770 u31 31),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4843 u12 12) u50 50),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u35 (R u1 Z1675 1) 35),(R Z5472 u127 127),(R u35 (R u1 Z1675 1) 35),(R u35 (R u1 Z1675 1) 35)⟩,⟨(R u121 Z2548 121),(R Z6086 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3741,Z6893,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4190 u22 22),(R Z7298 u31 31),(R u65 Z65 65)⟩,⟨(R u84 Z999 84),(R Z4979 u78 78),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1920 u117 117),(R Z5626 u50 50),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2959 121),Z6426,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z334,(R Z4510 u127 127),Z7632,Z334⟩,⟨Z1177,(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),Z1177,Z1177⟩,⟨Z2136,Z5759,Z2136,Z2136⟩,⟨Z3326,Z6682,Z3326,Z3326⟩⟩,⟨⟨Z523,(R (R (R Z4745 u12 12) u50 50) u78 78),Z523,Z523⟩,⟨(R u92 Z1443 92),(R (R Z5372 u38 38) u127 127),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2403,Z5954,Z2403,Z2403⟩,⟨Z3564,(R Z6802 u108 108),Z3564,Z3564⟩⟩,⟨⟨Z754,(R (R Z4862 u12 12) u50 50),Z754,Z754⟩,⟨Z1746,(R Z5502 u127 127),Z1746,Z1746⟩,⟨Z2635,Z6184,Z2635,Z2635⟩,⟨Z3837,(R Z6942 u108 108),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),Z4294,(R Z7394 u108 108),(R (R (R Z166 u3 3) u12 12) u20 20)⟩,⟨(R u84 Z1015 84),(R (R Z5001 u78 78) u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1976 u118 118),(R Z5666 u50 50),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z3030 57),Z6476,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4587 u127 127),(R (R Z7791 u31 31) u108 108),(R u71 Z366 71)⟩,⟨(R u121 Z1270 121),(R (R Z5301 u22 22) u50 50),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2196,(R Z5782 u127 127),Z2196,Z2196⟩,⟨Z3382,Z6716,Z3382,Z3382⟩⟩,⟨⟨(R u92 Z580 92),(R Z4791 u12 12),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u126 Z1535 126),(R Z5403 u50 50),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2449,(R Z5996 u31 31),Z2449,Z2449⟩,⟨Z3616,Z6838,Z3616,Z3616⟩⟩,⟨⟨(R Z806 u78 78),(R (R (R Z4885 u12 12) u53 53) u117 117),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1764,Z5530,Z1764,Z1764⟩,⟨(R u56 Z2683 56),Z6248,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3885,(R Z7044 u31 31),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4014 u12 12),Z7123,(R u65 Z19 65)⟩,⟨Z864,(R Z4940 u78 78),Z864,Z864⟩,⟨(R u35 Z1828 35),(R (R Z5568 u53 53) u117 117),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6338,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z292,(R Z4367 u127 127),(R Z7479 u108 108),Z292⟩,⟨Z1108,(R (R Z5035 u78 78) u127 127),Z1108,Z1108⟩,⟨(R u56 Z2047 56),(R (R Z5697 u50 50) u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6570 u31 31),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z440,(R (R Z4658 u53 53) u117 117),Z440,Z440⟩,⟨Z1361,Z5332,Z1361,Z1361⟩,⟨Z2263,Z5818,Z2263,Z2263⟩,⟨Z3452,Z6749,Z3452,Z3452⟩⟩,⟨⟨(R Z649 u78 78),(R Z4828 u12 12),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u92 Z1637 92),(R Z5442 u127 127),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R Z2501 u108 108),Z6044,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3707,(R Z6879 u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4072 u78 78),(R Z7211 u108 108),(R u1 Z36 1)⟩,⟨(R (R Z940 u3 3) u20 20),(R Z4964 u78 78),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R Z1867 u99 99),(R Z5598 u38 38),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u57 Z2947 57),Z6392,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4455 u53 53) u117 117),(R Z7574 u108 108),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5204 u22 22) u53 53) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),(R (R (R Z5734 u38 38) u53 53) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3302 126),Z6626,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4716 u53 53) u117 117),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5354,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2344,(R (R Z5848 u53 53) u117 117),Z2344,Z2344⟩,⟨Z3505,Z6777,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4848 u12 12) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),Z5481,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2602,Z6126,Z2602,Z2602⟩,⟨Z3759,Z6898,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4218 u22 22),(R Z7316 u108 108),(R u65 Z69 65)⟩,⟨(R u84 Z1003 84),(R Z4984 u78 78),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1951,(R Z5632 u50 50),Z1951,Z1951⟩,⟨(R u121 Z2963 121),(R Z6434 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4539 u38 38) u53 53) u117 117),(R (R Z7701 u31 31) u108 108),(R u7 Z338 7)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R Z5271 u22 22) u50 50),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5764 u53 53) u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3339,(R Z6694 u108 108),Z3339,Z3339⟩⟩,⟨⟨Z535,(R (R (R Z4750 u12 12) u78 78) u127 127),Z535,Z535⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5380,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2413,Z5962,Z2413,Z2413⟩,⟨Z3572,Z6810,Z3572,Z3572⟩⟩,⟨⟨Z773,(R (R Z4867 u12 12) u127 127),Z773,Z773⟩,⟨Z1752,(R Z5510 u38 38),Z1752,Z1752⟩,⟨Z2652,(R Z6198 u31 31),Z2652,Z2652⟩,⟨Z3860,(R Z6967 u108 108),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4310 u127 127),Z7418,(R u84 Z187 84)⟩,⟨Z1034,(R (R (R (R Z5008 u38 38) u53 53) u78 78) u117 117),Z1034,Z1034⟩,⟨(R u7 Z1986 7),Z5672,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3046 121),Z6492,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4602,(R Z7808 u108 108),(R u71 Z370 71)⟩,⟨(R u121 Z1277 121),(R (R (R (R Z5309 u22 22) u53 53) u117 117) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z5790 u50 50),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3388,Z6726,Z3388,Z3388⟩⟩,⟨⟨(R u92 Z589 92),(R (R (R Z4795 u12 12) u53 53) u117 117),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨Z1580,(R (R Z5408 u53 53) u117 117),Z1580,Z1580⟩,⟨(R Z2453 u127 127),Z6008,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3632,(R Z6853 u31 31),Z3632,Z3632⟩⟩,⟨⟨(R Z810 u78 78),(R (R (R (R Z4890 u12 12) u50 50) u53 53) u117 117),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u35 Z1779 35),(R (R (R Z5538 u38 38) u53 53) u117 117),(R u35 Z1779 35),(R u35 Z1779 35)⟩,⟨(R u84 Z2701 84),Z6272,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3939,Z7060,Z3939,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4030 u12 12),(R Z7142 u31 31),(R u65 Z23 65)⟩,⟨(R u84 Z894 84),(R (R Z4946 u50 50) u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1833,(R (R Z5576 u50 50) u127 127),Z1833,Z1833⟩,⟨(R u56 (R u54 Z2882 54) 56),Z6350,(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4380 u38 38),(R Z7484 u108 108),(R u7 Z302 7)⟩,⟨Z1116,(R (R Z5042 u50 50) u78 78),Z1116,Z1116⟩,⟨Z2061,(R (R (R Z5704 u53 53) u117 117) u127 127),Z2061,Z2061⟩,⟨(R u126 Z3200 126),(R Z6584 u31 31),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z458,(R Z4671 u127 127),Z458,Z458⟩,⟨(R u92 Z1370 92),Z5338,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2295,(R (R (R Z5824 u50 50) u53 53) u117 117),Z2295,Z2295⟩,⟨Z3469,Z6756,Z3469,Z3469⟩⟩,⟨⟨Z654,(R (R (R Z4834 u12 12) u53 53) u117 117),Z654,Z654⟩,⟨(R u92 Z1644 92),Z5452,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R Z2505 u108 108),Z6056,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3715,Z6884,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4102 u78 78),(R Z7262 u31 31),(R u1 Z40 1)⟩,⟨(R u84 Z945 84),(R (R Z4968 u38 38) u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1871,(R Z5606 u38 38),Z1871,Z1871⟩,⟨(R u121 Z2951 121),Z6402,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4467 u127 127),(R Z7603 u31 31),(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5218 u22 22) u53 53) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2115 121),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3318,(R Z6658 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4735 u12 12) u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u92 Z1432 92),Z5358,(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨(R u126 Z2377 126),(R Z5855 u50 50),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3521,Z6787,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4853 u12 12) u38 38) u50 50),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1712,(R Z5487 u127 127),Z1712,Z1712⟩,⟨(R Z2611 u118 118),(R Z6154 u108 108),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3764,(R Z6923 u31 31),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4248 u22 22),(R Z7349 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R (R Z4990 u78 78) u127 127),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1961,(R Z5641 u50 50),Z1961,Z1961⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6442,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4554,(R Z7728 u108 108),(R u7 Z342 7)⟩,⟨Z1222,(R (R Z5286 u22 22) u50 50),Z1222,Z1222⟩,⟨(R Z2183 u108 108),(R (R Z5770 u53 53) u117 117),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3353,Z6702,Z3353,Z3353⟩⟩,⟨⟨Z543,(R (R Z4776 u12 12) u22 22),Z543,Z543⟩,⟨Z1487,Z5390,Z1487,Z1487⟩,⟨Z2428,Z5972,Z2428,Z2428⟩,⟨Z3589,Z6817,Z3589,Z3589⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4872 u12 12) u53 53) u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1756,(R Z5515 u50 50),Z1756,Z1756⟩,⟨(R Z2662 u99 99),(R Z6218 u108 108),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3864,(R (R Z7005 u31 31) u108 108),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4322,Z7439,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1050,(R Z5014 u78 78),Z1050,Z1050⟩,⟨(R u7 Z1993 7),Z5678,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3059 121),Z6504,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4618 u127 127),(R Z7814 u108 108),(R u1 Z392 1)⟩,⟨Z1288,(R Z5316 u38 38),Z1288,Z1288⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z5795 u127 127),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3422,Z6733,Z3422,Z3422⟩⟩,⟨⟨Z605,(R Z4803 u12 12),Z605,Z605⟩,⟨(R Z1601 u127 127),Z5418,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2463,(R Z6016 u108 108),Z2463,Z2463⟩,⟨Z3644,Z6858,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z821 1),(R Z4896 u12 12),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u35 (R Z1790 u3 3) 35),(R Z5545 u50 50),(R u35 (R Z1790 u3 3) 35),(R u35 (R Z1790 u3 3) 35)⟩,⟨(R u84 Z2708 84),Z6296,(R u84 Z2708 84),(R u84 Z2708 84)⟩,⟨(R (R Z3976 u12 12) u78 78),Z7069,(R (R Z3976 u12 12) u78 78),(R (R Z3976 u12 12) u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3990 u12 12),Z7080,(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R (R Z4929 u22 22) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u35 Z1821 35),(R (R Z5555 u53 53) u117 117),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u56 Z2833 56),(R Z6314 u31 31),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4340,(R (R Z7457 u31 31) u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1073 u117 117),(R Z5022 u78 78),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2012 71),(R Z5687 u50 50),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6518 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4635 u53 53) u117 117),(R Z7843 u108 108),(R u65 Z422 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5323 u53 53) u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2247,(R Z5805 u50 50),Z2247,Z2247⟩,⟨Z3430,Z6740,Z3430,Z3430⟩⟩,⟨⟨Z620,(R Z4813 u12 12),Z620,Z620⟩,⟨Z1606,(R (R Z5427 u53 53) u117 117),Z1606,Z1606⟩,⟨(R (R Z2480 u46 46) u64 64),Z6026,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3656,Z6869,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4047 u12 12) u127 127),(R Z7167 u108 108),(R u65 Z29 65)⟩,⟨(R u84 Z906 84),(R Z4953 u78 78),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1844,(R Z5587 u38 38),Z1844,Z1844⟩,⟨(R u56 (R u54 Z2891 54) 56),(R Z6366 u31 31),(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨(R u7 Z314 7),Z4422,Z7521,(R u7 Z314 7)⟩,⟨(R Z1127 u118 118),(R (R Z5050 u78 78) u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2077 u120 120),(R Z5718 u38 38),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3209 126),(R Z6596 u31 31),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z470,(R (R Z4690 u50 50) u127 127),Z470,Z470⟩,⟨Z1384,Z5344,Z1384,Z1384⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5833 u53 53) u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3489,Z6762,Z3489,Z3489⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4840 u12 12),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),(R Z5467 u50 50),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),Z6078,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3735,Z6889,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4118 u78 78) u127 127),Z7284,(R u65 Z62 65)⟩,⟨Z969,(R (R (R Z4975 u53 53) u78 78) u117 117),Z969,Z969⟩,⟨Z1899,Z5615,Z1899,Z1899⟩,⟨(R u121 Z2956 121),(R Z6416 u31 31),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4499 u53 53) u117 117),(R Z7627 u108 108),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),(R Z5256 u22 22),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2125 121),Z5754,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3323,Z6672,Z3323,Z3323⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R Z4741 u12 12) u78 78),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R Z5367 u38 38) u50 50),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u126 Z2391 126),(R (R Z5864 u53 53) u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3548,Z6798,Z3548,Z3548⟩⟩,⟨⟨(R u71 Z748 71),(R Z4859 u12 12),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1741,(R Z5494 u50 50),Z1741,Z1741⟩,⟨(R u35 Z2623 35),Z6172,(R u35 Z2623 35),(R u35 Z2623 35)⟩,⟨Z3830,(R Z6937 u31 31),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z4286,(R Z7384 u108 108),(R (R Z163 u3 3) u12 12)⟩,⟨(R u84 Z1012 84),(R (R Z4996 u50 50) u78 78),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1973 u118 118),(R Z5661 u38 38),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3021 57),(R Z6460 u31 31),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4575 u53 53) u117 117),(R Z7785 u31 31),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5294 u22 22) u53 53) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,(R Z5777 u50 50),Z2189,Z2189⟩,⟨Z3373,Z6713,Z3373,Z3373⟩⟩,⟨⟨(R u92 Z575 92),(R Z4785 u12 12),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨Z1499,(R Z5397 u50 50),Z1499,Z1499⟩,⟨Z2438,Z5986,Z2438,Z2438⟩,⟨Z3613,Z6833,Z3613,Z3613⟩⟩,⟨⟨Z803,(R (R Z4882 u12 12) u127 127),Z803,Z803⟩,⟨Z1761,Z5522,Z1761,Z1761⟩,⟨(R u56 Z2671 56),Z6236,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3881,(R Z7031 u108 108),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4006 u12 12) u38 38),(R Z7103 u108 108),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R Z4937 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u35 Z1825 35),Z5564,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6328,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4355 u53 53) u117 117),Z7466,(R Z269 u38 38)⟩,⟨Z1104,(R (R Z5030 u50 50) u78 78),Z1104,Z1104⟩,⟨(R u71 Z2023 71),(R Z5693 u50 50),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u92 Z3115 92),Z6528,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4648 u127 127),(R Z7850 u108 108),(R u65 Z430 65)⟩,⟨Z1339,Z5328,Z1339,Z1339⟩,⟨Z2254,(R (R Z5812 u53 53) u117 117),Z2254,Z2254⟩,⟨Z3446,Z6745,Z3446,Z3446⟩⟩,⟨⟨Z644,(R Z4819 u12 12),Z644,Z644⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),Z5435,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨Z2490,Z6036,Z2490,Z2490⟩,⟨Z3670,Z6875,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4062 u78 78),Z7191,(R u65 Z33 65)⟩,⟨Z917,(R Z4959 u78 78),Z917,Z917⟩,⟨Z1863,(R Z5592 u50 50),Z1863,Z1863⟩,⟨(R u57 Z2940 57),Z6382,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4434,(R Z7561 u108 108),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R Z5196 u22 22),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2081 u120 120),(R Z5730 u38 38),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z6614 u108 108),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z482,Z4702,Z482,Z482⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5350,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2334,(R Z5841 u50 50),Z2334,Z2334⟩,⟨Z3500,Z6771,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z710 7),(R Z4844 u12 12),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1677 1),(R Z5475 u50 50),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2556 u117 117),Z6094,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3756,Z6895,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4194 u22 22),Z7299,(R u65 Z66 65)⟩,⟨(R u84 Z1000 84),(R (R Z4980 u38 38) u78 78),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1921 u117 117),(R (R Z5628 u53 53) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2960 121),Z6428,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4518 u38 38),(R (R Z7656 u31 31) u108 108),(R u7 Z335 7)⟩,⟨Z1182,(R (R Z5266 u22 22) u38 38),Z1182,Z1182⟩,⟨Z2151,(R Z5760 u127 127),Z2151,Z2151⟩,⟨Z3327,Z6686,Z3327,Z3327⟩⟩,⟨⟨Z525,(R (R Z4746 u12 12) u78 78),Z525,Z525⟩,⟨Z1447,Z5374,Z1447,Z1447⟩,⟨Z2404,Z5956,Z2404,Z2404⟩,⟨Z3566,Z6805,Z3566,Z3566⟩⟩,⟨⟨Z758,(R Z4863 u12 12),Z758,Z758⟩,⟨Z1749,(R (R Z5504 u53 53) u117 117),Z1749,Z1749⟩,⟨Z2643,Z6188,Z2643,Z2643⟩,⟨Z3854,Z6944,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4298 u53 53) u117 117),Z7406,(R u84 Z181 84)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R (R Z5004 u38 38) u78 78),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨Z1977,(R (R Z5668 u53 53) u117 117),Z1977,Z1977⟩,⟨(R u57 Z3031 57),Z6484,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4590,(R (R Z7792 u31 31) u108 108),(R u71 Z367 71)⟩,⟨(R u121 Z1271 121),(R (R (R Z5302 u22 22) u50 50) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u35 Z2198 35),(R (R Z5784 u53 53) u117 117),(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨Z3384,Z6720,Z3384,Z3384⟩⟩,⟨⟨Z583,(R Z4792 u12 12),Z583,Z583⟩,⟨(R u126 Z1539 126),(R (R (R Z5404 u50 50) u53 53) u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2450 u127 127),Z5998,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3618,(R Z6848 u31 31),Z3618,Z3618⟩⟩,⟨⟨(R Z807 u78 78),(R Z4887 u12 12),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u35 Z1770 35),(R Z5531 u127 127),(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨Z2694,Z6252,Z2694,Z2694⟩,⟨Z3886,(R Z7049 u108 108),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4018 u12 12),(R Z7124 u108 108),(R u65 Z20 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z4942 u78 78),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1830,Z5570,Z1830,Z1830⟩,⟨(R (R Z2877 u117 117) u127 127),Z6340,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R Z294 u78 78),Z4370,Z7481,(R Z294 u78 78)⟩,⟨Z1110,(R (R Z5036 u50 50) u78 78),Z1110,Z1110⟩,⟨(R Z2052 u38 38),(R (R Z5698 u53 53) u117 117),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 Z3195 126),(R Z6572 u31 31),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z446,(R (R Z4659 u53 53) u117 117),Z446,Z446⟩,⟨(R (R Z1363 u28 28) u31 31),Z5333,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R Z2264 u12 12),(R (R Z5819 u53 53) u117 117),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3454,Z6750,Z3454,Z3454⟩⟩,⟨⟨(R Z650 u78 78),(R Z4830 u12 12),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u92 Z1638 92),Z5444,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R Z2502 u108 108),Z6046,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3708,(R Z6880 u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4086 u78 78),(R Z7223 u108 108),(R u1 Z37 1)⟩,⟨(R (R Z941 u3 3) u20 20),(R (R Z4965 u78 78) u127 127),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5601 u38 38),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6394,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4456 u53 53) u117 117),(R Z7584 u108 108),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),(R Z5206 u22 22),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),(R Z5736 u38 38),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3306 126),Z6628,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z489 u78 78),(R (R (R Z4719 u53 53) u117 117) u127 127),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5355,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2345,(R (R (R Z5849 u53 53) u117 117) u127 127),Z2345,Z2345⟩,⟨Z3506,Z6779,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4849 u12 12) u38 38),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),(R Z5482 u50 50),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2607 u118 118),(R Z6134 u31 31),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3760,Z6899,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4239 u22 22) u53 53) u117 117),(R Z7328 u108 108),(R u65 Z70 65)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R (R Z4985 u50 50) u78 78),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1952,Z5636,Z1952,Z1952⟩,⟨(R u121 Z2964 121),(R Z6436 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4540 u38 38) u53 53) u117 117),(R Z7708 u108 108),(R u7 Z339 7)⟩,⟨(R u84 Z1209 84),(R (R (R Z5273 u22 22) u53 53) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5766,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3341,(R Z6696 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z538,(R (R Z4771 u12 12) u22 22),Z538,Z538⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5384 u50 50),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2415,Z5964,Z2415,Z2415⟩,⟨Z3574,Z6813,Z3574,Z3574⟩⟩,⟨⟨Z774,(R Z4869 u12 12),Z774,Z774⟩,⟨Z1753,Z5511,Z1753,Z1753⟩,⟨Z2657,(R Z6200 u31 31),Z2657,Z2657⟩,⟨Z3861,(R Z6978 u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z189,(R Z4311 u127 127),(R Z7419 u108 108),Z189⟩,⟨(R Z1044 u22 22),(R (R Z5010 u38 38) u78 78),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u7 Z1987 7),Z5673,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3047 121),(R Z6498 u31 31),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z386,(R (R Z4607 u53 53) u117 117),Z7810,Z386⟩,⟨(R u121 Z1279 121),Z5313,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2237 u99 99) u108 108),Z5791,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3390,(R Z6727 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R Z594 u108 108),(R Z4797 u12 12),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1590,(R (R Z5413 u53 53) u117 117),Z1590,Z1590⟩,⟨Z2454,Z6010,Z2454,Z2454⟩,⟨Z3633,(R Z6854 u31 31),Z3633,Z3633⟩⟩,⟨⟨Z811,(R (R Z4892 u12 12) u50 50),Z811,Z811⟩,⟨(R u35 (R Z1787 u3 3) 35),(R Z5540 u38 38),(R u35 (R Z1787 u3 3) 35),(R u35 (R Z1787 u3 3) 35)⟩,⟨(R u84 Z2702 84),Z6286,(R u84 Z2702 84),(R u84 Z2702 84)⟩,⟨Z3967,(R Z7064 u108 108),Z3967,Z3967⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4034 u12 12) u53 53) u117 117),(R Z7148 u108 108),(R u65 Z25 65)⟩,⟨Z897,(R (R (R Z4948 u53 53) u78 78) u117 117),Z897,Z897⟩,⟨Z1834,(R (R Z5577 u53 53) u117 117),Z1834,Z1834⟩,⟨(R u56 Z2884 56),Z6352,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u7 Z304 7),Z4386,Z7488,(R u7 Z304 7)⟩,⟨Z1119,(R (R (R (R Z5043 u50 50) u53 53) u78 78) u117 117),Z1119,Z1119⟩,⟨Z2067,(R (R Z5711 u38 38) u50 50),Z2067,Z2067⟩,⟨(R u126 Z3202 126),(R (R Z6586 u31 31) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z459,(R Z4674 u50 50),Z459,Z459⟩,⟨(R u92 Z1372 92),(R Z5339 u127 127),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2308,(R Z5826 u50 50),Z2308,Z2308⟩,⟨Z3470,Z6758,Z3470,Z3470⟩⟩,⟨⟨Z657,(R Z4836 u12 12),Z657,Z657⟩,⟨(R u92 Z1649 92),(R (R Z5458 u38 38) u50 50),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R Z2506 u108 108),Z6058,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3725,Z6885,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4107 u53 53) u78 78) u117 117),(R Z7263 u31 31),(R u1 Z41 1)⟩,⟨(R u84 Z947 84),(R Z4969 u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1893 u38 38),Z5609,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2952 121),Z6404,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4468 u127 127),(R Z7604 u31 31),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),(R Z5245 u22 22),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),(R (R Z5741 u38 38) u50 50),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,(R Z6660 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z493,(R (R Z4736 u12 12) u78 78),Z493,Z493⟩,⟨(R u92 (R u84 Z1434 84) 92),(R (R Z5359 u53 53) u117 117),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u126 Z2380 126),(R (R Z5856 u50 50) u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3524,Z6788,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4854 u12 12) u38 38),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1734 u38 38),(R Z5488 u50 50),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2612 u118 118),Z6162,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3787,Z6924,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4254,(R Z7362 u31 31),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1008 84),(R Z4992 u78 78),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1963,(R (R Z5648 u53 53) u117 117),Z1963,Z1963⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6446,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4560,(R Z7729 u108 108),(R u7 Z343 7)⟩,⟨(R Z1232 u120 120),(R (R (R Z5288 u22 22) u53 53) u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2185 u108 108),Z5772,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3355,Z6706,Z3355,Z3355⟩⟩,⟨⟨Z544,(R (R Z4777 u12 12) u22 22),Z544,Z544⟩,⟨Z1495,(R Z5391 u50 50),Z1495,Z1495⟩,⟨Z2429,Z5974,Z2429,Z2429⟩,⟨Z3591,Z6818,Z3591,Z3591⟩⟩,⟨⟨Z782,(R Z4874 u12 12),Z782,Z782⟩,⟨Z1757,Z5516,Z1757,Z1757⟩,⟨(R Z2663 u99 99),Z6224,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3866,(R Z7007 u31 31),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4326 u38 38),(R Z7440 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1051,(R (R Z5015 u50 50) u78 78),Z1051,Z1051⟩,⟨(R u35 (R u7 Z1995 7) 35),(R Z5679 u127 127),(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,⟨(R u121 Z3060 121),Z6510,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4619 u127 127),Z7817,(R u1 Z398 1)⟩,⟨Z1296,Z5317,Z1296,Z1296⟩,⟨(R Z2241 u99 99),(R Z5796 u50 50),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3424,Z6734,Z3424,Z3424⟩⟩,⟨⟨Z609,(R Z4805 u12 12),Z609,Z609⟩,⟨(R Z1602 u127 127),Z5419,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2472,Z6018,Z2472,Z2472⟩,⟨Z3645,(R Z6859 u108 108),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4897 u12 12) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u35 (R Z1791 u3 3) 35),(R (R Z5547 u53 53) u117 117),(R u35 (R Z1791 u3 3) 35),(R u35 (R Z1791 u3 3) 35)⟩,⟨(R u84 Z2712 84),Z6300,(R u84 Z2712 84),(R u84 Z2712 84)⟩,⟨(R (R Z3982 u12 12) u22 22),(R Z7073 u31 31),(R (R Z3982 u12 12) u22 22),(R (R Z3982 u12 12) u22 22)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32114 ok32114)
