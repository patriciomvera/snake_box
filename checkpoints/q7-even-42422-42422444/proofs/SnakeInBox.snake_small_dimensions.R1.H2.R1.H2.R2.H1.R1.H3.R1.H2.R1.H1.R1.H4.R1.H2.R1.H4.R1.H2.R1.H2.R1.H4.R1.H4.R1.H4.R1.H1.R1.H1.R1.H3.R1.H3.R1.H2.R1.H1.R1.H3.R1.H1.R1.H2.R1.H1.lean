import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s31767 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963870381587218443) (lf 57349) (lf 57349)) (node (lf 125905692565667) (lf 1035926877187293236) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023044291) (lf 1080990361923141722) (lf 127008023044291) (lf 127008023044291)) (node (lf 1974385) (lf 7453250294686092181516) (lf 1974385) (lf 1974385))) (node (node (lf 1155211) (lf 7114276871) (lf 1155211) (lf 1155211)) (node (lf 130304007577771) (lf 109963377180726) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448523) (lf 1130494775867523092) (lf 14027448523) (lf 14027448523)) (node (lf 17248821441) (lf 828753601236353050) (lf 17248821441) (lf 17248821441))) (node (node (lf 12013723795) (lf 100066027552796) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 131948912394298) (lf 1482805) (lf 1482805)) (node (lf 1108007568553853078) (lf 1130507971215212582) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3309867) (lf 104465953390654) (lf 3309867) (lf 3309867))) (node (node (lf 2214830093) (lf 136349911810076) (lf 2214830093) (lf 2214830093)) (node (lf 106115691372719) (lf 9150611991234194735176) (lf 106115691372719) (lf 106115691372719)) (node (lf 195719848542276) (lf 666607513789169672) (lf 195719848542276) (lf 195719848542276)) (lf 3359079))) (node (node (node (lf 1204359) (lf 131948912001035) (lf 1204359) (lf 1204359)) (node (lf 1324114369164140550) (lf 1026919677798481972) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 48933166948361) (lf 8855473108646722584676) (lf 48933166948361) (lf 48933166948361)) (node (lf 974899) (lf 693635712381304852) (lf 974899) (lf 974899))) (node (node (lf 139275) (lf 15301927012) (lf 139275) (lf 139275)) (node (lf 16040468655) (lf 1080963973643976758) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192777) (lf 1130507970141470742) (lf 62128917192777) (lf 62128917192777)) (node (lf 3383707) (lf 12348751904) (lf 3383707) (lf 3383707))) (node (node (lf 810733704834072708) (lf 8412580074508629049372) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 846777897163456660) (lf 963875879414054976) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 6107521051) (lf 1130534359763107882) (lf 6107521051) (lf 6107521051)) (node (lf 3522869) (lf 999913478834339920) (lf 3522869) (lf 3522869))) (node (node (lf 6375596059) (lf 8855256905078282829868) (lf 6375596059) (lf 6375596059)) (node (lf 106115691389105) (lf 126450683035724) (lf 106115691389105) (lf 106115691389105)) (node (lf 16577847527) (lf 8191029983444245594120) (lf 16577847527) (lf 16577847527)) (lf 3424627))) (node (node (node (lf 2483134469) (lf 1008916274136809479) (lf 2483134469) (lf 2483134469)) (node (lf 12416589989) (lf 8412724202890844700724) (lf 12416589989) (lf 12416589989)) (node (lf 50032947060803) (lf 1130484879457419272) (lf 50032947060803) (lf 50032947060803)) (node (lf 8121147495) (lf 1071939182068498454) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433759) (lf 774704901707366428) (lf 1433759) (lf 1433759)) (node (lf 11216124835161333661712) (lf 963875879145439290) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1728595) (lf 1130512368456482842) (lf 1728595) (lf 1728595)) (node (lf 3260687) (lf 891802892078989348) (lf 3260687) (lf 3260687))) (node (node (lf 5972959255) (lf 85769021128732) (lf 5972959255) (lf 5972959255)) (node (lf 9076653869361651925142) (lf 123158187999296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025162911) (lf 1130511271360757822) (lf 123710025162911) (lf 123710025162911)) (node (lf 3522881) (lf 8781587036667273412678) (lf 3522881) (lf 3522881))) (node (node (lf 4362346513) (lf 94564040409132) (lf 4362346513) (lf 4362346513)) (node (lf 13624713411) (lf 1117019159478976588) (lf 13624713411) (lf 13624713411)) (node (lf 16175112393) (lf 6494019600652427411464) (lf 16175112393) (lf 16175112393)) (lf 774704906874748956))) (node (node (node (lf 188423) (lf 131950455947340) (lf 188423) (lf 188423)) (node (lf 10994736881380184383498) (lf 1035927976698921014) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 42336231399437) (lf 1130485979237498892) (lf 42336231399437) (lf 42336231399437)) (node (lf 25233924184) (lf 7305766419586253045782) (lf 25233924184) (lf 25233924184))) (node (node (lf 11879456909) (lf 8264952078723155656732) (lf 11879456909) (lf 11879456909)) (node (lf 8855301943827497320592) (lf 1026938369496236090) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232775720983) (lf 138003608223776) (lf 52232775720983) (lf 52232775720983)) (node (lf 3277089) (lf 8781587019075087368230) (lf 3277089) (lf 3277089))) (node (node (lf 85231410240267290920763402) (lf 8855446047466539712540) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414164371814629418) (lf 1080973869248512072) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 17181712606) (lf 1130517869235929162) (lf 17181712606) (lf 17181712606)) (lf 3342673)) (node (node (lf 15235113123) (lf 125355869110316) (lf 15235113123) (lf 15235113123)) (node (lf 13490495621) (lf 8855464093750886432854) (lf 13490495621) (lf 13490495621)) (node (lf 15906676909) (lf 7674737322161552801800) (lf 15906676909) (lf 15906676909)) (lf 819754091852234763)))) (node (node (node (node (lf 286727) (lf 1080963973643681803) (lf 286727) (lf 286727)) (node (lf 15369347237) (lf 8486367063997741006900) (lf 15369347237) (lf 15369347237)) (node (lf 8486466154191170060422) (lf 136347495776346) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 202317723467824) (lf 855785093665898508) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1155085) (lf 131950455947354) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 1026920777310109750) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893198023) (lf 1130512368053829652) (lf 13893198023) (lf 13893198023)) (node (lf 3219847) (lf 891797394520850458) (lf 3219847) (lf 3219847))) (node (node (lf 1946329107) (lf 85767947239452) (lf 1946329107) (lf 1946329107)) (node (lf 1387137825643986964) (lf 900825483691229248) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6510288983) (lf 137999850078246) (lf 6510288983) (lf 6510288983)) (node (lf 3457325) (lf 936856486981271620) (lf 3457325) (lf 3457325))) (node (node (lf 103914386137229) (lf 7896017206044386557996) (lf 103914386137229) (lf 103914386137229)) (node (lf 105565935550622) (lf 1117002666804592712) (lf 105565935550622) (lf 105565935550622)) (node (lf 125909316706469) (lf 5682272789415183171592) (lf 125909316706469) (lf 125909316706469)) (lf 3441003))) (node (node (node (lf 1335435) (lf 963875882433953856) (lf 1335435) (lf 1335435)) (node (lf 15503646887) (lf 1116991671688069172) (lf 15503646887) (lf 15503646887)) (node (lf 114912455614661) (lf 9150666049822886068324) (lf 114912455614661) (lf 114912455614661)) (node (lf 2056439) (lf 828753600833699860) (lf 2056439) (lf 2056439))) (node (node (lf 9961593097067841011718) (lf 15435874315) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 12819226791) (lf 8855446061760190873654) (lf 12819226791) (lf 12819226791)) (node (lf 101553901350691461298454544) (lf 1130517865746268182) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3260681) (lf 107758045659168) (lf 3260681) (lf 3260681))) (node (node (lf 84023517546408279781031942) (lf 105563585773596) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 65424633159703) (lf 963875880487796800) (lf 65424633159703) (lf 65424633159703)) (node (lf 745501) (lf 1130514568956166192) (lf 745501) (lf 745501)) (node (lf 3359035) (lf 1071978769453793374) (lf 3359035) (lf 3359035))) (node (node (lf 10671579287) (lf 94564040261676) (lf 10671579287) (lf 10671579287)) (node (lf 869299194305118384) (lf 1026943867054456908) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15503777959) (lf 101164196823048) (lf 15503777959) (lf 15503777959)) (lf 3424633))) (node (node (node (lf 9463472261) (lf 109960223342664) (lf 9463472261) (lf 9463472261)) (node (lf 1515685) (lf 125356405981236) (lf 1515685) (lf 1515685)) (node (lf 99739700883462732043010058) (lf 1130493675550572552) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986798647) (lf 828753600967917590) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187857) (lf 7895981168451274506268) (lf 1187857) (lf 1187857)) (node (lf 12953460911) (lf 12885426234) (lf 12953460911) (lf 12953460911)) (node (lf 1761491) (lf 1130525562596212762) (lf 1761491) (lf 1761491)) (node (lf 3227927) (lf 828759099599880230) (lf 3227927) (lf 3227927))) (node (node (lf 5972860937) (lf 963856088204754972) (lf 5972860937) (lf 5972860937)) (node (lf 106115288719541) (lf 9150611986836148224064) (lf 106115288719541) (lf 106115288719541)) (node (lf 1008928926440472734) (lf 138001460691006) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3162439) (lf 1071971067906162768) (lf 3162439) (lf 3162439))) (node (node (lf 2617548835) (lf 963864884297777196) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 16107044940) (lf 14161600707) (lf 14161600707)) (node (lf 1876169) (lf 882806691161735176) (lf 1876169) (lf 1876169)) (lf 85771235721244))) (node (node (node (lf 1237127) (lf 136348770959436) (lf 1237127) (lf 1237127)) (node (lf 95669055742090) (lf 12214288438) (lf 95669055742090) (lf 95669055742090)) (node (lf 5436448781) (lf 1130494775330652172) (lf 5436448781) (lf 5436448781)) (node (lf 2105595) (lf 882787996242837526) (lf 2105595) (lf 2105595))) (node (node (lf 14027202705) (lf 98966515908636) (lf 14027202705) (lf 14027202705)) (node (lf 3557187619) (lf 126450683035706) (lf 3557187619) (lf 3557187619)) (node (lf 103367511432038939215151174) (lf 1130500274499485732) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227941) (lf 855777393594843178) (lf 3227941) (lf 3227941))) (node (node (lf 87421711769747) (lf 1026906484061798428) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953559213) (lf 8855401035659521736776) (lf 12953559213) (lf 12953559213)) (node (lf 6913040483) (lf 138002668650576) (lf 6913040483) (lf 6913040483)) (lf 3162463)) (node (node (lf 55528357404707) (lf 131952938975276) (lf 55528357404707) (lf 55528357404707)) (node (lf 56630151028807) (lf 126458199326806) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129856929871) (lf 8191291192222633558024) (lf 62129856929871) (lf 62129856929871)) (lf 98961147199499)))) (node (node (node (node (lf 548899) (lf 105557411708939) (lf 548899) (lf 548899)) (node (lf 125906229502117) (lf 7896107282434980642868) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453701) (lf 16643981402) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175177937) (lf 7453340366678639755276) (lf 16175177937) (lf 16175177937))) (node (node (lf 81000833945388945089052676) (lf 737287) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488486564) (lf 12214435894) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040714439) (lf 1130534358286712852) (lf 16040714439) (lf 16040714439)) (node (lf 3285391) (lf 91265370996768) (lf 3285391) (lf 3285391))) (node (node (lf 3556941829) (lf 85769020981276) (lf 3556941829) (lf 3556941829)) (node (lf 99517816152213) (lf 963875879145537600) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769417) (lf 138001058709546) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244337) (lf 936857586492899398) (lf 3244337) (lf 3244337))) (node (node (lf 103364630315148) (lf 819749694074175532) (lf 103364630315148) (lf 103364630315148)) (node (lf 1581121) (lf 136352864600136) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 6493929528659879837704) (lf 1892455) (lf 1892455)) (lf 3309935))) (node (node (node (lf 1597603) (lf 105560230330379) (lf 1597603) (lf 1597603)) (node (lf 11208532105) (lf 8486466143189543338036) (lf 11208532105) (lf 11208532105)) (node (lf 114912455614601) (lf 15435907174) (lf 114912455614601) (lf 114912455614601)) (node (lf 2056419) (lf 7453376399873705295892) (lf 2056419) (lf 2056419))) (node (node (lf 1433745) (lf 868363) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 8855464076158700388406) (lf 1450033) (lf 1450033)) (node (lf 123709085524113) (lf 137999044313114) (lf 123709085524113) (lf 123709085524113)) (node (lf 3195149) (lf 130849266401312) (lf 3195149) (lf 3195149))) (node (node (lf 963857191810515078) (lf 8265042150715703230492) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015777091751) (lf 1008911876090445888) (lf 105015777091751) (lf 105015777091751)) (node (lf 1567305452923486236) (lf 1130534360165761072) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3244351) (lf 8191246185913173721150) (lf 3244351) (lf 3244351))) (node (node (lf 14966579351) (lf 864785691555921964) (lf 14966579351) (lf 14966579351)) (node (lf 1153027620231119024) (lf 1117015860944044108) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15504023753) (lf 74772696530952) (lf 15504023753) (lf 15504023753)) (lf 3539321))) (node (node (node (lf 10000375941) (lf 13422911560) (lf 10000375941) (lf 10000375941)) (node (lf 1450121) (lf 131953475846196) (lf 1450121) (lf 1450121)) (node (lf 113263322349706) (lf 138001058430984) (lf 113263322349706) (lf 113263322349706)) (node (lf 16577781975) (lf 765694405930991638) (lf 16577781975) (lf 16577781975))) (node (node (lf 5435957261) (lf 8855211860285916020764) (lf 5435957261) (lf 5435957261)) (node (lf 11879686289) (lf 13422362682) (lf 11879686289) (lf 11879686289)) (node (lf 14430134419) (lf 138000118136864) (lf 14430134419) (lf 14430134419)) (node (lf 3408153) (lf 909828290939273254) (lf 3408153) (lf 3408153))) (node (node (lf 1261056276323024904) (lf 117658213859356) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 16711622839) (lf 12885770304) (lf 16711622839) (lf 16711622839)) (node (lf 53332690018385) (lf 138001863344196) (lf 53332690018385) (lf 53332690018385)) (lf 3342663)) (node (node (lf 3422871587) (lf 9150548925446248644652) (lf 3422871587) (lf 3422871587)) (node (lf 55530236715075) (lf 1035945568885227606) (lf 55530236715075) (lf 55530236715075)) (node (lf 2040009) (lf 101164197281800) (lf 2040009) (lf 2040009)) (lf 10469212171))) (node (node (node (lf 9740205138888510980100) (lf 1008923970718318603) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131685) (lf 8412580088802280210486) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 1130512367516958732) (lf 6376005711) (lf 6376005711)) (node (lf 2105533) (lf 8191246163922941165590) (lf 2105533) (lf 2105533))) (node (node (lf 1812127763) (lf 819740899189112860) (lf 1812127763) (lf 1812127763)) (node (lf 3691405331) (lf 15033172026) (lf 3691405331) (lf 3691405331)) (node (lf 122609976631495) (lf 1130512369127571492) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227943) (lf 936849889374634032) (lf 3227943) (lf 3227943))) (node (node (lf 85772310036618) (lf 1035913683316555804) (lf 85772310036618) (lf 85772310036618)) (node (lf 12684992669) (lf 109958277054536) (lf 12684992669) (lf 12684992669)) (node (lf 7181459523) (lf 138004682096728) (lf 7181459523) (lf 7181459523)) (lf 3490145)) (node (node (lf 55528357404677) (lf 7896026217641687826484) (lf 55528357404677) (lf 55528357404677)) (node (lf 98530627489893313900199942) (lf 131955757547606) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1648379043718676558) (lf 6051207673089068548108) (lf 1648379043718676558) (lf 1648379043718676558)) (lf 98965375369268)))) (node (node (node (node (lf 1204357) (lf 9328869434) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 109963242962996) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 9150666047623862812768) (lf 44535120453641) (lf 44535120453641)) (node (lf 16174948529) (lf 828744804740546580) (lf 16174948529) (lf 16174948529))) (node (node (lf 702640716170477700) (lf 15033491552) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8707709976289488437388) (lf 8855401025763917086774) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843434569) (lf 1130494776001740822) (lf 62127843434569) (lf 62127843434569)) (node (lf 3449251) (lf 96762929217568) (lf 3449251) (lf 3449251))) (node (node (lf 12147925139) (lf 864776895462899740) (lf 12147925139) (lf 12147925139)) (node (lf 846777897163571364) (lf 1035933474257207360) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 12691900407449987498056) (lf 1130514568553513002) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3375413) (lf 936859785516154954) (lf 3375413) (lf 3375413))) (node (node (lf 4228128799) (lf 7896026213243641315372) (lf 4228128799) (lf 4228128799)) (node (lf 1441187619047604256) (lf 117654858416204) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13208400242012121219110) (lf 7305586267904576503816) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3482023))) (node (node (node (lf 1409359877) (lf 109960223096904) (lf 1409359877) (lf 1409359877)) (node (lf 1450151) (lf 98963160776756) (lf 1450151) (lf 1450151)) (node (lf 13490495625) (lf 16107044970) (lf 13490495625) (lf 13490495625)) (node (lf 1859763) (lf 693636811892932630) (lf 1859763) (lf 1859763))) (node (node (lf 1695883) (lf 16644104312) (lf 1695883) (lf 1695883)) (node (lf 62126769446929) (lf 131953610063926) (lf 62126769446929) (lf 62126769446929)) (node (lf 1080978823360086160) (lf 1130500273828397082) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3326221) (lf 891813892295540772) (lf 3326221) (lf 3326221))) (node (node (lf 2214780949) (lf 85767947386908) (lf 2214780949) (lf 2214780949)) (node (lf 100617327796375) (lf 12885639232) (lf 100617327796375) (lf 100617327796375)) (node (lf 12913153249393756454942) (lf 138002669437008) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3375425) (lf 999903577189843006) (lf 3375425) (lf 3375425))) (node (node (lf 2214830097) (lf 105564659515436) (lf 2214830097) (lf 2214830097)) (node (lf 5033730115) (lf 1117018059967332428) (lf 5033730115) (lf 5033730115)) (node (lf 1974503) (lf 6493992579054663139336) (lf 1974503) (lf 1974503)) (lf 3383707))) (node (node (node (lf 13221666949) (lf 123154631229516) (lf 13221666949) (lf 13221666949)) (node (lf 32438613270563) (lf 963870381587251254) (lf 32438613270563) (lf 32438613270563)) (node (lf 44535388921925) (lf 1130517864806744072) (lf 44535388921925) (lf 44535388921925)) (node (lf 2039929) (lf 891813891356016662) (lf 2039929) (lf 2039929))) (node (node (lf 3288604689) (lf 7084360458003596869660) (lf 3288604689) (lf 3288604689)) (node (lf 132503030833297) (lf 7114162234) (lf 132503030833297) (lf 132503030833297)) (node (lf 14094467220) (lf 138001997414432) (lf 14094467220) (lf 14094467220)) (node (lf 3244315) (lf 1071957877524906022) (lf 3244315) (lf 3244315))) (node (node (lf 50029859676187) (lf 10469720092) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711688377) (lf 109957203198024) (lf 16711688377) (lf 16711688377)) (node (lf 12986944728738332016672) (lf 1130517868967493702) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3244363)) (node (node (lf 15235063971) (lf 11543461932) (lf 15235063971) (lf 15235063971)) (node (lf 11953832472922519257092) (lf 9150593984532266614870) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1630363545429098538) (lf 7305766411889671651336) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 11543085063))) (node (node (node (lf 106507) (lf 123151745499147) (lf 106507) (lf 106507)) (node (lf 1351106279510458380) (lf 9150449851752004452406) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449731147) (lf 1130534357749841932) (lf 7449731147) (lf 7449731147)) (node (lf 17249018081) (lf 999881586957287446) (lf 17249018081) (lf 17249018081))) (node (node (lf 10403094675) (lf 8412535038512355262492) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 15301640250) (lf 12148170899) (lf 12148170899)) (node (lf 1108007568553951430) (lf 1130534359360454692) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3162411) (lf 936845485422542896) (lf 3162411) (lf 3162411))) (node (node (lf 18143888236557) (lf 1116978477548781596) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732417495893935570974) (lf 8412724213885960978504) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 15504007363) (lf 6493884492663606050824) (lf 15504007363) (lf 15504007363)) (lf 3424613)) (node (node (lf 10773348927598900822020) (lf 864790088797077556) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217821735768159698950) (lf 15033172058) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1080995317645164718) (lf 909804095509102604) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 100064886734902))))) (node (node (node (node (node (lf 155653) (lf 100064886997046) (lf 155653) (lf 155653)) (node (lf 125906229436579) (lf 864790089602433076) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023109831) (lf 1117019159478976602) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129856716849) (lf 765688908372852748) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1269899) (lf 9060565082) (lf 1269899) (lf 1269899)) (node (lf 103915460059301) (lf 963870381587398710) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448519) (lf 1130496974890811412) (lf 14027448519) (lf 14027448519)) (node (lf 3162371) (lf 7453250302382673575962) (lf 3162371) (lf 3162371))) (node (node (lf 14161207443) (lf 900805692213379100) (lf 14161207443) (lf 14161207443)) (node (lf 29140480991253) (lf 868410) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798001593970114710) (lf 1130512369261789222) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3375405) (lf 999903583229689918) (lf 3375405) (lf 3375405))) (node (node (lf 86322065875085) (lf 6715425585324827770924) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691372703) (lf 125357748158536) (lf 106115691372703) (lf 106115691372703)) (node (lf 195719848542244) (lf 828743704423596040) (lf 195719848542244) (lf 195719848542244)) (lf 3457383))) (node (node (node (lf 1335431) (lf 475147) (lf 1335431) (lf 1335431)) (node (lf 10847144912192639614982) (lf 1035926877187440692) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933703852041) (lf 126459138850916) (lf 48933703852041) (lf 48933703852041)) (node (lf 811059) (lf 8191048004439824875540) (lf 811059) (lf 811059))) (node (node (lf 253969) (lf 15301640203) (lf 253969) (lf 253969)) (node (lf 11745452199) (lf 12214550582) (lf 11745452199) (lf 11745452199)) (node (lf 101553310987325458780586000) (lf 1130511268676403222) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3178761) (lf 122058139484192) (lf 3178761) (lf 3178761))) (node (node (lf 1237015) (lf 8486367050803601473564) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 8265105220901695832128) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 138001058758704) (lf 52232909840411) (lf 52232909840411)) (node (lf 3359031) (lf 1071971072872398928) (lf 3359031) (lf 3359031))) (node (node (lf 4228112407) (lf 100067101294636) (lf 4228112407) (lf 4228112407)) (node (lf 141300197744817) (lf 7114276940) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040911047) (lf 8781325793804024987656) (lf 16040911047) (lf 16040911047)) (lf 3252619))) (node (node (node (lf 4630618117) (lf 1008916276754251848) (lf 4630618117) (lf 4630618117)) (node (lf 11879620745) (lf 9150593965840568942644) (lf 11879620745) (lf 11879620745)) (node (lf 58829979623499) (lf 1130485978969063432) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121147479) (lf 6272631657866327261206) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695903) (lf 7084324429206577840156) (lf 1695903) (lf 1695903)) (node (lf 1369155863667154960) (lf 105559156588602) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 6107619411) (lf 1130514567479771162) (lf 6107619411) (lf 6107619411)) (node (lf 3293455) (lf 936838888352776228) (lf 3293455) (lf 3293455))) (node (node (lf 5972877321) (lf 1080949679992700956) (lf 5972877321) (lf 5972877321)) (node (lf 9076626847213796245654) (lf 8486529200181396406336) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123160269340878) (lf 1130512370872401982) (lf 123160269340878) (lf 123160269340878)) (node (lf 3547567) (lf 999907975236354118) (lf 3547567) (lf 3547567))) (node (node (lf 6510092321) (lf 1035922479140929580) (lf 6510092321) (lf 6510092321)) (node (lf 14161584323) (lf 15435874380) (lf 14161584323) (lf 14161584323)) (node (lf 1974501) (lf 828755799051681800) (lf 1974501) (lf 1974501)) (lf 774704907143184412))) (node (node (node (lf 319495) (lf 131948912148491) (lf 319495) (lf 319495)) (node (lf 10994736881380117200906) (lf 100062672142390) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5167996941) (lf 1130488178260787212) (lf 5167996941) (lf 5167996941)) (node (lf 16712130745) (lf 855766398478565398) (lf 16712130745) (lf 16712130745))) (node (node (lf 14026940557) (lf 8412526031313100505116) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 117654858416186) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 138004682096672) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293473) (lf 792726998811541546) (lf 3293473) (lf 3293473))) (node (node (lf 85232590831888008332066826) (lf 9150593952646429409308) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814629402) (lf 1117002666804346952) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 140752589668560) (lf 138002265997386) (lf 140752589668560) (lf 140752589668560)) (lf 3359063)) (node (node (lf 8338730055520019054755) (lf 1035922479409578028) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369543813) (lf 125358687682646) (lf 15369543813) (lf 15369543813)) (node (lf 131957302001836) (lf 891787498916200456) (lf 131957302001836) (lf 131957302001836)) (lf 864790088797028363)))) (node (node (node (node (lf 286731) (lf 1080963975456096310) (lf 286731) (lf 286731)) (node (lf 12148056197) (lf 8855301945472603127860) (lf 12148056197) (lf 12148056197)) (node (lf 8486466157489772093574) (lf 868442) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16175194321) (lf 891813890684928012) (lf 16175194321) (lf 16175194321))) (node (node (lf 24740152582149) (lf 131950724382810) (lf 24740152582149) (lf 24740152582149)) (node (lf 97318390243469) (lf 1035927976699068470) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 1130514567077117972) (lf 14966972619) (lf 14966972619)) (node (lf 3227907) (lf 8781587012478017601562) (lf 3227907) (lf 3227907))) (node (node (lf 3556941843) (lf 1008892084880883740) (lf 3556941843) (lf 3556941843)) (node (lf 169328347742228) (lf 7896107289032050409536) (lf 169328347742228) (lf 169328347742228)) (node (lf 66526426882121) (lf 1130525563401519142) (lf 66526426882121) (lf 66526426882121)) (node (lf 3522861) (lf 107764488273988) (lf 3522861) (lf 3522861))) (node (node (lf 103364630364308) (lf 8486313016404165951532) (lf 103364630364308) (lf 103364630364308)) (node (lf 105565935485086) (lf 13422641224) (lf 105565935485086) (lf 105565935485086)) (node (lf 15369543845) (lf 675614713043927048) (lf 15369543845) (lf 15369543845)) (lf 3457387))) (node (node (node (lf 1597579) (lf 1026926274868150283) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 12080218164) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512069) (lf 131956697071716) (lf 13490512069) (lf 13490512069)) (node (lf 2023651) (lf 7453250299084138692628) (lf 2023651) (lf 2023651))) (node (node (lf 1187979) (lf 131948912394247) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 123157516910646) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573321) (lf 137998776336406) (lf 123709085573321) (lf 123709085573321)) (node (lf 3293449) (lf 108857557303328) (lf 3293449) (lf 3293449))) (node (node (lf 118209782145171) (lf 900805692481929244) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512784544503578646) (lf 8855401031261475225664) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 794701) (lf 1130517867491098672) (lf 794701) (lf 794701)) (node (lf 3391803) (lf 7305793463174249873470) (lf 3391803) (lf 3391803))) (node (node (lf 12819095707) (lf 94565114003500) (lf 12819095707) (lf 12819095707)) (node (lf 9445602264933595545776) (lf 1035951066443415628) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407143297191) (lf 882780298318970888) (lf 131407143297191) (lf 131407143297191)) (lf 3449251))) (node (node (node (lf 10000343173) (lf 1080973870792310856) (lf 10000343173) (lf 10000343173)) (node (lf 1351817) (lf 8855473082258443518004) (lf 1351817) (lf 1351817)) (node (lf 99740291233317385855918090) (lf 1130494775062216712) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7986667575) (lf 747680007421476886) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140957193) (lf 774704903854850076) (lf 1140957193) (lf 1140957193)) (node (lf 16174686383) (lf 109956263641146) (lf 16174686383) (lf 16174686383)) (node (lf 1728707) (lf 1130534358689366042) (lf 1728707) (lf 1728707)) (node (lf 3277079) (lf 855785095410728998) (lf 3277079) (lf 3277079))) (node (node (lf 5972959241) (lf 8412679153700431380508) (lf 5972959241) (lf 5972959241)) (node (lf 12416639157) (lf 125357211287616) (lf 12416639157) (lf 12416639157)) (node (lf 122609909481630) (lf 1130525565012131902) (lf 122609909481630) (lf 122609909481630)) (lf 3211591)) (node (node (lf 2885984291) (lf 8412679162496524402732) (lf 2885984291) (lf 2885984291)) (node (lf 15235342531) (lf 16643981388) (lf 15235342531) (lf 15235342531)) (node (lf 16712081609) (lf 891813890416492552) (lf 16712081609) (lf 16712081609)) (lf 85771235835932))) (node (node (node (lf 1368199) (lf 117653784674311) (lf 1368199) (lf 1368199)) (node (lf 94569476931722) (lf 7379562420672666271798) (lf 94569476931722) (lf 94569476931722)) (node (lf 1695823) (lf 1130496974353940492) (lf 1695823) (lf 1695823)) (node (lf 2056429) (lf 8781532967083465801750) (lf 2056429) (lf 2056429))) (node (node (lf 1204243) (lf 819740897981153308) (lf 1204243) (lf 1204243)) (node (lf 3557187603) (lf 7114276922) (lf 3557187603) (lf 3557187603)) (node (lf 103367511432038939215151126) (lf 138001058660388) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3309861) (lf 909820589123387434) (lf 3309861) (lf 3309861))) (node (node (lf 711654513434574986) (lf 8855464061865049227292) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953559197) (lf 9150548940839411433544) (lf 12953559197) (lf 12953559197)) (node (lf 7181475939) (lf 1130525566220091472) (lf 7181475939) (lf 7181475939)) (lf 3211615)) (node (node (lf 55528894275619) (lf 136350985551916) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630687899719) (lf 1080981565830152278) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076833871) (lf 8781587002582412951560) (lf 61030076833871) (lf 61030076833871)) (lf 98965375254580)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109955995090955) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 900818887560986676) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964805) (lf 8855464099248444571744) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175177905) (lf 891789697939456012) (lf 16175177905) (lf 16175177905))) (node (node (lf 81000834017446539126980612) (lf 1106010) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707655931444491223180) (lf 963870381855916086) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040845519) (lf 1130488178931875862) (lf 16040845519) (lf 16040845519)) (node (lf 3293443) (lf 909820588183601184) (lf 3293443) (lf 3293443))) (node (node (lf 10182836931262867980292) (lf 1080949679992553500) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103916265447573) (lf 105559156686912) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510288969) (lf 1130507971483648042) (lf 6510288969) (lf 6510288969)) (node (lf 3260721) (lf 108863999901766) (lf 3260721) (lf 3260721))) (node (node (lf 1302559) (lf 7084369473998944649260) (lf 1302559) (lf 1302559)) (node (lf 35738356162593) (lf 117653784674380) (lf 35738356162593) (lf 35738356162593)) (node (lf 65428391780391) (lf 828744803935240200) (lf 65428391780391) (lf 65428391780391)) (lf 3408241))) (node (node (node (lf 7158066364012550996100) (lf 12885426183) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368229) (lf 8855401024664405458996) (lf 1368229) (lf 1368229)) (node (lf 13490512009) (lf 9150666050922397696102) (lf 13490512009) (lf 13490512009)) (node (lf 2056403) (lf 891794095985967124) (lf 2056403) (lf 2056403))) (node (node (lf 1695889) (lf 1138794) (lf 1695889) (lf 1695889)) (node (lf 35737416605713) (lf 125356540198966) (lf 35737416605713) (lf 35737416605713)) (node (lf 132506252353681) (lf 1130493676758532122) (lf 132506252353681) (lf 132506252353681)) (node (lf 3244301) (lf 828753601907441700) (lf 3244301) (lf 3244301))) (node (node (lf 963870385950048390) (lf 8486403079600620503068) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015777091735) (lf 1026926274868363328) (lf 105015777091735) (lf 105015777091735)) (node (lf 1826911) (lf 138001461477438) (lf 1826911) (lf 1826911)) (node (lf 3277119) (lf 909831584239665214) (lf 3277119) (lf 3277119))) (node (node (lf 14966841503) (lf 864785692495446060) (lf 14966841503) (lf 14966841503)) (node (lf 1153027620096901296) (lf 15033172044) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1892581) (lf 999873890375434248) (lf 1892581) (lf 1892581)) (lf 3187075))) (node (node (node (lf 11074117765) (lf 6040420363) (lf 11074117765) (lf 11074117765)) (node (lf 1515657) (lf 136351522422836) (lf 1515657) (lf 1515657)) (node (lf 13826089098) (lf 1130507969201946632) (lf 13826089098) (lf 13826089098)) (node (lf 16577781943) (lf 7305703369191469744150) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214731785) (lf 9150359765465805717532) (lf 2214731785) (lf 2214731785)) (node (lf 16174686381) (lf 117653516156986) (lf 16174686381) (lf 16174686381)) (node (lf 14161584277) (lf 138000520839200) (lf 14161584277) (lf 14161584277)) (node (lf 3490073) (lf 936849888703545382) (lf 3490073) (lf 3490073))) (node (node (lf 1261056276323008520) (lf 1035913683048022044) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 12953526453) (lf 131954281152576) (lf 12953526453) (lf 12953526453)) (node (lf 53332690018337) (lf 1130525565414785092) (lf 53332690018337) (lf 53332690018337)) (lf 3457353)) (node (node (lf 6644097059) (lf 117659287601196) (lf 6644097059) (lf 6644097059)) (node (lf 55530505150531) (lf 117654858448982) (lf 55530505150531) (lf 55530505150531)) (node (lf 1117024664420122824) (lf 999900281473581064) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 810742494416699403))) (node (node (node (lf 9731907717) (lf 1026938369496236043) (lf 9731907717) (lf 9731907717)) (node (lf 26941055131661) (lf 8486367065097252634678) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 1130514566540247052) (lf 7449747535) (lf 7449747535)) (node (lf 1941693) (lf 8781559988681230073878) (lf 1941693) (lf 1941693))) (node (node (lf 3422740499) (lf 7896026204447548293148) (lf 3422740499) (lf 3422740499)) (node (lf 3959840787) (lf 1035953265466703930) (lf 3959840787) (lf 3959840787)) (node (lf 118211661586583) (lf 1130514568150859812) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260711) (lf 101166881636400) (lf 3260711) (lf 3260711))) (node (node (lf 86871821664394) (lf 8855473069064303984668) (lf 86871821664394) (lf 86871821664394)) (node (lf 1564735) (lf 1080973869248626760) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 1130534363252768862) (lf 15504023779) (lf 15504023779)) (lf 3514795)) (node (node (lf 55528894275589) (lf 8412535051706494795828) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217785703672605851654) (lf 136353804124246) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1648378493627318350) (lf 6272568601973985820684) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 1080962874132037643)))) (node (node (node (node (lf 1335429) (lf 125351036928011) (lf 1335429) (lf 1335429)) (node (lf 56628540137507) (lf 963869282075770932) (lf 56628540137507) (lf 56628540137507)) (node (lf 48933166964745) (lf 131956428636256) (lf 48933166964745) (lf 48933166964745)) (node (lf 141303419117745) (lf 675621313871790100) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 774698310208405636) (lf 125351439925259) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702699) (lf 117659958689846) (lf 11879702699) (lf 11879702699)) (node (lf 53331750395977) (lf 1130496975025029142) (lf 53331750395977) (lf 53331750395977)) (node (lf 3482023) (lf 104465953177632) (lf 3482023) (lf 3482023))) (node (node (lf 10537312389) (lf 7896071240443822080028) (lf 10537312389) (lf 10537312389)) (node (lf 846777897163571348) (lf 105560230428736) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 6376087635) (lf 1130517867088445482) (lf 6376087635) (lf 6376087635)) (node (lf 3391797) (lf 111063023157322) (lf 3391797) (lf 3391797))) (node (node (lf 6375612447) (lf 8412535047308448284716) (lf 6375612447) (lf 6375612447)) (node (lf 175926222913568) (lf 1080981565829988428) (lf 175926222913568) (lf 175926222913568)) (node (lf 13208400238163494748198) (lf 7453160220494521352200) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3539313))) (node (node (node (lf 2483101701) (lf 963880280480464968) (lf 2483101701) (lf 2483101701)) (node (lf 12416508041) (lf 1080962874132348980) (lf 12416508041) (lf 12416508041)) (node (lf 936859236700815496) (lf 16643981418) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1728691) (lf 101165136347158) (lf 1728691) (lf 1728691))) (node (node (lf 1302663) (lf 16643981323) (lf 1302663) (lf 1302663)) (node (lf 1369129474381414416) (lf 136351656640566) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1080987069898670224) (lf 138001058578458) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3162383) (lf 936849888569327652) (lf 3162383) (lf 3162383))) (node (node (lf 1543675913) (lf 1008892084881031196) (lf 1543675913) (lf 1543675913)) (node (lf 105015642742935) (lf 8412724209487914467392) (lf 105015642742935) (lf 105015642742935)) (node (lf 12913153249393488019486) (lf 16845832280) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3408193) (lf 1071961172301512766) (lf 3408193) (lf 3408193))) (node (node (lf 4362346525) (lf 900814488574951468) (lf 4362346525) (lf 4362346525)) (node (lf 5570601027) (lf 15301640268) (lf 5570601027) (lf 5570601027)) (node (lf 16711999689) (lf 738665111585325064) (lf 16711999689) (lf 16711999689)) (lf 105562176487435))) (node (node (node (lf 13221798021) (lf 125351037075467) (lf 13221798021) (lf 13221798021)) (node (lf 58827831877675) (lf 100061598400566) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436448843) (lf 137997836812296) (lf 5436448843) (lf 5436448843)) (node (lf 206716307161176) (lf 936849887629803542) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5436088337) (lf 810733699934355484) (lf 5436088337) (lf 5436088337)) (node (lf 12953460881) (lf 131948912148538) (lf 12953460881) (lf 12953460881)) (node (lf 1605780) (lf 138002265882656) (lf 1605780) (lf 1605780)) (node (lf 3178785) (lf 8781505954281794551846) (lf 3178785) (lf 3178785))) (node (node (lf 50029725442067) (lf 8412724189696705167388) (lf 50029725442067) (lf 50029725442067)) (node (lf 1116998273120780468) (lf 1008916274136842312) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 141302345490641) (lf 138001997561926) (lf 141302345490641) (lf 141302345490641)) (lf 3178833)) (node (node (lf 11476983971) (lf 9150593961442522431532) (lf 11476983971) (lf 11476983971)) (node (lf 13490495683) (lf 123159664394326) (lf 13490495683) (lf 13490495683)) (node (lf 1630361895557480490) (lf 855758701897170952) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 11543085067))) (node (node (node (lf 221195) (lf 123154631229530) (lf 221195) (lf 221195)) (node (lf 1351104630041640972) (lf 105565330604086) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989319) (lf 1130485979774369812) (lf 6375989319) (lf 6375989319)) (node (lf 17249018049) (lf 1071939182068957206) (lf 17249018049) (lf 17249018049))) (node (node (lf 12013707411) (lf 8486322014807327686684) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 126450951569466) (lf 12282388643) (lf 12282388643)) (node (lf 999917328870719638) (lf 1130496976098770982) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3195179) (lf 891817192172601406) (lf 3195179) (lf 3195179))) (node (node (lf 2214830107) (lf 10469851164) (lf 2214830107) (lf 2214830107)) (node (lf 1432179870104240158) (lf 1008916274808094792) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 15504007331) (lf 630578720528236552) (lf 15504007331) (lf 15504007331)) (lf 3457381)) (node (node (lf 11611185315) (lf 900818886352912436) (lf 11611185315) (lf 11611185315)) (node (lf 118211393167559) (lf 1117018059967332442) (lf 118211393167559) (lf 118211393167559)) (node (lf 131957436039342) (lf 76971719786508) (lf 131957436039342) (lf 131957436039342)) (lf 864791188308672523))))) (node (node (node (node (node (lf 286725) (lf 1026920777309929483) (lf 286725) (lf 286725)) (node (lf 12148121765) (lf 7896071253637961613364) (lf 12148121765) (lf 12148121765)) (node (lf 7896134315035445444742) (lf 15435874394) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 202317723713616) (lf 7453277316283856453644) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1400971) (lf 7114276875) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 100061598548022) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 1130500273425743892) (lf 14966989007) (lf 14966989007)) (node (lf 3187075) (lf 936849887898239002) (lf 3187075) (lf 3187075))) (node (node (lf 14161240211) (lf 85767007715356) (lf 14161240211) (lf 14161240211)) (node (lf 169328347856932) (lf 16107044922) (lf 169328347856932) (lf 169328347856932)) (node (lf 53332287348809) (lf 1130514568285077542) (lf 53332287348809) (lf 53332287348809)) (node (lf 3391789) (lf 1071961177267748926) (lf 3391789) (lf 3391789))) (node (node (lf 103914386186389) (lf 7379508371979579588652) (lf 103914386186389) (lf 103914386186389)) (node (lf 864796144030826654) (lf 8855473093253559795784) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 195719848296484) (lf 7305577260705321746440) (lf 195719848296484) (lf 195719848296484)) (lf 3359083))) (node (node (node (lf 1597575) (lf 1138746) (lf 1597575) (lf 1597575)) (node (lf 12282290339) (lf 98963160662068) (lf 12282290339) (lf 12282290339)) (node (lf 12101460473106039095364) (lf 1080989262411546724) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 679987) (lf 101165002129428) (lf 679987) (lf 679987))) (node (node (lf 647175) (lf 126450951569415) (lf 647175) (lf 647175)) (node (lf 12819226795) (lf 8412724203990356328502) (lf 12819226795) (lf 12819226795)) (node (lf 101553901283135817486237712) (lf 1130512368188047382) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3211529) (lf 130854232637472) (lf 3211529) (lf 3211529))) (node (node (lf 5838725143) (lf 864776897476165660) (lf 5838725143) (lf 5838725143)) (node (lf 30239992635415) (lf 8412679173491640680512) (lf 30239992635415) (lf 30239992635415)) (node (lf 794715) (lf 1130507971886301232) (lf 794715) (lf 794715)) (node (lf 3424567) (lf 122058139484248) (lf 3424567) (lf 3424567))) (node (node (lf 6375596055) (lf 864785690750566444) (lf 6375596055) (lf 6375596055)) (node (lf 106115557171377) (lf 136347495645260) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040911015) (lf 828747002958528520) (lf 16040911015) (lf 16040911015)) (lf 3375481))) (node (node (node (lf 2483200005) (lf 1008916277022687304) (lf 2483200005) (lf 2483200005)) (node (lf 1450149) (lf 123157382692916) (lf 1450149) (lf 1450149)) (node (lf 58829979639883) (lf 1130488177992351752) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121147447) (lf 6493992586751244533782) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695919) (lf 7379472334386467536924) (lf 1695919) (lf 1695919)) (node (lf 11879702701) (lf 105560230330426) (lf 11879702701) (lf 11879702701)) (node (lf 5839151171) (lf 1130517866014703642) (lf 5839151171) (lf 5839151171)) (node (lf 3326223) (lf 828755801064947750) (lf 3326223) (lf 3326223))) (node (node (lf 2214764553) (lf 1116978477548535836) (lf 2214764553) (lf 2214764553)) (node (lf 9076653869361651826838) (lf 1026926275271098432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123160269340830) (lf 1130514569895690302) (lf 123160269340830) (lf 123160269340830)) (node (lf 3178821) (lf 8781587038866296668234) (lf 3178821) (lf 3178821))) (node (node (lf 87046201075363972919820304) (lf 1116987273641558060) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235326147) (lf 868428) (lf 15235326147) (lf 15235326147)) (node (lf 16711983305) (lf 792708307113869320) (lf 16711983305) (lf 16711983305)) (lf 864776894657298439))) (node (node (node (lf 581639) (lf 136348502523980) (lf 581639) (lf 581639)) (node (lf 783720904639398026) (lf 1080963973643714614) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436448837) (lf 137998104789004) (lf 5436448837) (lf 5436448837)) (node (lf 17249018041) (lf 8191210135125922136086) (lf 17249018041) (lf 17249018041))) (node (node (lf 11879456905) (lf 8486313007608072929308) (lf 11879456905) (lf 11879456905)) (node (lf 3691421747) (lf 14362001466) (lf 3691421747) (lf 3691421747)) (node (lf 65427317907527) (lf 1130494776941264932) (lf 65427317907527) (lf 65427317907527)) (node (lf 3178789) (lf 101166478983210) (lf 3178789) (lf 3178789))) (node (node (lf 85232590957989897477251082) (lf 123155772080156) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1414162721943142426) (lf 13422395464) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 17181712592) (lf 1130525565817438282) (lf 17181712592) (lf 17181712592)) (lf 3178841)) (node (node (lf 1351717) (lf 126455380754476) (lf 1351717) (lf 1351717)) (node (lf 1026930679425286276) (lf 1035945569153761366) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1957999) (lf 8191246156226359771144) (lf 1957999) (lf 1957999)) (lf 900818890580885556)))) (node (node (node (node (lf 286739) (lf 12214255627) (lf 286739) (lf 286739)) (node (lf 15369412773) (lf 105565196386356) (lf 15369412773) (lf 15369412773)) (node (lf 8486466157489704943750) (lf 1117024657037197402) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194289) (lf 936849886958714892) (lf 16175194289) (lf 16175194289))) (node (node (lf 42334217805837) (lf 136347495645195) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577765) (lf 100062672289846) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714443) (lf 1130517865612050452) (lf 16040714443) (lf 16040714443)) (node (lf 3252619) (lf 90165859352608) (lf 3252619) (lf 3252619))) (node (node (lf 29139004465171) (lf 1026906483658801180) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973740181) (lf 900825485704495168) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973401673) (lf 1130534359494672422) (lf 5973401673) (lf 5973401673)) (node (lf 3178801) (lf 999906881764573252) (lf 3178801) (lf 3178801))) (node (node (lf 103364630364300) (lf 8855247897879028072492) (lf 103364630364300) (lf 103364630364300)) (node (lf 864796144030826654) (lf 9150666034429723279432) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 130307497435301) (lf 6051207670890045292552) (lf 130307497435301) (lf 130307497435301)) (lf 3244399))) (node (node (node (lf 1335443) (lf 1035933474257108999) (lf 1335443) (lf 1335443)) (node (lf 11879637157) (lf 963869282344288308) (lf 11879637157) (lf 11879637157)) (node (lf 110514274869385) (lf 136354743648356) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023635) (lf 855785094202769428) (lf 2023635) (lf 2023635))) (node (node (lf 1187975) (lf 136348502524010) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 8486529194683838267446) (lf 16040583343) (lf 16040583343)) (node (lf 132506252353743) (lf 1130525562327777302) (lf 132506252353743) (lf 132506252353743)) (node (lf 3326217) (lf 114355115524128) (lf 3326217) (lf 3326217))) (node (node (lf 118209782210711) (lf 7896107269240841109532) (lf 118209782210711) (lf 118209782210711)) (node (lf 11437512780695877238806) (lf 9150548936441364922432) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 794653) (lf 138000521166896) (lf 794653) (lf 794653)) (node (lf 3440955) (lf 882809986475393086) (lf 3440955) (lf 3440955))) (node (node (lf 14966579355) (lf 11543199788) (lf 14966579355) (lf 14966579355)) (node (lf 1153027620231151800) (lf 123152416637004) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9076870067985174806694) (lf 891787497707929608) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473785))) (node (node (node (lf 11074084997) (lf 1117002667811340360) (lf 11074084997) (lf 11074084997)) (node (lf 12416589961) (lf 126455917625396) (lf 12416589961) (lf 12416589961)) (node (lf 99740291233317385788735498) (lf 1130496974085505032) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712130775) (lf 6494019608349008805910) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214731789) (lf 8412490002516081475612) (lf 2214731789) (lf 2214731789)) (node (lf 132504104607919) (lf 109957203165242) (lf 132504104607919) (lf 132504104607919)) (node (lf 1728659) (lf 137999715434528) (lf 1728659) (lf 1728659)) (node (lf 3293463) (lf 882806693175001126) (lf 3293463) (lf 3293463))) (node (node (lf 1261056276323024916) (lf 8486466129995403804700) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 12953526455) (lf 1035933474525855808) (lf 12953526455) (lf 12953526455)) (node (lf 1843297) (lf 1130534361105285182) (lf 1843297) (lf 1843297)) (lf 3227975)) (node (node (lf 3422855203) (lf 8486466138791496826924) (lf 3422855203) (lf 3422855203)) (node (lf 8338874188302428700867) (lf 1008923970718351446) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2040049) (lf 909828288926007304) (lf 2040049) (lf 2040049)) (lf 1026906483658555403))) (node (node (node (lf 1630343) (lf 117656804606038) (lf 1630343) (lf 1630343)) (node (lf 95668988559498) (lf 864791189114060854) (lf 95668988559498) (lf 95668988559498)) (node (lf 5436465227) (lf 1130500272888872972) (lf 5436465227) (lf 5436465227)) (node (lf 2056381) (lf 7674737329858134196246) (lf 2056381) (lf 2056381))) (node (node (lf 1812111379) (lf 7084369465202851627036) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 131948912263226) (lf 3959873587) (lf 3959873587)) (node (lf 103367511405016791359471638) (lf 1130507971080994852) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162407) (lf 855785096081817648) (lf 3162407) (lf 3162407))) (node (node (lf 711654513434574986) (lf 9150611967044938924060) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12685058221) (lf 117661166649416) (lf 12685058221) (lf 12685058221)) (node (lf 6778806339) (lf 1130534362313244752) (lf 6778806339) (lf 6778806339)) (lf 3277151)) (node (node (lf 29140078338053) (lf 819754092120686644) (lf 29140078338053) (lf 29140078338053)) (node (lf 56630687883331) (lf 1117010363385987158) (lf 56630687883331) (lf 56630687883331)) (node (lf 13503521126143666995278) (lf 999873890375893000) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 963869282075574279)))) (node (node (node (node (lf 1106053) (lf 117653516009483) (lf 1106053) (lf 1106053)) (node (lf 125906229436549) (lf 8265042163909842763828) (lf 125906229436549) (lf 125906229436549)) (node (lf 40136939708425) (lf 9150612004428334268512) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507057660081) (lf 936825694213242892) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 95118293082253) (lf 737291) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488486540) (lf 8412679167994082541622) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092566125297862) (lf 137998775877654) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3318163) (lf 93464394285088) (lf 3318163) (lf 3318163))) (node (node (lf 99516339626131) (lf 10469457948) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973625493) (lf 1008911876090331200) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120967257) (lf 1130511270018580522) (lf 8120967257) (lf 8120967257)) (node (lf 3309873) (lf 999907981276201030) (lf 3309873) (lf 3309873))) (node (node (lf 2214846491) (lf 7379517379178834346028) (lf 2214846491) (lf 2214846491)) (node (lf 175926223028272) (lf 1026938369496236108) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029808136231) (lf 7010438362724686807048) (lf 61029808136231) (lf 61029808136231)) (lf 3441009))) (node (node (node (lf 1089541) (lf 12885426187) (lf 1089541) (lf 1089541)) (node (lf 12416589991) (lf 117659824472116) (lf 12416589991) (lf 12416589991)) (node (lf 14027399365) (lf 131956831289446) (lf 14027399365) (lf 14027399365)) (node (lf 2056371) (lf 909808494495481876) (lf 2056371) (lf 2056371))) (node (node (lf 1302667) (lf 1117024658043895920) (lf 1302667) (lf 1302667)) (node (lf 62126769446957) (lf 126456051843126) (lf 62126769446957) (lf 62126769446957)) (node (lf 1080987069898670280) (lf 1130494776270176282) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 3260685) (lf 765702102512386084) (lf 3260685) (lf 3260685))) (node (node (lf 963870386419851398) (lf 900805694495195164) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 101717107859607) (lf 105560230543424) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690034775) (lf 138001998348358) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309887) (lf 936853182003937342) (lf 3309887) (lf 3309887))) (node (node (lf 2214846493) (lf 864785693569187884) (lf 2214846493) (lf 2214846493)) (node (lf 1597507) (lf 1035953265466703948) (lf 1597507) (lf 1597507)) (node (lf 16712081639) (lf 1071931485487104008) (lf 16712081639) (lf 16712081639)) (lf 3219847))) (node (node (node (lf 13221601413) (lf 9328869452) (lf 13221601413) (lf 13221601413)) (node (lf 828759099600830600) (lf 864791188308705334) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13624688778) (lf 1130512367248523272) (lf 13624688778) (lf 13624688778)) (node (lf 16577650871) (lf 792716003695263766) (lf 16577650871) (lf 16577650871))) (node (node (lf 3288473609) (lf 6715425576528734748700) (lf 3288473609) (lf 3288473609)) (node (lf 106114751766673) (lf 6040420410) (lf 106114751766673) (lf 106114751766673)) (node (lf 1720516) (lf 16845832224) (lf 1720516) (lf 1720516)) (node (lf 3162395) (lf 101166210547750) (lf 3162395) (lf 3162395))) (node (node (lf 1269787) (lf 85769021243420) (lf 1269787) (lf 1269787)) (node (lf 136902151184565) (lf 136352327729216) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332689952801) (lf 1130534361507938372) (lf 53332689952801) (lf 53332689952801)) (lf 3490121)) (node (node (lf 11476967587) (lf 1035922479141044268) (lf 11476967587) (lf 11476967587)) (node (lf 55530505183301) (lf 1117010363385856086) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030076604459) (lf 1071957875511640072) (lf 61030076604459) (lf 61030076604459)) (lf 94563100622859))) (node (node (node (lf 13490069641) (lf 1035945568885194763) (lf 13490069641) (lf 13490069641)) (node (lf 24741897609229) (lf 864791191127326774) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 1130517865075179532) (lf 5302214727) (lf 5302214727)) (node (lf 140754267504828) (lf 936831191771381782) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 5570256915) (lf 819740900128636956) (lf 5570256915) (lf 5570256915)) (node (lf 12282405043) (lf 125351439925306) (lf 12282405043) (lf 12282405043)) (node (lf 122609976533143) (lf 1130517866685792292) (lf 122609976533143) (lf 122609976533143)) (node (lf 3309863) (lf 8781505959779352690736) (lf 3309863) (lf 3309863))) (node (node (lf 1286173) (lf 126454307012636) (lf 1286173) (lf 1286173)) (node (lf 35738356244535) (lf 1117002666804461640) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789635) (lf 6051162634893771505672) (lf 15369789635) (lf 15369789635)) (lf 3375461)) (node (node (lf 10773132750418740527108) (lf 8855256909476329340980) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98531217821732469624815622) (lf 1035951066443415642) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131957436235982) (lf 6493929530858903093260) (lf 131957436235982) (lf 131957436235982)) (lf 12080021515)))) (node (node (node (node (lf 1597573) (lf 126452897726522) (lf 1597573) (lf 1597573)) (node (lf 1324087979878400006) (lf 98962086920244) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 48933703852101) (lf 136354475212896) (lf 48933703852101) (lf 48933703852101)) (node (lf 9445818464107209818288) (lf 8191029990041315360788) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 774704907479523466) (lf 1080989262411497483) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11879702695) (lf 1008906378532306998) (lf 11879702695) (lf 11879702695)) (node (lf 62127843418185) (lf 1130500273559961622) (lf 62127843418185) (lf 62127843418185)) (node (lf 3514795) (lf 108863999754272) (lf 3514795) (lf 3514795))) (node (node (lf 12147990677) (lf 864776896402423836) (lf 12147990677) (lf 12147990677)) (node (lf 828761849185206420) (lf 1080969471202000960) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6376087627) (lf 138000118513706) (lf 6376087627) (lf 6376087627)) (node (lf 3424565) (lf 1071967774337515594) (lf 3424565) (lf 3424565))) (node (node (lf 2080595991) (lf 8486322023603420708908) (lf 2080595991) (lf 2080595991)) (node (lf 106115691421881) (lf 1117010363385823308) (lf 106115691421881) (lf 106115691421881)) (node (lf 16040911075) (lf 7674521149379438624776) (lf 16040911075) (lf 16040911075)) (lf 3359091))) (node (node (node (lf 4630585349) (lf 963880280748900424) (lf 4630585349) (lf 4630585349)) (node (lf 1515687) (lf 1116991671688183860) (lf 1515687) (lf 1515687)) (node (lf 1663051) (lf 136355548954736) (lf 1663051) (lf 1663051)) (node (lf 1126035161941164210) (lf 82469277925398) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1433735) (lf 16644137080) (lf 1433735) (lf 1433735)) (node (lf 1369155863667154988) (lf 900825483422728250) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 8855446076609906933904) (lf 1130507970409906202) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3211535) (lf 101166076330020) (lf 3211535) (lf 3211535))) (node (node (lf 5972877333) (lf 1026906483658948636) (lf 5972877333) (lf 5972877333)) (node (lf 7010591510958326464662) (lf 8486511185782886891584) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12913148743045081579550) (lf 138003608961118) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3440961) (lf 891820484265033796) (lf 3440961) (lf 3440961))) (node (node (lf 6509830173) (lf 7896107278036934131756) (lf 6509830173) (lf 6509830173)) (node (lf 5033746499) (lf 126450951569484) (lf 5033746499) (lf 5033746499)) (node (lf 2040039) (lf 828753600028393480) (lf 2040039) (lf 2040039)) (lf 117656804573195))) (node (node (node (lf 1105927) (lf 126450682920971) (lf 1105927) (lf 1105927)) (node (lf 10994520700901422022666) (lf 1008906378532044854) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 44535388921869) (lf 1130525561388253192) (lf 44535388921869) (lf 44535388921869)) (node (lf 25233924214) (lf 101165136805910) (lf 25233924214) (lf 25233924214))) (node (node (lf 5436219409) (lf 7896017197248293535772) (lf 5436219409) (lf 5436219409)) (node (lf 16174817457) (lf 622650) (lf 16174817457) (lf 16174817457)) (node (lf 1761367) (lf 138002668584992) (lf 1761367) (lf 1761367)) (node (lf 3211553) (lf 891803991590617126) (lf 3211553) (lf 3211553))) (node (node (lf 50031738724379) (lf 8486511165991677591580) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576050203) (lf 1026930672914759752) (lf 34638576050203) (lf 34638576050203)) (node (lf 140752589668560) (lf 1130525565549002822) (lf 140752589668560) (lf 140752589668560)) (lf 3211601)) (node (node (lf 15235080355) (lf 8855464070661142249516) (lf 15235080355) (lf 15235080355)) (node (lf 15369543875) (lf 8486529212276024311894) (lf 15369543875) (lf 15369543875)) (node (lf 16175177957) (lf 8781505937789120135176) (lf 16175177957) (lf 16175177957)) (lf 11543863340))) (node (node (node (lf 352267) (lf 126450683035659) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 900819986133090358) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 1130488178797658132) (lf 7449731143) (lf 7449731143)) (node (lf 17248952545) (lf 101165404782618) (lf 17248952545) (lf 17248952545))) (node (node (lf 14161191059) (lf 819740901202378780) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 1080990361923141690) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553951382) (lf 1130500274633703462) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244331) (lf 909831590682116158) (lf 3244331) (lf 3244331))) (node (node (lf 1946378253) (lf 9150666010240467468316) (lf 1946378253) (lf 1946378253)) (node (lf 1432179870104207390) (lf 9150593976835685220424) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 1035953273856082082) (lf 5534689829625983565832) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3506533)) (node (node (lf 12148056227) (lf 963869282075623476) (lf 12148056227) (lf 12148056227)) (node (lf 127007486189767) (lf 15301640282) (lf 127007486189767) (lf 127007486189767)) (node (lf 1080995317645164718) (lf 738667310608580620) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 900819990092513334))))) (node (node (node (node (node (lf 548869) (lf 100064887128118) (lf 548869) (lf 548869)) (node (lf 11611185285) (lf 8412580087702768582708) (lf 11611185285) (lf 11611185285)) (node (lf 8486430125394151096454) (lf 131948912394330) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 202317723713584) (lf 792710506137124876) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1663115) (lf 9329000538) (lf 1663115) (lf 1663115)) (node (lf 130303739125925) (lf 1008906378532192310) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040730831) (lf 1130507970007253012) (lf 16040730831) (lf 16040730831)) (node (lf 3195139) (lf 101165405241370) (lf 3195139) (lf 3195139))) (node (node (lf 1220629) (lf 963856087936090140) (lf 1220629) (lf 1220629)) (node (lf 169328347856916) (lf 16643981370) (lf 169328347856916) (lf 169328347856916)) (node (lf 66526963769431) (lf 1130517866820010022) (lf 66526963769431) (lf 66526963769431)) (node (lf 3440941) (lf 891820490707484740) (lf 3440941) (lf 3440941))) (node (node (lf 103914386186381) (lf 810742496027377708) (lf 103914386186381) (lf 103914386186381)) (node (lf 105565935550638) (lf 126457259802696) (lf 105565935550638) (lf 105565935550638)) (node (lf 15369789637) (lf 666607517547266056) (lf 15369789637) (lf 15369789637)) (lf 3391851))) (node (node (node (lf 1204363) (lf 900825487650652224) (lf 1204363) (lf 1204363)) (node (lf 12282355879) (lf 1080962874132234292) (lf 12282355879) (lf 12282355879)) (node (lf 12101460469257547055112) (lf 15301689444) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1666396739890462770) (lf 81369766297620) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 647199) (lf 15436144742) (lf 647199) (lf 647199)) (node (lf 16040452267) (lf 1008906379203444790) (lf 16040452267) (lf 16040452267)) (node (lf 101553901350691461298487312) (lf 1130514567211335702) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3227913) (lf 891820483057057824) (lf 3227913) (lf 3227913))) (node (node (lf 5838921751) (lf 8855301932278463594524) (lf 5838921751) (lf 5838921751)) (node (lf 34638307581975) (lf 8486466149786613104704) (lf 34638307581975) (lf 34638307581975)) (node (lf 745549) (lf 1130512369932877872) (lf 745549) (lf 745549)) (node (lf 3522871) (lf 130854232637528) (lf 3522871) (lf 3522871))) (node (node (lf 6375858207) (lf 963864884029112364) (lf 6375858207) (lf 6375858207)) (node (lf 141300197695665) (lf 737356) (lf 141300197695665) (lf 141300197695665)) (node (lf 16577781959) (lf 693629115311538184) (lf 16577781959) (lf 16577781959)) (lf 3408249))) (node (node (node (lf 4630814725) (lf 1026930675263766600) (lf 4630814725) (lf 4630814725)) (node (lf 12416491657) (lf 8486529193584326639668) (lf 12416491657) (lf 12416491657)) (node (lf 58829979607107) (lf 137997836353544) (lf 58829979607107) (lf 58829979607107)) (node (lf 7986798679) (lf 738672808166719510) (lf 7986798679) (lf 7986798679))) (node (node (lf 7600842271574581133446) (lf 774704902915325980) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132503030849709) (lf 1080969471201902650) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839151123) (lf 137999044771866) (lf 5839151123) (lf 5839151123)) (node (lf 3178773) (lf 7453250308979743342630) (lf 3178773) (lf 3178773))) (node (node (lf 5972959253) (lf 10469605404) (lf 5972959253) (lf 5972959253)) (node (lf 9076653868811560468630) (lf 8855464081656258527296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160269275294) (lf 1130517868430622782) (lf 123160269275294) (lf 123160269275294)) (node (lf 3227973) (lf 999913472794493008) (lf 3227973) (lf 3227973))) (node (node (lf 1335331) (lf 11543347244) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 1117024657037197388) (lf 13624729795) (lf 13624729795)) (node (lf 2040037) (lf 855785093397463048) (lf 2040037) (lf 2040037)) (lf 864776894657298443))) (node (node (node (lf 1122439) (lf 136347495530507) (lf 1122439) (lf 1122439)) (node (lf 783720904639398026) (lf 1116992771199549494) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388872717) (lf 1130493675819008012) (lf 44535388872717) (lf 44535388872717)) (node (lf 140754200477880) (lf 7305793441184017317910) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 14026940553) (lf 9150395794262824747036) (lf 14026940553) (lf 14026940553)) (node (lf 3959857203) (lf 123151745499194) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 1130496975964553252) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195173) (lf 7453340383171314171946) (lf 3195173) (lf 3195173))) (node (node (lf 85232590957989897410068490) (lf 8486529180390187106332) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953559221) (lf 8265105225299742343240) (lf 12953559221) (lf 12953559221)) (node (lf 1859683) (lf 1130534361910591562) (lf 1859683) (lf 1859683)) (lf 3178845)) (node (node (lf 29140078338083) (lf 11543593004) (lf 29140078338083) (lf 29140078338083)) (node (lf 1630279) (lf 8855473100950141190230) (lf 1630279) (lf 1630279)) (node (lf 62129856929895) (lf 936823495189987336) (lf 62129856929895) (lf 62129856929895)) (lf 900818886352863243)))) (node (node (node (node (lf 548883) (lf 12214951990) (lf 548883) (lf 548883)) (node (lf 15369281669) (lf 900818886621462580) (lf 15369281669) (lf 15369281669)) (node (lf 1646665) (lf 16107044954) (lf 1646665) (lf 1646665)) (node (lf 132507191877809) (lf 101164465717260) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 80999653353768227677749252) (lf 136348770959450) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 6936768500368374268044) (lf 1080963973643862070) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966972615) (lf 1130525562193559572) (lf 14966972615) (lf 14966972615)) (node (lf 3260675) (lf 101166210138144) (lf 3260675) (lf 3260675))) (node (node (lf 3557007381) (lf 1035913683047759900) (lf 3557007381) (lf 3557007381)) (node (lf 103915996995733) (lf 109964048269376) (lf 103915996995733) (lf 103915996995733)) (node (lf 8120901719) (lf 1130500274902138922) (lf 8120901719) (lf 8120901719)) (node (lf 3211569) (lf 909835988728627270) (lf 3211569) (lf 3211569))) (node (node (lf 846763051944411276) (lf 98967589650476) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 105015575691422) (lf 131954818023496) (lf 105015575691422) (lf 105015575691422)) (node (lf 1062975421309026468) (lf 6272568599774962565128) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3285391))) (node (node (node (lf 1597587) (lf 105560230330375) (lf 1597587) (lf 1597587)) (node (lf 12416508069) (lf 8412679166894570913844) (lf 12416508069) (lf 12416508069)) (node (lf 14027399367) (lf 1080990361923174502) (lf 14027399367) (lf 14027399367)) (node (lf 2023603) (lf 101165002588180) (lf 2023603) (lf 2023603))) (node (node (lf 1302673) (lf 1106026) (lf 1302673) (lf 1302673)) (node (lf 8781505959783715651750) (lf 1026920777712959542) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132506252353737) (lf 1130534358420930582) (lf 132506252353737) (lf 132506252353737)) (node (lf 3178765) (lf 122052099637280) (lf 3178765) (lf 3178765))) (node (node (lf 819742003734659206) (lf 900805693421453340) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107957911) (lf 117660629778496) (lf 101717107957911) (lf 101717107957911)) (node (lf 630813) (lf 1130525564072607792) (lf 630813) (lf 630813)) (node (lf 3473723) (lf 891817185730150462) (lf 3473723) (lf 3473723))) (node (node (lf 12819095703) (lf 7379562415175108132908) (lf 12819095703) (lf 12819095703)) (node (lf 1153027620231151792) (lf 1080987063388209228) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16711999717) (lf 936823494652723208) (lf 16711999717) (lf 16711999717)) (lf 3506553))) (node (node (node (lf 13221568645) (lf 13422878792) (lf 13221568645) (lf 13221568645)) (node (lf 1515697) (lf 12080463924) (lf 1515697) (lf 1515697)) (node (lf 13826089154) (lf 1130500272620437512) (lf 13826089154) (lf 13826089154)) (node (lf 16712130743) (lf 7453250300183650320406) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288473613) (lf 8486276978811053899804) (lf 3288473613) (lf 3288473613)) (node (lf 12953460909) (lf 1008916274136809530) (lf 12953460909) (lf 12953460909)) (node (lf 14430134467) (lf 137999849668640) (lf 14430134467) (lf 14430134467)) (node (lf 3326231) (lf 891813892429758502) (lf 3326231) (lf 3326231))) (node (node (lf 1261056275651919880) (lf 963856089278496796) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 136902151184567) (lf 126456722931776) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510338129) (lf 1130512371275055172) (lf 6510338129) (lf 6510338129)) (lf 3293511)) (node (node (lf 2886000675) (lf 963864885371519020) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 1026938369496268886) (lf 1613893) (lf 1613893)) (node (lf 1974473) (lf 936849886690279432) (lf 1974473) (lf 1974473)) (lf 1080949681804935196))) (node (node (node (lf 1122313) (lf 1008923973335646294) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 7896071254737473241142) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 1130507969470382092) (lf 5436465223) (lf 5436465223)) (node (lf 2105581) (lf 891795195497594902) (lf 2105581) (lf 2105581))) (node (node (lf 3422724115) (lf 7379517370382741323804) (lf 3422724115) (lf 3422724115)) (node (lf 3691405347) (lf 737338) (lf 3691405347) (lf 3691405347)) (node (lf 103367511432038939215052822) (lf 1130511269615927332) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3211559) (lf 891813893100847152) (lf 3211559) (lf 3211559))) (node (node (lf 86871888846986) (lf 125354795368476) (lf 86871888846986) (lf 86871888846986)) (node (lf 12685058205) (lf 1026930672914874440) (lf 12685058205) (lf 12685058205)) (node (lf 7181492323) (lf 138003608223832) (lf 7181492323) (lf 7181492323)) (lf 3318163)) (node (node (lf 55528894341157) (lf 819754093328646196) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687948871) (lf 14362165334) (lf 56630687948871) (lf 56630687948871)) (node (lf 1648379043718709326) (lf 1071931485487562760) (lf 1648379043718709326) (lf 1648379043718709326)) (lf 963869285632622644)))) (node (node (node (node (lf 1138821) (lf 9060433978) (lf 1138821) (lf 1138821)) (node (lf 8412526040113556504708) (lf 9150485879449511854132) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852103) (lf 125359358771296) (lf 48933703852103) (lf 48933703852103)) (node (lf 17248952529) (lf 675621310113693716) (lf 17248952529) (lf 17248952529))) (node (node (lf 6346382602072256233604) (lf 1138778) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709974640019669132) (lf 8486466144289054965814) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 1130493676490096662) (lf 1712209) (lf 1712209)) (node (lf 3350935) (lf 936845484885409824) (lf 3350935) (lf 3350935))) (node (node (lf 10537312403) (lf 7379562406379015110684) (lf 10537312403) (lf 10537312403)) (node (lf 103915996881045) (lf 1026926274868248640) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120901705) (lf 1130512369530224682) (lf 8120901705) (lf 8120901705)) (node (lf 3326257) (lf 1071965575314260038) (lf 3326257) (lf 3326257))) (node (node (lf 2214846487) (lf 819749695282135084) (lf 2214846487) (lf 2214846487)) (node (lf 175926223028256) (lf 1035945568885194828) (lf 175926223028256) (lf 175926223028256)) (node (lf 13208400242012121219142) (lf 7231799291609604079624) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3457393))) (node (node (node (lf 872488965) (lf 12886040640) (lf 872488965) (lf 872488965)) (node (lf 11879637129) (lf 1008905279020679220) (lf 11879637129) (lf 11879637129)) (node (lf 114912455598217) (lf 136354877866086) (lf 114912455598217) (lf 114912455598217)) (node (lf 1859795) (lf 8191264177221939052564) (lf 1859795) (lf 1859795))) (node (node (lf 1433739) (lf 16643981319) (lf 1433739) (lf 1433739)) (node (lf 62125695672337) (lf 12214681654) (lf 62125695672337) (lf 62125695672337)) (node (lf 1008921229322158224) (lf 1130496975293464602) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3293453) (lf 792723700276658212) (lf 3293453) (lf 3293453))) (node (node (lf 7896026205551422750854) (lf 963856087936237596) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642841239) (lf 1080969471202115648) (lf 105015642841239) (lf 105015642841239)) (node (lf 105784551419033653416149022) (lf 138002266783818) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3350935) (lf 8781587032269226901566) (lf 3350935) (lf 3350935))) (node (node (lf 4362346527) (lf 9150449846254446313516) (lf 4362346527) (lf 4362346527)) (node (lf 4765294659) (lf 125351439925324) (lf 4765294659) (lf 4765294659)) (node (lf 16175128777) (lf 6272631650169745866760) (lf 16175128777) (lf 16175128777)) (lf 3416479))) (node (node (node (lf 11074183301) (lf 123151745384459) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 100060658876470) (lf 1400875) (lf 1400875)) (node (lf 113263322349706) (lf 1130514566271811592) (lf 113263322349706) (lf 113263322349706)) (node (lf 1117028512710705334) (lf 855785094336987158) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 5435957257) (lf 810733698726395932) (lf 5435957257) (lf 5435957257)) (node (lf 132504104607917) (lf 123151745384506) (lf 132504104607917) (lf 132504104607917)) (node (lf 1720468) (lf 138001460477984) (lf 1720468) (lf 1720468)) (node (lf 3195163) (lf 999900283486847014) (lf 3195163) (lf 3195163))) (node (node (lf 32437673631771) (lf 1080949679992815644) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622837) (lf 963880277192048712) (lf 16711622837) (lf 16711622837)) (node (lf 53332287299617) (lf 1130514570432561222) (lf 53332287299617) (lf 53332287299617)) (lf 3195211)) (node (node (lf 12013838499) (lf 94565114265644) (lf 12013838499) (lf 12013838499)) (node (lf 55530236715013) (lf 14362034262) (lf 55530236715013) (lf 55530236715013)) (node (lf 1630363545429098570) (lf 7231979435594699227144) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 94567328989228))) (node (node (node (lf 900799099506311300) (lf 14362001419) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055082509) (lf 8855301946572114755638) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 1130525561656688652) (lf 6375989323) (lf 6375989323)) (node (lf 17249018097) (lf 8781587010278994346006) (lf 17249018097) (lf 17249018097))) (node (node (lf 10134659219) (lf 8264961085922410414108) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 1080989262411497530) (lf 12148170915) (lf 12148170915)) (node (lf 135804116066455) (lf 1130525563267301412) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326247) (lf 891809489148756016) (lf 3326247) (lf 3326247))) (node (node (lf 18143888236565) (lf 1080949679992946716) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356211743) (lf 13422510152) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369789603) (lf 6272523563778688778248) (lf 15369789603) (lf 15369789603)) (lf 3391845)) (node (node (lf 10773348923200854310916) (lf 100067638165556) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217821735768226848774) (lf 1117015860944044122) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131957436235950) (lf 7453178237092054122508) (lf 131957436235950) (lf 131957436235950)) (lf 100059450884103)))) (node (node (node (node (lf 1138823) (lf 9329000506) (lf 1138823) (lf 1138823)) (node (lf 1324114368157466630) (lf 1008905279020564532) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 44535120437257) (lf 1035953265735155812) (lf 44535120437257) (lf 44535120437257)) (node (lf 974947) (lf 7305604288900155785236) (lf 974947) (lf 974947))) (node (node (lf 774704907278172292) (lf 1117018060974129252) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12819243183) (lf 1035927976699183158) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192781) (lf 138001058545686) (lf 62128917192781) (lf 62128917192781)) (node (lf 3547567) (lf 114361557975072) (lf 3547567) (lf 3547567))) (node (node (lf 12147925125) (lf 8265006121918684200988) (lf 12147925125) (lf 12147925125)) (node (lf 846776247694688404) (lf 12885524544) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6376087579) (lf 1130525563669954602) (lf 6376087579) (lf 6376087579)) (node (lf 3473717) (lf 114361558040656) (lf 3473717) (lf 3473717))) (node (node (lf 4228112411) (lf 819749697295401004) (lf 4228112411) (lf 4228112411)) (node (lf 106115691421873) (lf 14362001484) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007367) (lf 675614716802023432) (lf 15504007367) (lf 15504007367)) (lf 3391859))) (node (node (node (lf 1409392645) (lf 109960223211592) (lf 1409392645) (lf 1409392645)) (node (lf 1368201) (lf 12080332852) (lf 1368201) (lf 1368201)) (node (lf 50033081294923) (lf 1130480481410842632) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023543) (lf 999881586956828694) (lf 2023543) (lf 2023543))) (node (node (lf 1695879) (lf 6715389547731715719196) (lf 1695879) (lf 1695879)) (node (lf 1369155862660481040) (lf 105558217064506) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1080987069898621072) (lf 1130511268944838682) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3244303) (lf 8781505953182282924068) (lf 3244303) (lf 3244303))) (node (node (lf 2214780937) (lf 1035913683047907356) (lf 2214780937) (lf 2214780937)) (node (lf 9076653869361651925158) (lf 1008911876761583680) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025162959) (lf 138004682702958) (lf 123710025162959) (lf 123710025162959)) (node (lf 3473729) (lf 936857580050448454) (lf 3473729) (lf 3473729))) (node (node (lf 53330676293661) (lf 109962706092076) (lf 53330676293661) (lf 53330676293661)) (node (lf 13356277955) (lf 1080990361923141708) (lf 13356277955) (lf 13356277955)) (node (lf 1892553) (lf 747672310840082440) (lf 1892553) (lf 1892553)) (lf 1105931))) (node (node (node (lf 73735) (lf 7114162187) (lf 73735) (lf 73735)) (node (lf 10994736873683535806474) (lf 1026920777309962294) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 5167996997) (lf 1130534357481406472) (lf 5167996997) (lf 5167996997)) (node (lf 206716307161176) (lf 999900282413105174) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 9731940489) (lf 810733700873879580) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607889) (lf 117653784674362) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232775721031) (lf 16845045792) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244321) (lf 936839987864404006) (lf 3244321) (lf 3244321))) (node (node (lf 50031738740763) (lf 1008892085552283676) (lf 50031738740763) (lf 50031738740763)) (node (lf 32439015923739) (lf 109958276939848) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101313232) (lf 1130534361642156102) (lf 15101313232) (lf 15101313232)) (lf 3244369)) (node (node (lf 12013887651) (lf 9150611975841031946284) (lf 12013887651) (lf 12013887651)) (node (lf 15369576645) (lf 1026938369899003990) (lf 15369576645) (lf 15369576645)) (node (lf 16175177901) (lf 882780299661443080) (lf 16175177901) (lf 16175177901)) (lf 819754091852234759))) (node (node (node (lf 614411) (lf 126453166162010) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 8855337975369133785142) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 137998641659924) (lf 7449862223) (lf 7449862223)) (node (lf 17248952513) (lf 84668301180954) (lf 17248952513) (lf 17248952513))) (node (node (lf 10403111059) (lf 8855256896282189807644) (lf 10403111059) (lf 10403111059)) (node (lf 819754100241744018) (lf 15435874362) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1108003719927611542) (lf 138001058676774) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3260715) (lf 936853188446388286) (lf 3260715) (lf 3260715))) (node (node (lf 18143888187405) (lf 131951865233436) (lf 18143888187405) (lf 18143888187405)) (node (lf 1432179320012849182) (lf 123158724870216) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 1876069) (lf 5682263782215928414216) (lf 1876069) (lf 1876069)) (lf 3539301)) (node (node (lf 15369281699) (lf 1026919677798334516) (lf 15369281699) (lf 15369281699)) (node (lf 127008023060679) (lf 126450951569498) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407076245678) (lf 828753600296828940) (lf 131407076245678) (lf 131407076245678)) (lf 100064886882358))))))
set_option maxRecDepth 524288 in
private def p31767 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc8c7f7500187123ffc6988ce301a6317c80081af20063fbe7f78386a00718d4314824d0685400614f82cf07153ffe3ee8cf91a1a07247ed8081071209bc336866b05620a44152826d005a3d64665807b1ffe3ec406c8ce29fff0a947ed808104da008c7f3846b1f8e031c0d98d729f63018c0548fd30d7e0e4434683870de20c8c10e47dd9fb60e24137828505163484698807d0fba064c0d981af1ae632bc6718fc700c2036405486bf0d1a1bc47d88d0d1fa63fe67ea839106460e1a7d8c7dd03263f6c1c482851a4201f41458d31036635cc7e381af195e018467180d901521aec342870d04de0aec1c88fb1070d3f2e04080988fbb338c3ee8fff18bd1f767fc80bd0fba04fc7e54fff848e34fa7fec2bb1f1208727fdc7b30dd93fe67ed838905163fde33686691fd30e3c7f4838a9fb73f6c05a8ff69fb70e247f98ce30cda19ac7ed82971fee06bc657813f1ff13fde1c48ff3053e3fda7fcc24318bd3fde7f7838a9feb1ed436b4fdb98f20e247f98ce3019a3f6c14f807904de09f41368cf9005a00c40208f59199605e404786af0d0a1b547fa838b018606cc0d784571ae632bc6b380f10a46058a7fac3891fde3fce336866b052a0a6404282a51fd93f9e1c4866d0cd602ac05780b107160b547f382951fe30a647f6c1d504d93f9e1c480af01620e2c16a8d31072202cc055826f01c6037c2298d6d19c6317c6b38fdb00be01fc7e64fc98f661d227e1c7b50d790e261c48d3e9f7f19b43348fbe82df020c0b74fbb9f9205e40408c789ebb19b43348387071e0a7c1d947d98c6a18a4034806b06863f0a1c4c38900ce02f462f8f5d19c50e2667183891a620e841c38333195e093409f8c5e87133f7c690838904e233e43ec8ce3048e317c7aecfbb035e3d727ddc38f06663d7609f8cae9eb306ac7db47d987123f7c69080c1053e34c41388cf90fb2338c3ee824718bd1f760a2813f192232bc07b812e8fb33f7c6908389053e34c41388cf9066632bc1238c5f0d4304fc6714691843a1b2c3c786f2871327647ee8fdf1a4201f43ec87dd1fce0e241c886911fd90e261c383891fbe34847f3838b05520e1c4f389ad1fba1a844f086350c5232bc1a18fbb06a20d2c26189eb131e190c7ac82e71eba1e943dc879c9fcf18cc31481b3035e06ac6b98caf1996148c6b38f8f1fce357a7f6cfed1fdf0e8469f4fed87223f7c69087d91fba01f46988fed036635cc6718fc701b23f4a7f6c66d0cd23fae1c78fe9869a0eca7f3c50309ce274a7efc0851fbd3eee7f380eb01e23eea7bdc0871ef51a4605880c5053e1a446984fe780c20e1c1c58323055204a468686cd039e08747f2c6950de93f8e24085628f0f1edc3c34fe18dea02a434a86c29fbf0a941344fdd99c63f6e0c98195032e332c6578fd981063f5a7eac1cf04393f2e1c48cae8d431a841c38fc11f9602dc06080c505520a7c1528d0d1a623484031807d1faa3f64665819519c53f660b980ff19c6065c6574fd781fe05ca7eac3910d231a446714fd385763f460548fcf8e1a1ecc35d4fcd81ba0aec38686850d7602a4236846f1f891a4606c82bb0e1a1c4c34286910d761b840548fc71ae6151c2a681c502ea3f240b78cca9f971a847e083870cda19ac3348631071e02d406181b3035635cc7e58d6708ae0f042c78249048a0eca7e5cccb19c63f243368523119606340c5805101353f260ba817702f2324463c8051012d3f1e23d84771f8b357c7c78d669f8702ec05e838e9f8302bc3cbc0b1071d1a6e34d87969f7f02c40728fbd87660e2a350c5c70d4227aa7ddcfb719951a861c486a09f730f7c26a4fb7810605ca350ccaf1ae218cc31489e71f6e26fc2d889e50ade190432e87a50d421e042cb83e709c613fc4e94fb78a2e35c27dac6330c52101c204848f09f93ece247855c9f630cc469f4389866634fa1c3c38901820e1a393c2ad0bfe030c1c5469f8d3e1c9a7cccf990e511d8e3b187289f5f197c7d6c3071f571e9c7d4c7b70e351a663d486990e7a0e527d3c64707d613a27d2c2f506353e8e0838306869f193c33d834f0ccd3e867be80328e731a8439c4f9f89923e7608e84d69f370e5c19587390e471ee43914f998f721c627cbc2e5060d1e86093832a8da71e84313469d8d3a1b4a3b1c7b90f4912ce25985648e3b1ee43b142df8f561c72166c2df059a031a7cac02d005e15f2275c64b0a12049c2754265854a09927c9c2b903820e6a25fc3d900261d143d98682896b12d405984be9f230c4407d81209f1f021c24483c708ad3e361a98f8b86ce0c627c4c6ed1f0f1ecc3864f8586d219d27c1c06d080e19442024f81880e167c2d3863c9eff02e405f80329efb075c0ec863c9ef7122c22b4f798926031a3b4c7b30ed13dde24284bc9eeb1d24280c7b30eb513ee280862d09f53dce33485649ee3315c2918c5c9edf13f427d86510a89114604383c108a11516241806d08520efc20345438a8a030c2a14f6d890a151a7b5c06701ce10dc03b4451890211427b4c215040600ca7b3c3710ce93d961b586749ec7076c1324f618cba160c7afc7a70eef1edc3bb4f5d8ad6189a7adc4ab0962031a7acc6430a1e197a0b6c10502d93d5e322865e9eab132c26680329ea717a40544f51856a18221b0c2ed06ea0d827a7c1db054608aa7a6c49d09422ec27a5c3eb0849) (ReplayFast.packedGroup 6 0x63a57ec3891a2e1a5400486290c6216b4050866b0cd2187468d8603170a105c68e4695801240cc31486310b5a06bc7ec8389014219b43358669081e413c7f98fdf0d2a31ac67d8cb71a2e033c23e9037189a412c30e8d1b0c06300457e815d031a25ca81bc037201601c410f86a300221a143a483f28d2b06bc7ec904f1fe63f7c803840f001218a431885ad0712028481b906320921a54833c08720cb1204229506381b2033c6325037a06e03740678c74a09f103c00486290c6216b40d78fd901420e248279059200e416c8319005206d418e34a903d890240f234acfdb0d2a418606c80d5188d3f6e23c847d1aad1a5681986951a0633046ab80a50baa1bc457d8bff0d1a057c82e4695a0c2029437a900b0d2a315c3a78fdaa0c332d468285d5077a2bec5ff83f302be417e3a8869781521a5c362500b8dda1bd434286950d461d3c805505b8012416404090330c5218c42d681af1fb20e240508cfb1a2e313423e80d520b6038c82f80c5207a34641de83f30e921d3c34286950d461bd40388005043d417e0d78fd9196e401c034838f018e0c8c24282211a3e1bc40d0868d20bb1afc054505b8cd619a430e9056a0b302040d782a504d20e3c142833304a9415e8029007196e345c68d8c4d08fa180c6008afd02be415605486bb0d7e1a1434686a30e9a402e8058070a0a71e8c3a65051850a09a2827c633209b10e426a504b886e18cc26a5049881e18cc81b843709a9411e37a876f0e9d40de03e90330c5218c42d6866b0cd218747ae9037014a1bb437886850d1a1c3435f903b0c0635646628d6b08fa0684054503b985e2bf412d82bea06f01f46838cb51a1611cc30181a1185e2bf4054825b0d861c5415f503380c601946814f5d80fa3d742398603185e300457e825b057e1c3434286bb0dda02a4052815f19693d766838d59014a11f437a86950e9e0fcc1fb83bd09ba3584245854a9a7f087c3eec1c704d902960e7821e814300241c48cfd014a34fc05080c90fba06bc8198d0f207640dc7ae8d2b208b036c6694fdb877a0fca7aec049039e06bc7ec8cb901023d7437786f50d121a547ed874f1a5e410e242902500c640f4694854b205e1374820cd27207f16541de83f89ebb06bc81483231eb93f6e04086fb0eae3f6c81e8d290baa097c137809aa07b0204229503b989e40e60698cd2a06f0124040866d0cd63f5e1238fd68fbb00243ee90318cda19a431a8629068640ae1d983869faf0a4404d4d3f9a7e06bc8154d3f814a02040048cfd071240c48198d0f1a7e031481581cf00c63f6465c8fd7043e16546938f8f1a5217548178d2f0a46302a81ac5cf080d3f5e81280630de21a3435f8fd7015134fe0048cfd071202948198d0f039e0204818902500c618d4318862907160e3c1a683230fb234fc1a1821d018e3f643788cb90d1a1afc05481a11a5e123c24585ad1a4e34a42ca85d515f6057c5ff50338cda19a41528fe8a06301ec03e8cb91a1e3edc152902d805a09b2815cd230fbb094c3ee502980c608747ea81c71a1e0a9413640a5871240940048cfd00c63fcc6368fdf00f2343c0529029205a40ac054838f016e3f5e6698195032e32e47eb8c9ca05f13d42a5502d839e01e403186bd0d7e1a2434686fb0de2087c2ca8d271f1e34a42ea825f04ea33a41248d22a05340a463640a5801233f47f98fdf1a1e073c6368389204a018c191821d0de21a3435f80a5205701e40c9902a814b33f47f98fdf1a1e073c0318323043a1bc434686bf18da01e481280a5205702a4814c0cd19a5409623c847d202b34a47c78d269fb711fc24084831a52349c2ea83bd0a461132052c0a51fb232e40ca8cd2814b32740cb8cd280130aa400481931fed00261c490251fb619b4334800907660e1c19d8c9f047e4052004cff31fbe0aa4117833104760e1c1c78391036606bc05287dd00123194630813f187d1f766698c4f027e3272004c07d04e6033c00440a5814a11e423f847d0fba409e7c78d5ca04b3f6c7f98fdf1ffd408e07580f11eb232da810ccc11f1e330a160c2c101514046808847318b1407e2ea8d36a03b023c15d86b120371ed438750198d92405e3d186bea02b3144809c13f19a93f6e1198fdaa023401462c80a90c060b0636182c10e2b1a5438a500fa01a33240d28c92a01b06740d08caca017001c1f9400985763f4c386800900c201943428c9b194a1be47c7825f20131754653500780f601f465b500581ba035462c50038102026a7edc2a90cda19a47ed838b071e0cc41d94ceb99d609c46884fdb835e3f6c64b8ccd027e33ac11d8c489fb706bc7ed8cd3193a04fc627823b1a453f6e1c482a901023fbc7ff81cb035606bc0d98193018619b4335829104e208f47ed500189ce04a27edc081193e01847ed84531a6d3ffe11e8d109fb701f423c85d513ae097c37d86890d7a02a406c8cb10a46338269fc66d0cd202bc7de4cef99de312420a8cf08fbb01f46948cf319b6359413880d908fe3f4a1c4c66d0cd60e247ed80810fba3f741548d3f05223fbe0ed826c9a7f3f7469f8fe787420cc41c34fdd9fba1f7467c8d0d0392018c7ed80811fce0e247ff8d31053e09fc690807d20023fbc1c7838b06460e8410e86f10f461f6435f80c708d602a27f7c3891fb609fc690807d00c606cc6b98fc701521afc34686f11faa)) (q (ReplayFast.packedGroup 6 0x354838c253188d41b60cb819d19613eb634a82bd071211e403f815701423eb464d8085054a09a4136826f005a071c64a8f5901b2324c0ca8fb09f5b19b433582570baa092464b829104e2279a440c6fb20360afa34ac00902ae40c215ec00919fe002415e8cce8bdb3eb432e42bd8012055c64c8253027e312a0abc0090d2a055a15bcd050b2a355a0abc157035e3f641c480a1001219ac3349007056e220483782bd1a0a021c7c790331a0611f483885ed0bce41b4832861ca0ef1ed4358506d981e2c1412d815f1fa33f4415f45ed8012028483883890bda41b2838c0dd019e341c81e8c68a0db0e240048f8f1a0611f481980a10cd619a483682bf0e1a1a1483889d7180e3fcc83ad03d0c3941b61388ce5049233fa2f6c6031a0e40f47f98c6904e6279a15ec389001206bc7ec8157110241bc15b900701420af47c785ed160309c467982491a6d0af61c48595039e018c0508d57160241b412f86f90df61a14344870d0dde3f54191838707220af415d8603019e356481e8c70a0db0e242ca80a10bd6179c83a903d1fe631c44ec89ad019e41b283ac0a10cd619a430e8d59181e2c1406e906d82be3ec2580c3890b2a0284335866904e209cc6788c71049640f430e8d59200a11cc3018b0104b62c12580c1cf00c6301c580906d02be1a14054870d0d7e0b0c34683910de20e1c839c3231fa941be65a8cc30b2a3e3c6604881856e06bc7ec9007014200241c4866b0cd217548378cb5110209bc13882731966318c124805320e6229430e8c38914b020445250738cda19a415a83b316a122060d78fd9039e018c12f86f90df61a14344870d0dde3f54191838707220aec06a89e711023112838c6bb0df2097c13081cb02be3394054824b01aa312a837c389056e17542908c0aa0db1aec37c80a902be098a835cd5920c635aa834cc7120c631da80bc3cf09a90ade0d78fd9200e055c1c480a1001233ec65b80630b2a345c7c79063202e346468f84790342148c05486bb0d7a1afc34286890d1a1c3436b87570de20adc834821d06460e1c1c882c30bce302a834c26f0b2a345c7c78d1908f219ac334800d002207240b1844d0892339c0ba85e7011a303c44b8c6b0c3a10c60718053012d0ade031847901521af434487570d761a143868fb1057e00442f3844c82af06bc7ec8389014200240ab8f8f20c60adc34a8cfb1a3e32dc68c847f00fe405c03181af20c6347c0d0843101523f4c35f83910d1a0e1c37883230441405e06c8cd0886306bc8318d1f0a46068403f80631fb209bc80b80a90192037406a80cf1a36313463589d50862300280bc26f00fe018c35e86bf0d121a3436b87570de2088410f8323001a00447e0838f02c6112405b8175011a02746354695810a0a941348695110306bc336866b0cd2092c1298291054a3ef215bc1af02ae418c7ec83890142002415b85ed0baa405c65a88811a15405e03e8063039e029412f86ef11571ed437d4881871200240508157035e0adc2f685d508f2095c03e866d0cd60684291888113ae0a44124824b115602a435f868d19fe1bc405248ab81aa31422f6c07d035e418c7c78fd9198634146b281a1039e11fc83442b780fa418c7c78fd904de09c413985ed0c060ad415b88ab198634146b281a100c6029423f8fe093cb405c37848ab8baa22ac4f2806320d622024f2c4790baa22ac03e866d0cd2279434686f1014a32d4672852304920ecc59a49e58d7e02a40d0819b196122ae63b8cf71ad6020402988a581c6026a2f6d0631fb2279423c85d50bda1e3434686f1114a342c03180a4914b22ac2dc88a520da2ffa455c8ab180e41b6052906b8a4632d24f2c07d20c63e3c7ec8cc31a0a359403180a508fe0684378868d0d7e02a406e89e51ac1418e247902e93cb3e3c7ec8cc3090640bc6b2847f0342418c0544157801218c431485ad02ae279457f825b1861416e029809a93cb416c0ab807d001240cc31486310b5a06bc7ec8389014219ac33489e5196a073c05286ed0dde1a14344870d0df6097c2ea8cc3207a187466280dd0c0640ea4f2c66d0cd6055c12b89e5052201f400486290c6216b41c480a10cd241ac30e8c350c062bfc6838d59039e11f412590051f62057c602506b8cda19ac0ab825713ca0a4482d807d001240cc31486310b5a0e24050903d1fb641ac68281cf014a1bbc34486fb04ba3014125815f18ae03547d8506b8baa14845ff49e5801218a431885ad13c941a67d8906381b2336a82dc157001240cc31486310b5a06bc7ec838901423fcc82d906304e62792831c07d18d2318c63280a501b206547f0505b88d63f6c824c08708a5055e0049033071202840ab869519f6345c626847d01aa41246358afd206d41660ca817901520244827c6bb0f661aba824d04902ae002434a8c4d1a2e020482d8419082a346c68a80e32097015404d504982ae002434a8c4d1a2e3fcc82d8afd8836347234ac085054a09a482c8ff282af06bc336866902ae0a941c5838f06660eca0abc695001240cc31486310b5a06bc7ec8389014219b4335900719f632dc68b847d15fa039c600815704960a4467381c9043e1bb4342870d13aa31ac0678277057d27560408049012d055e336866b04960a4467381c9043e1bc434686bf15fe25d40ab815d01520adc4ea4c0180d201dc33680490096) (ReplayFast.packedGroup 6 0x43be1ae8d208e8f1e8c3a350ed853633ea875c0f7206143a639b875084ff020413f8268a1cf0a84872c60d0bf5438e82780a88a0302a425485010d754386687835d1a49437e04281daa1971cf41cd427d810a09f41354cdf8276432a655ccdf195543761ae825ca1b706ac86cc29f0715435e03e825ca1ab431c05450d39f6e03e40c850d1853609b2867c6c3015211dc2298cda8e571edc39550cd9f6e03e4849908d18f6432e0a28c94a1931d8439b86b88e7b1ea439e46978d2e1d820edc1db054609b2380c70100261dbc34950c78f1e1b0266fccdf192a052c6214cdf828605046234cab9956337c09f8c5aa18b183c2fd50c387420e1a3d4c7ab0f5142fe36180a8a14f32f48498ca08faf424c65d473982720c1a120c2e7060d028605087390482429c3eb90bf19ad430611e8d32a17f424c650813f217b34cc1298c52a13b08bc6994fef84da344a3ebd0930cda19a484e90bd0fae19b431a86290cd60d1c1a082271fde08bc14889e6a13b1f5c33686350c5219ac4f38f87068e0d041138fef21393e1e1c88fe916051be637c8f87057542f61d790b6a1770c1c85cc10709ad42de7f48ac4a14f1ce4120866d0cd20ebc85347d78cda19ac0428081052a1f5a853d0a7196142ae0318fd5043a1f7465b50a784821ce465c8cbd07262d42120c73904821c9c65c509d845e0a4239cc0a10e723fac31a862913ce0b3c1c3838b035e093c84dc23906851ce658186350c521ce465e89e7059e3fa412790a69fd32adc1ba8b508e73093c7f44729872a1ce43944fe9a1263fa416789e69fd32d4431a862906822c0c6998375156d02860508b0291673eac18242419fd606ac7f483251a45028631a862904823fac459909b212642ac0d58fe906860e2c11c80a0a13732ec459c2411fd609bc7ef8325210606ac6588c93213632da120c2411166427465e509f85ce0c12120c8b30482427a84bcd33045e08d467682711a49090619190ab04de42b46898d33048209c4692824d212e314a85ad0491a8942ce65090b1827e335a857cd4508f23532856c08321590906699808304de33b4123824118a634948578c6f04e6344c0ea826aa15f424c6509091190f04ec64350ab9fd642960d5838ea13f0c8c459826f197a3f7c7f5838f196e06bc6498cb11976426e84d813f188922ce137909f214a0c8c45988af215632dc1358269005a076c0608cb5064e04bc64950ab916609bc84990ab215b09ac134802d01823eda855cc9b064e3ffc67d50a5a13e0dcc852909da1264272852c26f196e0214135826900360754058829b196632e413b809b18c5427e84f90a52153092465d50a784720cfa852ccb304e232e4850c24f1975427e1b990a106ea2d44852866d0cd2427a852c66d0cd20eb2851c241075d428684983732139427e12783aea13b18d43148ab7068208f41a3509b849a091c65c82711965426665e909799ae424c84ac13f1941424e0d48fd8a123020c07c818302e1423e649813f19613fae156829f02ad02860d5866d0cd202841568fea9fd306ac33686690562055c1568fe8a11b04fc845c13b18fd4226156907f890e40ae30585fa9f7f32dc2ea8cc29f7b02bc7df4f719ee23112393d07f056219b4334902b20fe1c9c1588157055a19b431a86290cd20d0c0d78fbca10f1244842c5a30bfd408e24985468e4f0ac40ab866d0cd20ecc393500180c2347c68b9023034a4002393c38704521c9a15ec47b08ee0af2841c1af06660e3a840c0f91eb141fe83682ad064a41f606190798bfe16e42fd503180d206bc81842c18bee17fc300846b058141b61588156a077336c0cb8ca6a0630ccc0975019a0da324c0ca8c94a00b064c6688195032e32dc7ec8c9a9ff302a47e186fa9fe71ecc37c4fb19a323e3c68b4fad810a0a94134826d04de071c7d84cef93ca3f52619c7a30de12e1664d8c8302763132353c7a30d4d293e2ea8d048d1b11e423e82bd9a0a3e3c68141d380c202a480c812882af0af40ab800903a640c2344c0dd0151074e12481d28d0b1ee4394432587160d341c741d3864a055c12981d31f1e329c62b8329827e336a0e9c25300c60c940ab83890142002433586690c6218a42d686890d0a33cc6788c490d1a11f42ca8a4f0c3a33d43018419170a402c2e485d1043e08846108c3303a60ca47b04a4f989233c4031903d08a2319c67790368d0b0e24050832500c600240e4868518ae0adc7ed8d5701aa087c80586958836358a342c3890142055c19286890d0a165434a468581421a340e480090c5218c42d68063043e1a1434acc55027e3362346c0d5019e401481e8c3e8d0b0e2423e86ed0d0a1c34043868d20ca0e24050866b0cd2187462c8603057e40ec1378fdf18991a368058419027e419c66e468980c6329c64b8c43194a072406a847d0b2a087c8058419082a32a42288ca28b27030c1c7432581421a5483c83891fe617547d68695057a11e403f80a1064a065c2c98271049233322c9c1cf00c6097c37c86fb0d0a1a2438686ef1ff20aea192c1cf00c63ec405482710d7e1a3437880a51faa164c1918325070e0d641a98a4f18760c1483dcfab0cb93fce7d686951fe63f7c668813f04a631327f9c6950cda19ac7f9824905213fce7f9808104de3eb434a82bd071211e403f80a1054a09b401681c71eb241b47d8907981b2))) (q (q (ReplayFast.packedGroup 6 0x32e465b839304da20d40e391268fbb19a43368731035e422c1d7847f02e2064c03e87dd196a32f46588cb9039e0e4c893508b88fe42dc0b88193018602d402f908b014232d488e9007196e3efc05485d51f1e115c35f906f19820ed41e087a3197e1d3466f511d82e2064c06180c1017602d402f826d04fe00c40e38c6300f200dc05490cf0d7616442ca87b31982442e351911ca11711fc85b87310326030405d80b500be01ec05486bf0d821e8c3c7874d0de21db43ee90fd2216333c66d8cd10a4609b429e802d211613741918132a21711fc85b819300be01ec05486bf0f461d343ee90fd0d821e3c3b686bb0f661abc06080b52266148c68c826904fe09bc8858c72a267064c29c85532266347230cc619097944ce0b880c10cda09fc0c681bd12b144c668c8523180943f606180c1016a017c21e845700620ed41e0826d1a2a33ec87e8fb08fbb11fc85b819300be01ec05486bd0f6a1d5c36b8731035e030c05a84530fb944be2ca80a4a1fb165466f47dd80f611fc0c98f5321fa351429185d50fb943f61ae851f15dd3d4e7a98cd6a1f7175457550b78e6206bc35b81710182034c06a80cb01ae32c466b8ce119c6334c6328cdd04fe40f46688f5399b60d742ea852315d51cc635b911b02e2064c06080b500be324c64c8cad00f61cc487d8f53193609b401890b7195e44bc86780d5019643f464e512f818602ec31486330b221654652910389fa103285bd11b02e2324c35b8cad0186030464c90fb0e6201ec0c9805f216d433e7f0821e9ea7446c35b8cad21f632643988171192601ec0c980c30182017c7a98caf216f17fc2fd8591043e1bd43b786c30152035406b8c9d0c1e32a27a9d11b0d6e32b487d8171192601ec0c9805f219e329c29185d5192a034c05486bd0f6a1b5c3ab87dd889a003c0bd81628d6f446c0d881b31942325435b8c9f0726093c64e46b7a23606c464c873102e2324c03d81b31942325406986350c520d1c0c980c30182017c35b821f0b221f742ff8c9d195e16546528f8f194e11e405486bb0d7a1ecc3da86af0df6440c64d835d0baa098a3eec73102e2324c03d8c9501a632840c9805f0cda19a415883af216e449465785eb224d1cc606080b5038e073c1368c9a8d6f017c88d81b1036632840b88c931932325406987dd00f618d431483470326030c060866d0cd21bd4376876f0f661b0c38686b721ea0ebc16190b70c023d4c2fd8cae8d6f06c488d8171192606cc65081930dea1dbc37887a30e621adc8818c9b06ba0dea881c1710362324c03d8c9501a6030405a826904fe09bc8858c608fbb01ec0c980c3018202d43ee86f50dda1bc43b787b30f461b0c386873101520de41ae8c9b04da09a4018826f08ae0aec6538c9d08f211b4881512d88f211f48825123a2460882895c0c301824392894c5d51a25449e02f80d501521aec35f87b30f461c3437882c3043e179c5a85125818603042ff85fb0b22180410f91239f120b0a890c26d19a1447e2f28156a23b101c20780708f3f1edc3cf8626a237048c0378caaa233073c1ae826f04b9445e551911586ea2bba889c6c101513fbe06080b5038e073c7f7511188423522887c4dd0a9a150a885c037221544362c885fea21705e40474ca39a4209f467c48718c5219a4319807d00f201fc6688c6b1a323ec47c7903d09ce140c2b18d1b0aaa21c22d5c5ab0bfd05c6651817086fb0e4c7e9417182e20df4880c13f199d3f1e23b847f08f63f1c2ff85ab08a6355a87fc3930585433e06180b508a5328e1be813f047a33521bec17102aa02840d690930326017c64c8c95195a437c06990fb193601f405486bf0f461d341be83231946329c2ea880d195d328e06180c1017602d402f8f8f08ae329401883b5078208ac651859119bf10541f9437da12606b465690fb035632840b88c9921be326c64a80d30326017c03e80a90d821e3c399837d0726327c11a8c9c98ff1554254480d818603043fdc5a50bfd05c60d690930326030402f8171101a325465680d321f61fec87f80a90d7e1e8c37887dd818202d47ea821d0fba326a3fdd093035620346508c9501a605c431a862904320d1c0aa80a100be19b433483af193a0e4c3fd9100901b01bc4068c7f01a641846694c7f82e206b48498193018602d402f8cdf027e31fc670909118ca01e484586f50ede433a845c0c1016a3f5410e87dd19a1203640680d301963194848908aa21311fc7e3480d82e2424c0d586350c5208641a381550142064c06180c100be04fc406910905a617ec55c8ce30bce3d4c4f2c9e50441442653490ad1346096c66851078c1a338a882ccdb1f1e3362858c78f0e6505c68588155014206ac849805f0cda19a464a8ca101a605c41d790f5072620d4880d093192a06ac6508393035a32b487d81931fa609bc8568c9b04b62b220b8d093035a32b487d8c9501a6055405081930186030405a805f21fe02a435d87b30d5e4404630803719be31ec07c817102ea0244047826f08a642b46538c9b08ba1754881cca9218a32ba880d093192a42440a28c7aa1ff01f403c8c9b21fb09fc63050fb88ee11ec6538f8f194942c60d58327216143e623b80a8a1ef114c6a250f59a4a0c9c64e50f3853e42927e1c01301523f0c3434fed99d2343c0428feca1e30ccc86150efa1de332a13ec1d504f9) (ReplayFast.packedGroup 6 0x31d28b8c03701251cce2ca905486f71b043c7873303420d741bd91711a520e4c66d5171890608e46b386310c5216b48b7c2b715fd442e02f808503b609b468280230062071c0ea8cf3015200ec35d90cf0f66164488582b6a2db017c7ea516ba26e45a628f85211ac9459e1618f891fa9458e236805f077a458a8b2c05f22c710641f951619faa1bb480591558f66164438691550bed457e1d08d3ca09709bc825515d80be09b40ea822d19ed456e3ad84a4a2a30214136802322a11cc61398730a2a319b4335808504d209b406381d522a145661f8915789ba04c28aac6010585454e01280c6a2a3038c14c514f810a0a9c1368031091a115a89ec591219d1ade02f8d191ac2021415380d70d6d40ae24382a7205544de043848d08a51ade136841903aa33cc116c0a9007644f20b8c0c1018605c435b80d50196035c1168cb918c6331481e90c5226d45362fd85ab1a4e183c6ac4f539ae6139c6574ccd8c6618a41f385031936347c380c4e717ad11fe63b903d1ad50af668f8c6b1a36148c81e8d18845b1adc06a80d3057a334c1168fe719a908b635b80d30196319406b8cdd207a336c15e90df19a211fc67185d519ae08b41ae8aeb08822b62116c6b701a6032c63280d719ba40f466d82bd21be334423f8ce30baa03546698171200e335c7a9835d19c206c464a80f10e0208b4666470180be00ec0e5870104c5452e7f38d109f77338c6a68fbb06ba09bc0b3800d04b945266568523194d451e6578479194d45163d1868aa2873ec42918d1ea2832bbc1ae8c9b1a3e139c29e513f815244f635d87b30d4601c20bbccd102ee320a35bc2bd04721ada89dc05f006a01c289cc4e7194d44de15e90df02e244d60508fbf199544ce2ea844ca24f148c4ac5125807a105403851218d8a02a2280c5550a0144167f38d3c901b0d74007801102ce111c13146b78d6e0af411e8d228d6f0af440686b6a0ab017c82a509786ba2b2235bc171057a1adc00490df19ae3344658835d0d6e425c15e509d8a52058284bd0df0cda19ac66a822f199a0a4413889ac9fff3e3c6b24fdb8a422baa4d2c4e703a51ade15e80c301821adc2fd8009134a0e4c86049a58d6e0af406180c10bf60024334866d075e26947ed90df02e2401c0c9805f0cd6425c7ff8ccb1a4243bc3988ac3158a0a547e98fcd088a35b481e8d669fff05c415e90df200e064c02f8ffea12f05c415e90df200e064c02f8d4d1fff3f4c7f7c5e916a13f6e15a8b51056a2b2415e90df04b63ffa4d2c6690cda0af406180c10d6e17ec00483af134a2d4c86f8393212e344a4d2c2bd0186030435b85fb001219a433683af16a6030c1c98d4d134a11e485a49a582e20af486f90070326017c7e846b7857a437c33686690cd61adc23f8009075e269411982909f9f3f6c6af84751acd269615e90df027e052c7f78d1d1f9e09c44d24fef9a9606c46504fcf872626e27e3c6bb0151269615e89a5036233dc1178d3c934b04fc64b822f193d1cc61c9835d13491ade15e80c3018202d47e3860102e20af486f90070326017c23f800901521adc35d87b30e1a43fc84e46b781523f4435d87b30e1a43fc689827119d911fe40682bd82e2064c06180c100be1adc39881af08fe17ec3008fcf196a333c6808d0b057a01ec06980a90d761ecc3868fef21fe33f27f7d12b08fd3f3e060847f0d6e02d402f8fef1f9e3384069912b1a5e0e4c89281c7039e09b468f4fcf8186030423f85ff0b2205c40c980b500be3f3c65880d3204244141368031038e115c867807f198544168038cb721fb073c867502188ee11ec8104fcf8186030423f85ff0b2217ec0c9805f00f63f3c87e9121219e11dc23d9104a243035406b8cd30c1e337287ec0c1016a071c0e791209f9f034c03d8fef0186030423f85fb0c02064c02f912b224e43f405483931f9e0b0a893c0c3018217fc05a847708f6446c1c99125038e073c1368fb0a237168c69350fd82e211fc893807b0bca030c06085fb2236064c02f869721f9449e8958cb8a237441c66950fd8186030423f85fb0c0217fc89585a30c16349c6958555216f1064254508b86ba2b9a7f7c0c3018211fc2ff85910e6206bc35b911b0326017c8538cd71fde352c03d80d3219e409e23b847b1a8a3fb67c78d42906b0b4c134447f88fe1f76671814b1ae111fe85b8731035e1adc0b8847f1a16352c66487dd1a3e0d7441a847908fa337e8138d64906b1f7468f81cf02e2332403d8193018602d402f80a90d7a1afc3da87a30df61d3413185d51aca3e3c22b8d5d076a0f042ca8cdf1aa51f760b88cc900f6064c06180c1017602d402f826d0062071c0ea845719ee359401d8479219e02a42c885950d7635743d9910a88ff42dc39881af0326017c336866908fe422c1d787dd106a01ec05486bf0f461d3487e8fed199e3404682912719f944761c98b389fdb4474334866d035e0ebc06080b5038e07247f7826d1fda334468c91278726148c59c511d88fe064c02f807b01521b043c7876d0d7e1e8c37886690cda06bc1d790cf043a16541919133223a449c66d8523222d44ce2c8847f0326030c06080bb016a35146a18d130a4609b4018840d09ba14f288ed1270726447488b512780f611fc59c9127223b148c69448358cd219b439881af075e11fc0b88193018202d465a8cbd1962)) (q (ReplayFast.packedGroup 6 0x5c413091a9087e0ca22d5c2ab0b5510fe57e826106ba10fc2228ad8a3570e4c56251a988ea336c0a58d6284c311fc0b882610a420ca66ab90630652329a350c1710d4242da8d3d06b1951469602f913ca16f357c8318cae8a3f067c03d851ea13b123c2498d5e84c32bf403d819f00be02a435f87a30e9a1af43da835d08fe05c429082610a96137434a83f10dae01ec007909c84c301ec0cf805f0152098429090b70d761ecc3ad847f090a358420c82391a52180c29384a4a347017c8ccc00700e143f62a684a8a16f09841f38afd00f6067c02f85211a0a207e15b90fc84c311fc40f82611ace2c06249918a84c32bf403d819f00be02a435f87a30e9a1af43da86fb0dae11fc0b8880d04c2031415591a50a95207e40f8afd00f6067c02f80a90d7a1ed437d835d216e341469481cf1602097285bcafd00f6067c02f80a90d7e1e8c3a686bd0f6a1bec36b86bb0f661d6c1ae825706e611fc0b8880d2346464c8cc854b055e13741f883f9083616442fa860b1ad1207e03d819f00be02a435d87b30eb611fc0b891a7053a09846b384930bf641fc2a386011ac2153485b426195fa01ec0cf805f01521afc3d1874d0d7a1ed437d86d70d761ecc3ad86a306ba11fc0b8880d2332106488783f10886117426e913b103e09842a5826f0166124c04d8c78a34f11fc8d390551acd469e57e807b033e017c05486bf0f461d3435e87b50df61b5c35d87b30eb60d7423f8171101a468c8c991990a960a848d2c4dd231a0fc28d1c17100be106488783f108861374131854b039e124c686519982e2017c8c9854b09ba0fc41fc841b0b2217fc6b85193890a124c6b6510f80be10641f8910f09452bf623f8afd2323021c678c48b08a52bf623f817122d2464c57e8fcf08f2418c194914695fb464c0cf847f00f605c402f80a90d761afc3d987a30eb61d3467890df1a322bf468b906323092bf686f805f077a2bf424282391a36343c30184190952443c1f84afd82e2017c2a584dd15fa0fc2678d19300f6067c23f8171233233c488085211aae418c2479191194d44060b88d0320c6440464c51a19a5a050c64e519f810a1afc3d186f10d761ecc386817100be349c8cf826f04d600b40e3821d06460c9c0978ca4a33f0aec1c98cd899e3021403d819f00be02a435f87a30de21d340b883e70882341415b821f0442071c0088323064e09b41fc8ca7017a137409a444180f6017c05486bf0f461d340b883bd08824674062854b09ba33c41f8519d810a1aec3d986a300be09b40ea8ce5007601c4678c41b1a1111061de808500be02a435f87a30e9a05c42ca83f909ba152c062826d038e433a0adc08500f6017c054847f02e20a6c13e827f04d209b41378023038e056c63384411aad319e334848f0a8e031c074856488831af43da86870d761ecc357807b00be33c4638803b0881056e03d805f01521af43da86870d761ecc3578c670076466c6828c69077a056a8cdc05f20c9319e35e87b50d0e1aec3d986af00f6017c6798c67077a00dc0adc15b011d466603d819f00be02a435f87a30e9a05c468c8cfb232e345c831848f2322326a8cbc17100be0ef42ca83f922c6137468d9195890a152a8c9c47f22d205c46b391931f9e418c3508caea327348404281db1a1a067c03d817100be02a435d86bf0f661e8c351874d20a2357c831848f195e46462a580f1064e463e26e81d2a0a30ef4828918d883635c2828c08502e2017c1f8807109ba00dc01d854b18f233e4062905099471afc3d186f11a4202140ed8d0d02e2017c651829b039209b410e8023005a0c8c193812f195d45a6249916923170aac3fd516982e2124c8b4917320c642148c2cd1d0286326a8b9d16b1aae345c236902b1ab145ae23a846f1a3240ac6b0516982e2124c0cf807b00be02a435f87a30e9a1bc48b4916b1a2e34fc153910ca2d7124c2a584dd033e01ec831908519f6147c64d5085854e421269fc05f1a06345c04282a71a7d45a60b884930a96137402f9105077a0fe41f88591083617fc1538d1ca20b346481586b6a0ab124c873451f81e20c9c0e9447fa2d6147c8b48f8f1aba415423f881d1a9645c46b9910508fa01ec02f81cf20cb1654867481d88fe01ec0cf835d103911fe06580d708fd20766b98087103a34bc6a990651ad5354e334866b092e180c30e8b04903b3e3c6a98d731aba11f402f80a90d7e1e8c3a686f1047235cc6ae847d02e2017c31886291a1616b40e78595044620741fb8323064e137409a8caca0ab45ac28f8d7322d23e3c6ae847d010e01ec68f81db1a1616548b991851a96067c82a51738a3e347c8b480d522e60a6c69750559aa63e3c82a8d5c9aa73e3c6ae84150832354c2288d6aa31316b48c3c59515f509fe14d827ea20b342c8828008a2bf05c414f915f0715461603d817100be02140ed82a51a1609b41c781c70646087437a876f0d8602a48b8c19519c111068b8808f0882056e0ad80128bdf180c2f79183810e017c20c91770bce460a8bbc08722ed460e254853522f145de8bb9164a303454c66e517f9a860e2c1d08d34a2fb05c48bacd0122ea0e2a8bdc323071d454e043848101d2454c22b517987e245de1da8454a2eb0e8467f4d4d87123532892c05f1abe44946aa5173810e05c406480d50196035c15e826d0046031c2408d2b04fe) (ReplayFast.packedGroup 6 0x165460246c5818a11bc03d805f091a351482f826122c511fe637827f1a2505de20c846f07ce125c03d805f033e11fc24a80a90d7a1ed436b86c509ba05dc7ae4f73805e11520bbc0bf02b205c40bb81309ebb01ec0cf805f01521b043c7876d018a02e40ac91411ea6457413684e7038e466c64c46c58d7e1e8c3a680b9083211bc02f917888ff067c237807b00be11fc054460f89be3422306c05f0d7a1afc3da87a30dae1d340ad83f088ff1234062846f0d7a1afc3da87a30dae1d340ad916504c3164430685f682ef067c06280b900f600b407580f704da059c0b1835d02ed056e0cf815900f6003c1de816706ba44120acc17108fe09840ac80c901a6035406580d719ae334c632829f0716020466e83a1090a45ba0acc15b02b2183c36282a90ff60022307c15902e201bc14e86c5071e0cec65541598c1e1b1488f86c502b211fc0b8815b0a9618d4314829f07160e3c1d0834309ea356e66c814b1ab5183e23f817102b6151c1308d4d0c1e1b146a9cd4d0ea30ab40b88ff68c1f19a415085fb0c1e159238bcf730a8d1b160ac847f02e2098434acd4320c642ca1fac17100be0ab41c5838f0bf617fc1c883230c0216442d1911b2246340a0acc15b04c205641fa918b0012113e6a4814b19ad0fd60ac815b04c211fc03d805f07ea353423e914b0e9a1e8c35f80a9032a055c66b43f582b61b1423a83f520921a521fac15b02b2113c362847508fe05c42a584dd04c20fd405b82ad21ed0fd60b8805f0bf617fc30085910c16351c6958d5307160fd41c887168d8b113c0ac847f02e2056c2a584dd04c2017c362841b1a920ab41c585fb0bfe0e4430085910c16354c69583f90e2f1d4416187370e2d354e1da83bd22ea3582362c47f02e2056c2a584dd00f6017c36280a90d761afc3d987a30d461d348cc83f08d8b09840ca9079055a335a227c15908fe05c40ad85470a9a152c26e826100f6017c2378419089e3d746a680091a4a180c25487610e6e1b14054815f1aa53d761558f5c889f1064237815908fe05c40ad85470a9a152c26e826100f6017c3a48d4d20ae057c05490fd089d415e31483e70c6216b482b4749883211bc02f8f5d055a0a9c6898d01039e1d241f883b5077a45d46a247498e921d3c3d9876f0eb61bd4254821f0c0216442fa4159847205627bac33b071d3d7623785fb0bfe18042c88f7482b3056c130847f00f605c402f90e71a9a11f47ae914b0e9a1e8c35f80a9032a056466d8cd7053e46020acc26102b6439c6a6847d00f6017c23f914b0e9a1e8c35f80a902b2057c0ca87490f661abc0aa866d087a46bc8d68089006e0244221818d1221452e23e83e702e2152c26e805f22960ed41de9175056e1a541fb5175810e115a8b7c7d9018d452e23e81710a96137402f83f107f2106c2ca8d089ebb09840ad90e71a9a11f423f81710a96137403d805f0832452c2278f5d0b2a02a40ca8cce9ebb017c0ad847f02e2152c26e826107ce439c6a684192296113c23e86290c6216b403d8f5d15fd3dd61fb8f750951113e23e83e70d7e1e8c3a683f107ee0ed422782b6a2971064130815b21ce353423e847f02e2151c2a6854b09ba01ec02f83bd07e21d243a687b30f461d6c35f84a3088645ba7aec15f0151056e130847f091e124c0ad8d4302ae05c4062826108fe123c8bf815b84c211fc249848502b6351c0ab8171018a098423f848502b6351c1c583a11a71056e130847f0926122c8a5815b001214846a2415b88fe124c24286690cd6452c30e82611a9a056c20c848b091e11ac03d815500be18c431485ad1eba175487e916f8152057c5814f5d82e2017c69482b71eb943f635f87a30e9a1aec3d9875b0832017c1de916307e2165426e8cfd0a86180c87e514b8472098423f815b091603140b8914b22de35141c583a11a6d45be23f84930c52123c31885ad04c2353406281710baa2bec2ca9174a297098423f84931a9a056c245846b018a01ec0b8805f02be02a435f87a30e9a1bc48be81cf0b2a458c111917b1a89056e23f849304c2056c8a590df0012344a8a5c47f09261214334866b02b6187420c82611a9a122c247846b018a02e40aa86310c5216b4229826904de11040af905795fe16546a98cfc888301ec02f84411a521ac63018fd088a7017c0378d0f19f6165482b415b84c2056c86f914b1a25056e130847f09263534245848f08d601ec02f86310c5216b4229916f0d62056c13f8cfb232e401482f415b82b6065463246b188ba2b72229c26108fe11ac062807b02e2057c0ae86b108a6056c13f8d1307160e84688415b84c211fc2498d4d091611ac0ad8c6a8d63098423f84931a9a122c235815b1a31114e01b83bd08ba024435986b10f461ed43a6875d221d098623f81710c6a18a41b982610192034c06a80cb01ae334c8d6835d18ca02042298d512362412466d8cd9199e418c8738347192a338c8d9c3270baa298a6a8c485091e3562229c26101a6032c632808101aa334c8d6835d019205c46a891b108a646ba8d8c06b053a031a6a8c47f091635428d7c3e70c6218a487385ad19b6338c66785d5230d2bf66b08d6d0baa2bf28d6ccd104fe31928c4cc7504fe346a6a8c26101ae11fc24285211ac12bf61f386310c524624683426188fe4644130443f88e6462c7e24329883610546a8426188fe)))) (q (q (q (ReplayFast.packedGroup 6 0x31fa0bbc15902ee0dec6a383ed08d6141c85786191fd90fb60bb837b1a8e05640b883ed1a96335c24285070c32350c831909487db05dc1bd8d4701d2056403d817100be06841f685071a9a02a435e87b50dae1d5c30c8d4300da3e3c6a286a1018e0a6c68985d52266112c007852f02c51a860429129110d18666a690b31a01141e15090c487db05dc1bd8d471a02056431886290906121c82b8d4286f705640b886350c520dec23583ed21ce141c1fb8f8f20c60d1c8a386a10d1a0c9c55143f788d60fda283c46b07ce0fde8248fce87db11ac1f691091ae611f423c8fff22310fb623590e686f70dec0bb83ed033e01ec02f817121ce02a435f87a30e9a0fdc8a5806f1ab6418c65543f782e2152c26e805f0d4246341fb43ed82b218c43148485091e124c8c98d511fee341a1bdc17702b205c41bd83ed1a0e03a45778893112e031c1ae90ec87db067c03d805f02ee0dec87380a90d821e3c3b6815907da0f9c41a91051f1e0f9c036819f00f605c430c85071f620a6c88546199ad6347c07486c48a0f01b40cf815902e214f444b85390a9a328c063829b1a36141c20786188a0f15340ac8b77097634742e585071821328e0aa866d01d203848c48cdd031a31c60bc9126906b067c03d805f01521af43da87570df61b5c0ac8d6d19463f14074835d039e2034224881902ca0974046817504de027463c43ed82ee05640b886310c5216b488c8f5d0d7a1ed437d86d7033e056403d8d6d194603a41ae8fbb02c90dee0cf817702b201ec02f80b9018a0fb405486bb0f661abc372837b106a120c577835d1a36462413e826d04d200dc67a801b005a071c13781f5011e0c040878175024232321bdc19f00f6017c05486c10f1e1db40ac86310c520f9c2d6837b0c1f342c307853c86f705647ae819f00f6017c05486bd0f6a1d5c37d86d702b235cc6b68ca309020dec1ae8695901a0594297844887db03140cf817700f6017c2468487092235846ac83bd01521afc3d1874d04c20fcc20d8d6882ef31c41f68d0102ee05640b88d4f21ce353434a90b38c6218a41f38ff69a9f056403d848f0926122c6a18d4d1a8a16541de91631a9e1d2c684c7b50ead0fb61f68c7188d611bc239846d21ce3f121f6c177092e05c433483ed15d315942a346c5810a0a6c06343fd80be10641fb43ed833e05dc0ac807b00be123c249848b01521aec35e86bf0f661ed43d1875b0eae1d341f68d031a0a34341de86c5221d0fb603d819f00be02a435e87b50eae1bec35d87b30d5e122c24780c5017205641fe8419213a355c1f6844b089217540038c7087fb01ec0cf805f01521af43da87570df61aec3d986a30c52124c318848f0b5a122c05f815907fa355c1f68733a34611221fec07b033e017c05486bf0f461d3435e87b50dae05640b883fd06ba059c57480eb001e03c42ca83f122ae32ba1fec07b033e017c0548733194505de0ac807b00be05dc1fe8cdf1a12352c6808d43034201b47c78d4521ce353405486bb0d7a1ecc3da86a30eae353c1da80112346103c87b4cdf88e211b466f4d09833e0ff40bb815900f605c402f90e701521b043c7876d223234247c7807b033e017c05481592166446c88286c10f1e1db435e87b50eae067c0ac807b21f9446e207806d00f6067c02f83b5002243de89e8406a167056485991051f1e01b4360878f0eda1af43da8757033e056403d8171194643dc29c85511a3a0a6c88582d90892127c60751198c6218a46af85ad180a2bbc60588930bce0d746078d1705360b626b7c05f01521aec3d986a300e2001486742d9810a09a416c80c687fb05dc0ac807b00be02e4062846b07fa352c6a181a11f1e12446a28d4d01521aec35e87b30f6a1abc3ab8d4f000e35bc68985d508b6112a6b7c27f04d231bc137845d0125353e89984491a26117413f8c6e87fb11ac0bb815900f6017c0cf8d4f01521af436087b50f1e1d5c3b688351f1e0ff46b790fd220b0d7457750fda1ee14e424d8ba6a1ef359468f844904fe117463b4d6f82ee017c0ac8d4f08d601ec0cf80a9106a1b043c7876d21ee0ff4211840f0d7e1e8c37880bf076a00446b784dd0812164410f4d6f833e11ac29e8d6ea1ef067c2358d099a1614e42a88d0887fb056485990f718162ddc1fe8c050bce173c60750f78d7a1ed43ab86d7033e11ac05980b902b201ec7e28ca308920d7422c845d02ca355463c817500aa0262859c6bb0f661a8c8d14835818a02e40ac86310c52357c2d68aef181630141ae85e71a2e20d46074d4f833e11ac06280b900f612342488d571a0602a435d86bd0f661ed435786d70df61d5c1f68449000e2034638cd1704fe09a4638826f01250fb605980b900f6116422e8d4f18e209fc02a8d172232026a0bbc1590c6218a41f3817721ce16b41f6908b9a023d746a643ed82ee11bc03d805f033e0fb405446c5a266117467d827f18d10fb602f846f08320f9c87386bf0f461d341fb86bd0f6a1d5c36b86bb0f661d6c0cf86290c6216b43629049092e19a42b1841908de0f9c0ac807b07da459415b8595089a342c66785e718fd1b1624b86690ac605646b98ce31946155484543ed82b201ec00783bd07da058c66d81bd17e90fde1f383f107ee0ed41de9175056e359a0bbc3e702b218c431481771a9634040d086c520af35347fbc5ad1ebb) (ReplayFast.packedGroup 6 0x187420c81710d761afc3d987a30d461d3437883fd09ba152c2db84411ea601a426e817100be34347a98071000a087419181348b6f0f9c31486310b5a33f47ae8d3082b708b420c815902b60ab42fd85ff0b6e2dda0adc22d231605c40ad819f0c32152c2a384dd0a9a1d220adc22d083201ec0b8805f02b602a435d86bd0d7e1ecc3da87a30d461b5c3a686f10d6e0d746808d6f1faa01c42c88323000e17fc1f880bd09ba049c09a8ca0858301ec02f817701521afc3d1874d0d7a1ed436b825702b205c4870881702ce03ac00780f107e2455c64e415b858208b420c807b00be02a4272914f054e44340ad44e580f6017c05486bf0f461bc435e87b50dae1aec3d9870d0d46056467d8d131ade01c42c88003000a17d40b3821d0c020dd416142c182ee3494687914f054e45a42728d2e845b125c0bb81590cd219ac11690df0582002430e860d0d9e067c30c8d4d1a26122c30187179a8a175460346cf82b205dc11690df05820024229c60d083201ec02f80a90d761af43d987b50d461d6c36b84530d6e0d746a68603095214ac25246b782b201ec02f87168c1b43845774453892e19a4335861d1a1e3484220c603181d0b0611680c502e2124c16086191eea4032160c48d092608b486f80c5083205c402f844107160e3c1c8832306620cec229841902ee01ec02f80a90d7e1e8c3a686c9106a179469e82c12271179669784e71939114e1f38d1f1a32326c1de900109ce1b3c87483f08883123424980b3018a02e420c815900f6017c22080a90d761af40ad87b30f6a1644351875b0dae17dc89d8601095212942298d651a9611741ae8c7702ca02660ba809888a715441f68d4888831234249822d21be106403d805f1a26356c68f422d8832125c0bb81590cd219ac116861d0882067c6a68c0f0c06349402f8cfd0c1a1654805444182ee08b40ab822d0882106412b815908a64414680445380f6017c05486bd0f6a1b5c35d87b30d4605640aa8d6f00e216540018d4d21de059a226d1051a4911060bb80c50172055424b8419045a1134134826d04de00c41f3807b00be02a435d86bf0f661e8c351874d08aa125422090511acd11361f386290c6216b4334866b0c3a114c690422d818a10640bb817100be124c11681a10c32342c697838b071e0e44191844d22c2347a226c0c5017209b413481c704de3ff2116c493018a05dc03d817100be08b41c78323089a342c0548cef0bc9113635b8171018a08b41c7832307160e44246841902ee01ec02f80a90d7e1e8c3a686f1159a0b048b68d04858301ec02f80a90d7e1e8c3a686bd0f6a1d5c0ac83bd22c611342c882c104b62bba566c0c500be34a41de83f11a46139c8418c9c8d6f08b40bb807b0bcb031405c841902e20e2c1c885e504d209bc02f80a90d7e1e8c3788fd30c1b05c4062838f064602e48148cfc8bcb017c6878cfb015235bc8aa86ba845b124c06280b90832056403d822d1a16352c8ae8d6f1a3e16441ae85f70b9e2b32116c48d018a02e420c807b00be3eec6b4826d03aa13941168cec89cb179420c849702b201ec02f86b701520ef435e815b0c1a1ed42c884e509be1d5c2fb844d0ade17643c28b770f72172c3d2865b18213eee24680b3018a02e420c817700f6017c05486bb02b61ecc2c8875b0bee180425283ed1a8a349422e84591fa231bc8258d409ad3123403d805f1a26356e054860d1a3b137c68e4d4f9a9e44146a8cd470906350a6a7cd1b0906345a684c0a91a121af269ac493090e35aa651c5391a320ef4295844898ff13fc2a549e59a2e13d48c248979aba347c6b98f8f06ba43ec6b2481d82b201ec6b98d1f103a21fc6b2437b88ba21520bbc177053a05c41bd838f1fce0cec8098c9e910f124469a487f877a44ca41ac3f1001e0ef40948ca68fb3437c577853906ba154468e471782ce000c038454f8a9e14e230cc19f0342352a1bdc37b02ee437c6888d3307db0564882437b846a05da0adc6bf0f461d3435e87b50dae458c8b2815b1a8905de0b886350c5205dc14f838b071e0e841a1837b08d60fb4873829f0712442423e847920d6454c7e790631ac90fb6235849708de1c5c66f437b82ee0a7c0b8838b07421f640ac837b07da186468380e922a6141c0638d050712021444385d519f518660bb815906f60fb441a8389053e05c41c583a10fb2186469a8d391f1e03a469b80c7010a221c2ea8d10906b0a7c0b8838b0742141c69c461987da0dec0bb829f02e20e2c1d087d902b218c431483e721ce0e242d685951a7221fc07480c687db0dec0bb8171092e1c5c41a437b8c320dec0ca83ed090a33721bdc61902ee0a7c0b8838b07420dec69a84831a71186630c817701720a7c0b8838b07421f6441a8c671a6920d644984970cd2158c41a915e912705c414f838b0742335241ac1590d8b15545fc461982ee05c414f838b07420dec0ca8cd486f70dec0bb8389053e05c41c583a119fe05c40bb829f071e0c8c03d805f0b2a112a1bdc17102ee0a7c1c583a1090e0dec69c444b93ca02a21bdc17709260fb4248829f02e20e2c1d0837b1a690fb60d0917086f705dc14f817107160e8467f849302ee0a7c0b8838b074234f40bb807b083205c414f838f0646017c05486bb0d7e1ecc3d1875b0e9a1bc41bd91650022088a1bdc5e5053e16442fb91070c02)) (q (ReplayFast.packedGroup 6 0x120c68591510a7a14e405884dd0a9a0fd2001c2c302b610fc03d805f086202a40ed817702b208b43078085058216dc05e80c50b22000c8cf8c0b0bce303c7e885cf04de101c018826a8007076c03d805f01521aec3d986a31abe000c2a280711aaa10846b8460f83b605dc0ac866d0cd20ebc88e8cd0845b19a43358d1b0c3a35b411685b7810a02a435d87b30e1a112c8678323038e445c13584e584de0aea160c0850582076a161c43f00f6017c21880a90d7e1e8c37882c309ca0d74680912f1a9913960ac8aee858718a4218863107ce16b40ac82c321151136135826f1fa10b0e0ac8431087e01ec02f80a90d821e3c3b686bf0f461d341618d0d19f611348a5860e889b03148ce42c382b205dc0ad8431089a18a431883e70b5a10fc03d805f01521afc3d186f10d761ecc38681db02e213942db808522a202c434a86011fa20b0c137911704d60c8c0e3821c8d2b18a431883e70b5a05647ae815902b611341f3807b00be02a435d87b30d464494306c435097116de7ae8d2089cb05640ad8431089a18a431883e70b5a10fc03d805f01521af43da875703b602e4062848509021394160c26d058209a2272cd21103a1654898444d8c5218c41f385ad1a0e3d746b64431886210fe0cf819519ad10c621f844d03b6056403d805f01521af43da86d70df61394680835d1032059c0b2800d02ea0974137827304e231a42188ce489cb1afc3d186f1090e017c052859108a7182c2fa444d82ee076c0ad81590cda18d431486691a0e351c0e7819f06ba1d241388cf504920cfc1d59117158510fe0ed843f090e40ac689819f09ca103c30585fb016212e221fc1db02b6341c68d8d47010a0a9c1368269033e0b060e3826f0e91076e0bb81db02ae076c0ad8177211234aa0edc15b02ee34ac03d805f1a4a067c16080a90d821b0c3c7876f0eda1e440ed8d27090601b46928d31033e05640b887331a5e113429e8d0f09ba14e48a8854d01620fd61fa86010be210bc2c8840a87eb120c21784bc83b705dc692819f058205642db90df03b50b060ad81771a56121c692819f02b201ec02f80a90d7a1ed436b86fb0eae0b046939015210a343c8708694858305dc692819f02b634ac81581db9a1e0b0420d8d2c82b705dc0ac81710c6a18a40ad846b08de11cc2368cdf1f8a10fc1fa84531f1e418c6a28d0503b645a2229c46f08da337c8c88d5683b70d1c65381a186ba0c9c52d415b82ee06840ab849702ee19a433581a10c3a05640ed84410342114c86f807b00be05640ad849702ee19a4335861d03b61c5c0cf80a90d7a1ed43ab86fb0dae1aec3d986a302aa1832229c7d903b6125c0bb86690cd6068430e815b02b205c422986b7033e067440b86188d6f06840ed849702ee19a4335861d02b21b3c0d081db092e05dc334866b0c3a056422086b7010a068403d805f01521aec3d986a303b634340018071084635c2001c07b00be02a435e87b50dae056401a8003000a00dc0b1874918f205d4137809e8d6f1adc0ed47d983b6125c0bb86690cd6068430e815b02b220d486f8717033e1f6238bcd4d1a86344c3018f8f0e2d1f6603d805f01521b043c7876d21be125c0bb86690cd6068430e815b02b2221c24787d9112d221e6af8d170c060d74576483583b6125c0bb86690cd6068430e815b02b2114c247861902b2056c0d0849702ee19a4335861d03b6114c7c780c5017201ec02f88351a9a35143018c071fa2175413782691a2520d60ac81a1092e05dc334866b0c3a031405c86b704da09a40e3826f0e921104686474980f6017c05486bf0f461bc40ac8fd3222a087235bc07b00be02a435e87b50eae1bec36b86bb0f661a8c24b81770cd219ac0d0861d02b605640aa84410c1b3f1469090ef101a1adc576849d0891114e2208d5e83b7125c0bb86690cd6068430e815b02b234946938d310c1a3e3c69481db0e6634bc11684528e6705c42a584f52341114e0cf807b00be02a4361876f0f221b043c7876d0d7a1ed43ab86bb0f661a8c0ac85390be2128424f873283b705dc04281db19fa067c0ac807b00be031413681c7219e08b660585e7181d06860ad8171045a0ab41c781a123160cc444341a182ee114c1fa8171055a0e3c191807b00be124c2488d031aba06847d680a919de345a229cd27092216ac1fa422d82b6056403d805f045a437c8c58493091a124430c8d571a86345c05486bd0f6a1b5c37d8757101a116c224422d82b608b40b884530e92067c0ce86191a86205e8178ca08e93056c116845300f6017c3a48d431a02421468981cf234a17fc2fa80b7016218047e8826f04e609c4637905b19d91d260ac910500f6017c0ad822d01521afc3d186f108a61d2468b84e500da168c207841f080e0efc68a4749854e42142ff85911a7d114e0ac807b00be02e40628493092218646818d4301521aec35f87b30f461c3437884530b2217dc3008fd1058609bc88b826906463f5468b44539a06017c0528d3e845b05dc0ac8d2709224214306415b892e05dc0ac86310c5219a433583e702b6187411680091fba16b42208f5d19f908b624b81770cd219ac0ad861d02b208b486f860d08a6067c367c4411a99114e0ad822d21be05640bb8452845b125c0bb86690cd6056c30e822d02b201ec02f86cf0152067c6a684411a491b3e24b86690cd6) (ReplayFast.packedGroup 6 0x9fc1368c63038e032c8cd439980060e641f682cb013612521f6c0c5017e02e400180a102e24274633848b07da17546ab4495818a02e40b88495212605cc01680f904da1d247c786a18d4232923a4c00301421ccc38085d50b6d1cce0378b84892b035c23580c50172000c050805f1982332c7c78fbf198609f413f826900fe32cc631826f015200ec22e904f01250e6604d8399047208b606280b902e205cc016826d01f2424c00180a1092a122c11681a3195e329c34ac5d5193508b600180a10d2a113c11685950e0332bc367c13b19211a5606b846b02b216de34a8ca6892b0f9c05c817102e600bc24b84550929153e656813b191d113e690859519f50fd667d8c9b064e2ad21ccc0d708d6000c050805f19960e6486f90071f7e122c1658cc901521aec35f86c10f661e8c3c7875b0e9a1db48c1854e8733000c665841901ae11ac0508cb50b2a0e647df848b06f50e66001805f04fe40dc631437b8006332c65a859507ce18a431885ad01ae125c235805f0596125445480a90d7e1e8c3a691768137113c04d90e682ef020c040808718c60dec661409b87320fdc00186290c66124c24883f50136331469a909302ee32a21fac49101721b3a04dc0030926124424683990c5218cc04d8cc31aca424c65381778a061c0204dc3f50006124c165846b017e02e41fb80ed054205c404d909302e600b40bb859102b105de31a8629045608d41a0409b8006124c165846b016602e41fb80ed054205dc0ac845908ba164465f8c630bee0154169809a87eb000c24982cb091a11ac05c83f701da0a840b887331a0a0fd46618d6500fa16da399c00309260b2c23583f701da0a84130815887330e64227454582e603e4643416f810605bc0b9802101f21514063439987ee03b4873800309260b2c248848d08d602e41fb82a102e21b3c1cc8cc5212605cc65480f90e2f04ec64646cf800605c435bccc1212605cc65280f90d4304ec6444399800605c41cc8cc3212605cc65380f90d2b04ec645460f8006124c165848d08d602e40b883991986359468285b7a12605cc65380eb0b530c9c4d2454581c2064229ec3f10a0f3f2435143f7890e141a1f6c00302e233041f68d1687eb000c0b88cc31a320fb681681728733000c050844302ed0b2e0d181a7195a424c664417780fe106402f81590152164435d85f70f6618048ad415980be01fc82f91628007000c06980d519a6056400180d31125056600180d501a6334c11c83f502e2056400180d50196035c0bb83ed01a603241fb8c6f1a9a020481e8d450baa220c21f8483018e0b1416582c913ae301c59a83990e821d0c3cd8f50887f34046a686310c5216b46a1859517fd10c63cd87430e820e6a1fbc159220a0fd600180d52072000c06580d323590fb66958d47220a46220bbc177090e141c00182c181aa40e20bbc00301db035c06a8d2b049e34e2001c17701da000c0ab415b80be459a001c00301da11ac156907881db0564076910502b50aae1c98ac282b7000c0ad90af1f1e0fda0adc00308d605c4037815b0556409c6a58d430a9613d465542ab87da03b20adc15b055603b4001846b08ea42d4001847b08ea05dc0ac835d058246448d442c184ae19b43358d65207a0a5463b82731351056e076800308d6056c0ac81710c6a18a46a3918b06ba341c1608d591f1e358423b91a720d60c9c1a38a5a8583000c0ad847508f635848c88d6a8557000c235815b02ee0b04155914d226e11d469442c182ee3494001815902e219b431a86290cd20b04693901508ee34bc83183af068e0cd688b8b388583000c0bb847508f634a48c88d2e81db000c0bb81590cda19a407681db0fba11e41fb83af225a3e3c88e8d4483b7409469840ed8006003c68980ed1f6210f423b91691a3d03b623d916b2322347a007c46b229e42148b9400382ee000c0ab800302ee1d42001c1db02b6056403d805f087e02a435e87b50dae1bec3ab80ed00060b048828d471a9a350c7c78d450d421754899800f0022058c12f817504de09cc63780e301390b0600180ed02b610fc03d805f01521af43da875702b20b046a38d4d10fe419c6a242c187da000a0b2c4dd0a95000e076815b087e01ec02f800321be02a4360878f0eda05646898d1b1a2205946a78d17058201ac21785a908150b060ac84dd13ca14f444b416582ca000c86f8d13087e05dc0ac81710cda19a416082c3a22e0ebc59c42c1a1be01ec1918335199a326c2a580f1231d059600190df02b6346c68980ed087e01ec02f80a90d821e3c3b686bd0f6a1d5c0ac84850902328c40e40ed82b610fc03d805f03b6000c05486bd0f6a1bec36b82ab058603b41608d4681db0aac0ad815900f60d7440c816702ca0034076817504ba09bc139827120fe323463a8cf52316015c059809685870aac86f8d1b0583121c3fd400382b610fc0ac807b00be10c405486bd0d7e1ed43d187570de20b0c00183ed1a8e350c6808d4d1f1e351405291330b220ee42a28d40845b293c68640038586056c21f807b00be02a435d87b30d46076c0bb81710006351c6a18d511a02344c8a880b1045a15146a0803d222201c2116c0850b22433c21781c704d609bc7e886010971000e161815b087e01ec02f843101521b0c3b787910d821e3c3b6817702b205c40018d0d1a0633ec8808d0700da))) (q (q (ReplayFast.packedGroup 6 0x32dc01e841501aa01c435187b30d761bb405480a508de16442298cc4807303b401c90df07da020c0b8817301f2424c2db80ed0072437c1f6808302e205cc07c90930006028486f83f4807300e4076809b0896424c23b809b01da00e4225808302e205cc07c90930b6e03b404d80390896424c31a8629068e169422684790fb91136856808302e205cc07c82c121261c04226854500fe017c05486bf0f461bc435d87b30e1a1abc137800301420afc7e985e7222e433c1108443000a07241938093192e0a14630444d993a04ec642444b800605c466583ed1972330c6608cb500fe11e422581a30596418c649444b81aa021400180a100be02a435d86bf0d821ecc3d1878f0d461bc43b6849519260c9c225821d0bce071c226449581aa000c24a80f718fa05246634495800605c48318cc900da017c09781310646137410e853b198e00142898070807303b401c90df0929169600180a121260e64041817102e603e484644958eae0fb21fac39907ea175436743f58276320a1ccc695195d0b0e6948d0f0baa34c201cc3e701da026c00182c3212600e416583fd045a1f6201cc09b01da0b0c041817102e603e4016862921260f9c319839918fe03b404d82c30106424c0b8817301f21514076809b0586424c2d2808302e205cc07586350c520d1c16083e71f9e00e41fa90ad04de12522d2c6330c520f9c28186310b5a01fc6b38ca71aca0adc2738874892b0f9c31486310b5a017c3fd8fd30b2a2bfc1ba844a87eb34a487a8c9d0bca01fc0e940398586424c16083e71f9e017c01c83f50e9e01f440f4399818a1252161c3e71f9e000c6658cc3196a0b0c0cc8cb08587165403f80031972035402f90cf039242a465940ed81da462c1cc80ed0136169484982c308ef068c0cc8c948587026c07683990b4a020c849817102e603e42a280ed02e2026c1cc85a50106424c0b9802101f200bc16185f5206a1a82161c0ed02e211dc2a584dd01360e642d2808321260b040b980f90c1e0a9c075805f0b221ccc052807d039e1bd48d2876f0d9a0b0c653854f864e04a2161c6350c520d1c04d8003014219b43348445058511de04d80ed07321694041909302e205cc07c8545013603b41cc85a50106424c0b882c102e6008407c860f054e00bc39986a10a9e11dc2db454f8c5218cc8814477839e01f48d284770a9d183e2ff85a30d41169600181711986330465a85a50a9613d484745a5800633048428cb7039e028403f8cb901aa017c1658cc9204246942fa86011fa2096c28e8aee873303b48c580ed07ce0e6484983fd01360b04041817102e603e483c82a7007216da1fec00302e218a43198c7f059500e61de847500fe020c0b8817301f2424c02f80a90d7a1afc3da87a30d0e1bc41fe80390a8b326409d8c808073020c0b8817301f203ac849805f039e004c01c8c7b064e3f521fec08302e205cc07c90930e650e660018cc70006052c65840ed82e202e42488399212605cc07c86a1018a02e40b8839902e600b484980bf01da169431a8629045608f41a040ed817205c41cc817301f2424c24380ed0e2e32a2076c09b090e03b406280b902e20e640b9802d04da424c07c873300fa18d431483470cda19a430782c28733000c24982cb090e03b4248846b018a017c6618cc51992330403f8159083202a42c886bb0bee1ecc300875b09521544663409b800605c404d8cbd214e020c2a2409b813605c41cc83fd21be0a740b7904907d90ff61cc800302e20ff43a480871f1e115c660802f02e51d261fe809b073205c43a4816f05361d5e041817102e603e4849874f0b6e020c0b8817301f2424c00180a10baa1cca3a7c08302e205cc07c90930e011d26001817119820fb40368085053609a416880c687fb026c1cc800302e2017c1fe854b09ba1d2421e808708ae00c401783b51f6e332c65a906f08fa0fe43a7876f0dea4344001805f014a32da3a4c39902e20ff42a584dd07ce026c31486330e92424c27f474987ce3f3c001805f199632d466183ed0b2a0ef413e83f919661d3c0e4876f0dea087a1fec629013618c41f385ad0732000c0b8805f05960ff421e808708ae00bc1da83c11f6e32fc665906f082a11f41f988a90e9a1e8c35f80a9019603b481e8c6287fb18a404d863107ce16b41cc8003014205c431a86331f9e0ff43a4909302de0d1c281829b07ea01f43fd85d5056e35943ab8ca68ff7020c0b8817301d6424c00182cb195e3d4c686832703a6034c67147498c5218c41f385ad000605c46628ccb196a0fb40748595010a0a6c45380c687fb026c1f38fcf00060b2c1cc80a102e2017c31a862901ae1d24041909302e605bc1a380f905360fd42a7807d01521afc3d1874d07fa1c0427390088e93035c1f38fcf0006332c65a8cc30b2a05620b7c66d02dd0fb60019134873308e400183990fb2031405c809b02e20fb43fd909302e600b407c826d0e923e3c8a98d588ff733142418cc08fb3031405c8003014205c42429193091633146b081730baa00b41368d1a87db18a404d863107ce16b41cc80c5000605c431983ed22a635b46628d071ad616548498ca90a061d5e2738be887db000c165809b018a02e40b883ed212605cc01680f9092b09b43a443f58c5218c41f385ad089e0fd21f6c46b018a02e400180a1199632d46618fbf00fe) (ReplayFast.packedGroup 6 0x9fc00186350c5218cc1fb815f0926124401a8cc9198232f46618c45196a331463180a508ba0d1c6498503064e139c54140358012057c248849307ee021414d826d04ae000c3148633006a314c6a28d4708fe352c6a180a508ba148c650850309ce2e4a0afc085053609b401182d90bf500d603d803507ee0024042829b04d209bc136827f04fa095c819905522e6057c05281771a0a329c6ab8d6118e6359419380f109ce03440e94177a0aa18a431a8347206601ec13f83f7010a0a6c13681c704d209bc13e817701e2090c29182cf0669090e6b58d5d19ee31dc1de804108ba03440498013228a1aca0bbd1491952318422e8ba682bf000c0458c56814b00b401186350c5218cc126833f09f204da045c00318b2312461f804108ba034401cd0e3012500263188629001200d489a819f033a18646a28d011a26353465090630baa16b46a1843f0b2a057c57d4035806a32f482a82ca806b415430c4009a00e000c0048039226a02940bb80a70c6a18a41a3835d006a3414653832714d100d61ae83e70c6a18a41a3816f01ca00d42908aeb073217541938d0c806b0d743fb87f914b6298c22285230732175422380f11a1a35cc84e81cf0a96137428f81290d961b243c787a30d1e1bfc36c801304ba058401a808b04de05d404b8c7882ef000c0538629007218c42d680a5226a18d4004834706ba05dc6828ca71ace0adc1938a6082ef029401c91350c6a18a4004834702ed0686314863318fd05de1ae825102df000c6258c432366317a052c039226a18d43148009068e000c6268d131a3233ec64d806301e20c9c05283e702de123c2a584dd02521b2c3c786f30486339c0e4821c82df450c55140a58c6218a468b85ad089e148454f40398c6a18a4004834700060a841fb8039014232f46618c45196a324c662806701ca0c9c0b78491018e02940bb416f996a324c19386290c66415466085031992139c28e8a9280730a840048039210e18d43148347200e41540d0816f049a34ca0b7d05521ce0fdc1ae846b206619a42b18aef22920b040788d051aae35940b785a8858311ac29191491a16338469a80f1064e036c52e80a90d7a1ed436b81bd02c1068631a8629068e000c6258c4318a63dc40d04039854218d43148347000631346898d1919f6326c03380e5064e00e424880c7100e200c052c4430ffd00e664d86290c66415468b85031a3e139c2918a92801300e400480a5226905c616480c6814b094400186310c52312c6298c5718be0d742ea8aeb1ee2418c2d6918718a900261fb80a5198a32c406d800921cd029687383f70072124c00480a502de03b467080db1a6905be6b080db19b503b61ae852315dd02966a380db19ad026e0018c4701b6316201cc003189a09346884009892240cc249846b07ee401c00180a90012026c01c80a5188a093465d40a58926000c05280a784a2314a052c32300060cd47b8824d1a6e148c69e403988d6124481980a90d7e1e8c37880b9054200e48558cb4807311ac248903301521afc3d186f1092618d43148039067e3f546808d051a16148c19a40a38146097201cc46b092240cc05486bf0f461bc435e87b50dae124c001803906ba028c126821d1895028e00681cf02ce34142918d0a813719a4336824f075900e6001824d18a50026360878f0eda11ac68c8cb71a2e346c68f8cd10a46155468e8536800705c401c80a301360aa41c7833b0006002480c80a5091605ba004c0030136002401c40038072026c0b882a9071e0cc41c5866d0cd20ecc0538039013605c4154838f0676437c0b78003014a124c1c440a78072026c0b882a9071e0cec86f80a3201e2c041f6409b813600e405381568007028c00180a1200a175481d40a78072026c3a840a5a126028c052813f034a3382052cc95033632b2004d1370011028e0538171007203b4051809b007202940ab40a3814e00e4051817101db0aa41c78331000632ea051c0390c6a18a405180ed21260b040b9d0db21e60e841a140ed81a6000c65840a38146029e0b890cc8147026c01c8373000632e46618cb5014611e46a940a38006330c03f803902e2017c0548fad0d7e0fb465b87a3055a1bc4839838e813700e400181710c6a18a414f838b071e0e843eb83428073000c84c809b000600e404380a300d6437c89b80a719e20b2a053cf8f010e000c0b880a702e63302053c08702e203b405381739ee605ca116c6030949029e001817100be32e464990071996035423e80a90d761afc36187b30f461dbc3ad874d0f22029c8ba83b5078232fc20a83f109ba139c2a58cc881db000c0b8805f212632e48038ccb01aa11f405486bb0d7e1b0c3d987a30ede1d6c3a68791014e45d401783b5078232fc20a9158814f000c665847d19720354334866b0902122c662861d199217bc22040a380723e3c001817100be03b405180a70596122c2a5917507fa13741da83c1212632fc6608329007a14f403840ed80723e3c043800302e21adc04d8039014a3e3c04381710c6a18a431980ed212605cc1a3802f08ae08b4240848b1952341c6b58503064e139c54d40ed814a10f4001805f199632e465a906f08fa03540769175078232fc20a8d6f2016002c10f40ed80061204245837b198902967c7800302e2017c246914f22ea00bc1e08fb7197e32e46608cb5200e)) (q (ReplayFast.packedGroup 6 0x18c06780a90a3e1afc64a87a320c61d3481f8cd88253067c03d839301b204a463481790f8a0af2094c19f00f6018c15e817918f211e428f80a918c21afc83487a3077a16543a683f8814b19a43368009075e029409483e719c104a6334866d075e0e4c2908b38814b000c6238f712239028e334866d075e067c03d8cfd19a6076c6988063006a34bc05180a50a8e152c26e856502ce087c8318c9d21ea03c43488128843f18a43198d2709fe1654821904701d9059e04281c7039209ac1428ce881db018c10f40a580c6334c04280c5090a123c1368d2b1a4e071c06d90648147018c0cf807b18da033405486bf0f461d3404580c50a96137428f8c9d20c64102045c0850cda19ac7f88268806b067c03d85231672070c0e085390152431c3b6400d8cd219b400483af001e067c03d866b055e00d404580a300ce029404080df018e1214247861d20660a9c1ae80ed06521af43da86d70df60974006852102cd097612e826304e217541258cf8854f34846688d1b072605be3018b52814b002400786690cda0ebc01a818d014a0d7433582950a420dea076cafd1ab1029667d8cd118d6018c1c981790662149448e40a38006317c6268c470baa0d748d5408b801219a433683af02de022c05280a305b10296155808b059603b46854035858643847ed400f806a0a9c042826904de095c004819f00f602946828d2919b6018c1c980d9001e3f4a052c009006a0a9c83e866b0cda0214153826904da075414c81c7004609bc12b819f00f6000c00780a50926031c06f837d189d0296334866d075e067c03d83cd06fa037c06384870922158c81982c11a0e333c0528d0a858301ec0cf82c10d7e1e8c37886bb0f661c3410f85910bee18041f38ce101b243fa1bec0031896311c830806306f90f360018669189e334c69780df0a46031c24385630d8a34aa01ac0350186030483c42d987ce342a0b7c6690cda00241d78cfb014605ba01ac009006a090e68c835d1a5219b433483af19b60e4c5644035801219b433483af006a33ec67e8ccf011b0d741f640358cd219b400483af006a121c33580630146151c2a5854d09ba0b64071824306ba10fc220808d07fa10dc1e683f5056633544d68247052110de31a862908ea111421b8cd8879b073c1ae8063033e01ec054851f0d7a1afc64a87b50f46418c36b86fb0e9a0f3466c44418006311c1f6c393158a0fb4561443f801200d405186690cda0ebc24385470a9a0b640718081000619ac62780491fae348a21bcac520c60d1c7c343cd901a09741f8826f081e30044ea4243890e151c2a6854b0cd219b41d78003189a343c668839301b2023421b83f4811b012403380810c6a18c43148633011a0cd41a3812b20c63dac1e68247048510de0cf807b0c6a18a40ae81c50dc21e3c36080a9088a45cc7f49063068d0b66031819f00f619b43358295031a0cc41ae81cf05b20dec21b8c6504e6033c4d5825d088a3fe221bc35d06f60ff61c983f5958a0fb62218abe85b30d740018c4f19a631b40bc88c104ea0b646744331833e01ec6878c6b19a205e40678393057b0714492891d0dc2111486a40a380c619a43368009075e067c03d808b05560af41ae83ed0662148c670839301b22b1422280a90d7a1ed436b86fb014609c467b82471a790fb669783e78a460cc6129808c857b0224334866d075e125c6878cd1057a4472155c66d0cd60a540c682ab06ba0cc41bd852319c21cc463b437b958626a41c9827318c90cc66698c6d1a5e05e429189088557343c6358cd11a3e05e41c985231239022e0018c4d189e311c7b8835d055500d60458cfb06ba002467e866d0cd20ebc66783931586148c01a8d0a865311b434442d9848e348a046c66d0c6a18a4334833f07560cd2045c009011619b433483af011a00d4165c063033e01ec0b7835d039e0b0435e87b50df6097413781be85830b046958cdd1ad6036487c42c188da02a406e9044837f012406f900282df19a42b18d0f19a2347c68d80a58726148c2aa8b30811b19a43368009075e063401a866d0cd60a543348563014a0d740b7852312122b545738ac3135202340df8c64814b19a42b18d0f18d6334468f8d1b08ba0e4c2aa8b148117000c626835d0cd2029401ac49315d1002600480b5018202bc0618193006a330c65a807f00c644ac89a8ccb04fa09fc13484791966318c1378041011600e40668cb08117000c622846108ba32fc662843705a612e201ac0350115090e0f18032806b00d40018c57049a34da01ac2430cda18d431482c1068e00d413e827f031a094403d80031896310c62f8c47189230fc031832708f201040bc80cd11fa416422188f4806b18d431482c1068e090c01a42c1801206c412882b7800619b47b88c5d188e4414626827f031a31c461f4243a25600220b7cc7719c235ac0bc845d12090296334856300063dc462e8c59188e1554573408b8006029a01ac251000631341ae816e8013428400180a700f600d40048085053609b4011826904de09fc13e819f014a090c12880030116315a121c0e90906031a045c00318be11e46258063011502960048085053609b4011827d04fe09a4137803500f6067c1288fcf2066000c62b808b014a05de074815f890a031a052c6290c6216b40018c4b18be31547b88f5c806b0024042829b04da) (q (ReplayFast.packedGroup 6 0x3dc2038c05f00e1058603d8160843b018c10e409380f2024a12fc07d04bd058e03d816287e701941f9408f80f2023a1f8c06507e10fe603283f88447018c111422180c60882222c07f0891024603c809088831eac369443f8f561c9221ec7ab0ef110de3db870486631e8c198440d8f461ba2205c7b31f8d0c963d9832488131d0c3a044078e861c82202c7430e150ff63b9877087ef1dcc3aa43f58f321e2a1f6c7990f050f9e3cc8752879b1e643bd43478f720d1a1d8c7b90f090ea63dc878087331cdc3b0437d8ede1e421bdc76f0dd50de63c786e086531ed4194435f8f6a1b9a1a3c79d0c4d0d063b3853080271a4c00943318d16004a194c68700250c96341801285b30d740cf837885973fac19242c38c9a199a132c08504c90b0602b8f90813f020404f42bd810e1152115c06b045509b6042826c84cf02141334269810a09a215bc0851ec509ae042826a855701b4203412f80d204ba09ac069026904de034813680ef019c03b40978102025a04ec081013904ce0348132826301a4098416d810605b20b5c08302d50a9e0368408853b01b4205427f80da101201cc43d007109f60358f4e84c7000c62e42618006316a12ec00318ad09360018c54848f000c62742438006313211dc003188d08de0018c42846b000c61f421f800631120edc00318a505ce37c825e82df1e64384416781ee040c26b412981b20e4c15d40a7a0361bea052c06d0819028e13b81f481331dbc39a408b876219c41d44039801218d43148039212605ca01cc0090072430c051403984a2026c004829f00fe0e84878838b203206cc01c8099049a0c8c04580a10072002414f83a1071606cc15883730006311c7b88c4d166a2bac1af83950e761edc38d834b0e7228e2045c03900120a7c1d0838b036643c480c807f0116026613e827f1fbe09bc1268003188a311c7b88c49187e03c40208179019a023c0b186af011b1ecc36a408b80120a7c1d0838b016a43c480c824d0006312c62685d5011a317a01cc00921e2000c1268c428013029469b80a51a66002401c80a5013601fc0aa86350c52424c1a080a10cd219b41d58335088a026486f82310116348c66a81a300c203641c98ceb1fa5022e03f9093192a327405383930115026600481550c6a18a484980a50682028433480390cda0eac04c40a980f2033c13b8041011d02960048039014a000c62b823b1a0a091c67981c91a8a424c6538061064e087437687b30e1a18d431483471a520554050866d0cd20ebc66d80d90726295415d825b04de42b468c40a584a60292053d093192a327464b819901b20e4c7e9826f04e242b464d40a580fe05540509093000619b43348c53189e310c03081a3075e418462380a5072642b41378fd3088a4472045d0df00ca20bc652808b073102968498003189e310c6238393014a04e462040a580063134627866d0cd6424407c8c3f052a3edc13989b3035a147462e4039800600e411a823718a1028e128809b8006314201cc0030072029a04cc099066900e600490930c6a18a41a38039049a19b433483ad0012424c31a8629068e34dc19a909302aa028404cc443193e2a441938cfe8073055405090930106000c6258c57188e310c031807f03320c9c0468c5f08f2175462690ad04fa09fc1378c49187e0334020803908862a8a046c07f00c6000c15083f718b2026c23680a90d7e1e8c378808d0446071c0e7826d1899023615082608013000c004808d188a08ec65d408d811a4304004408d8cd219b404c83af0012437c0468d2919b634641c99096811b002404c86690cda0ebc11f90df00063134627808d188d02660048003014a002400180a30132002411b90df0006317c62685d506ba3f6a04cc009053a026424990e4813300240018099014b08dc62940998012000c04c80a3846e315a04cc009046e0ada045c4910b5500d60d890628013002465d800304a63112007c04f1ed5002600480032179003624785ac8013003c004866d0c6a18a433483af001a00d46828d2919b6018c1c980d9011635940d88347194e0c9c53d4035801a002401a81b10c6a18a41a386690cda0ebc0b340358cd219b400483af001e029467e8cd303b634bc0318034801b19a43368009075e003c0cf807b0006003462b8d051a52359c66d80630726036412180850116359405181290a8e0264370878f0d821c4c0548fef21fd04a6235821e8147336c3368c73031a05e4494408b99b6067c03d910901522ce456486bb02ba1ecc36d81c50aa6358a006c6690cda00241d7800f001a028c052808b02523354001907082cf148419a4129810a067c03d8003072603640948d0d18961a340b3854701321b843c786c10152018481990631931059e68686690cd6121430e816f1a0d04a606c8393010a067c03d8063025211e405486bb0f661b6c0b3821f0132151a10fc063010a0314134826f1fa5059e0cf807b01b2018c23c80a90d7e1e8c3a683930006059c2a584dd0a3e310c831903f18a9059e0428003018a1214134826f202104a603180d9072602140cf807b0006317c09485470a96137404c86df0dc21e8c3c786c90d8202a423a90b701e2153a04cc54d01be012404c81c48253018c04280c5232609a41378fcc811714cc0cf807b0cda063404580c50a8e152c2a684dd0252333c671912d18ca) (ReplayFast.packedGroup 6 0x2ec036806b00d2019c02e8de31b3e36fc6d881970e8635ec03c80cd13ca377c1db860b112637bc23e905d20a605941fc49e5815a103c05f84b9004a00544f24743815a00543a188a515d3177c33a41a1817e02ec0368069034122660338899048d2b36322907b1f2d2b1613a8dc094c3103c05f80ad00da019c6f68de5082e37a42b0867d0971226605f806b00ce00948ba803904b9221e189867487fb0ff444c48758f4e3ea47cb4827868e1e921fec54d07fa221c289840f00ce21d46f345598c6e18ac27f44b787ee1eba1fec887081e298420d88270cc21ebc1fe8559017e02b425b8069027e39d2561c069117339d409f8eac904f209c45c4a618a2629760368eab00da01a409f8e6e94b73ea41854a559cba293e09f8ea09183103c43a48879182107c211888709361284207806d1e7a009400a886113cb170c1f244e98c4a188427449d7827e386a4eac7f90cc12306443806d00ce23042ab8dac9183221c033806d1bc511166848444910f105c44388c093670c4c1b5835a93533ea4182478b8ad216021f9c78b0cc100460f78584800b004400283f2934b0da416b83b2920b1a8c7e483f091eb178433a48c180da019c6f684191e8520a6326882891531e042c048978dd61bfa449c06d00ce37bc2ca8de2904f221c413482980da01a438d4827904e01a473c8829112e04fc7574827905222a4449889700d201b4738841b1c7e1744413489386b2224a454c8290286225e036806900ce37b46d084e31bc920a603388291bda01a40338da1028236ca414c89306b201a403684fb10de20a444b8069038638fa44bc06900da13ec414886f0386050c757489380ce221c6e9888700d201b427d8f251e2a397c20d84e30ba220ea443c0bf0176151a441cdd10282364a440c1391b2521fe43f813f028a386243fce25027638ea43ec13f1d4521d605f80ad096d210e78a85951e51209e42181c3104d113e22780ec90e306740cf8f9a90bb07240764837894614743af40498092037c03b4835803a00940158031103f3d5426c475988da116422283d90e8e1d6240ecf7f0555124624882aa90330aa47ba4817816602c42ff480f878245d21bfc1a706fd069603081a5217d203635e8660900f157438b8f5a90070dc43ffd0d303191fee0128015095e0f923fcc7a70eee16023fbc4c90caa18f23eec6811f091f6632783510ccd1f5e2b585808f97195427e47c987aa16023dcc6730c2f063430b818a8f6f195427c46f58ad61bd42eb47b585f2046418f47b38bce15bc2eb409f80aa027a3cac43d0f291eae2b585830dd71bac3bf47a3810202142f08211052d1e86102828e8f3b081419047998c5a199a3c8c76d0f0a1e3e3e585270f911e2e3d38fa904811e16297852910a91e0e26090168f030f3438f477b85ca043c18345f18102020c0c7437d88f217c41be90be8ef302dc05a8087071e00223b9c64b0f411dc612d84431dce393c1938ec68edf15ac12d84430bb51db61b5874e8b3b167431e475386da1d4a3b3c69b0c091d862ef82948eaf203c1ba88368eab15ac2c14753840a0a5a34fc6450656197c34f87b08ea30dac0c6474f8102020c0c6474d804e02d409746fb86d21bea3a4c3df0d0507860ef81e10c791d0e45283711f9512ee2a480af0975186e1df861a8e8307240fa473d89220a7239ccf550e111cde02680768e6b1614399cf5f0cb91c5e03487168d431a842ec47318c0e1c9634d87ac8e431af47ab471b899213fa38bc06d09f51c36211841f1cd11c2e19486a48e1315e4329863c8e0b02cc05885fa814f0aec05390d6826f06a407f81368913123c14e43c789120f1a381c2f506de0c6a1c2c1ab054a0e12380c3b30b6e159237fc5690b051bee16783b28df3081418c416b81f205aa1e3c3c705551bd62c0843d0f111bc633b86748ddb10dc3c946eb880e0c12373c6e710b91ba603c807d0d6d1b9e293887c8dc3195428146d98992136236bc3df09b51b56340855c8da719f433a44af8cfa12bc2b246cf8992135a366c3670ce91b2e17a831c8d930d9c18d43b187621c0a16fc72d05be0902362c67f05ba0eca361c7a70cbd1b0608d84d88d7f15dc2ba80328d7b1cf41cb46bb823a0c7a35bc2b504f11abe17383648d4f01fc03e86928d431ea43c44695859e0eaa349c56b0bb51a4615290a48a0f01547e543f387e6141c038468f835204ba346c3bf09ea153a12fc2710396097a345c0c509711a2602a90028d0f15f431e43cb87960f2431e46838992135216cd0b105b1189e17a8318814b123c052461b88560aaa30cc4710815185e02890028c2b0e9433a4611836204ba307c61b0c2a19d22f7c0e100a60a2c80145e586ba067c0b045b7853e06cc0bb45a5836616922d5c557094516a61db83f08b4b0ab47bc454f891e09fa2a2c467012114f6241827e8a77185c30886748a6f02c4057838a8a6300c41f2409784de025a290c32303a514763538070894b0ab42fe4495835e0a4e07b812e851f0a4c339828e84bf220412f447f805a040418d821688ef0efc1f2417384e601f422b800502e50f0e1e283c30c791186067804104ee115a04bc175012d0d1632a833e867b0cf4317834488af01e480e445580c6433a229c06d1f01056623a8158889f0194805444d80fa4372225c53310e111260368fb4888f11bc8b240038006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x181a63ec66f07651bf60e583310dfa435a350c6a10cb931ee7c784f898f315bc2f38c4a98ef19143208ab48aef15dc0ff858e98eb122c4074c738ade179c2ec4c718c8a190c4f84a35947e14d451a4c6da1460eb250fcc6d143d31be801819098db14ac2928a1c96cf143c28b8b6683c715dc0f148998c8a190c53745039f1e412444c8502989b14ac5e546f18982189462645dd8bba1bc23b3c7ad093a1d9a634c4c109a931367d184d8953b2a742938a86982b2f14297897a97ef0f0415e4b5396a60c2a4d4cf610f4e188c4d446eb8c421baa5d6cbad0a5a31325d6cbad0a5e257a5d8c52d11f92e965d285270a4a2ec25d2cbf70a562e9251bcbfb0a4a305250fca1f0a4e28da633cb1518cb1494631c52b174d2ece1728fae966314ac5484b159766149c5fc4b1396262c542938b30962714942958b1298c33d5426a4c5f879e1cca62ecf5f0cb52ea602c83e492c7194431e4945975225142958962975314bc2968bb0927b2ea4295852d1279316e62c8b150a5e247a62cc52b0a5a24625d4cba90a5e256a62bcc55176614bc4b24c558a5614b44a34c538a562eea470cc53143e14bc4704c538a5614b446d48e3944214bc4714c5180b6015c26c46998d321972399c7330fad313e7f19048989b14944aa46c385ca1e7c3614c4b87d6142c32f87ad07da165a624c5690c823d82623c2e50c920d1a622c2dd0755310e3c0830a916722cc7ab4c418c82197261fc1ef180f0b94182448d85620a42071c0e31f951206240848d0c393006240917497ff082414848b385ca22ca5c3c6510b5915161b48544970b19843d38fa904820c1c1728a6296f71f5432f4b539f561982580c1bd12412bf628a8b7a94b70d3419e49a586ea1c82426c05d1099212602e88489133030c0974875805a00bc57e826c8fcb030406187e490c719e433a4837899e00ca40cd0cb0cbd1ace2b786410d651f96431826c8fab296c3d3475989a218f23a0c67d0ac50b5616a82988d5f1abc7cc909e8d1f0fac2cb4545859e0a62290c407060d12ee43a8f56894f084c2c7447f80ba1f9222bc0d7106d112e07b847e84c7033c22b425d87721d62126c485097505ce067817282b3035c0ac415b81aa056a049c041012508de01d874081a303442a241238246112a10fc03f094d067633f89a4817706bc40c402381fe1a3a010c07b00fe330c7c78cc100fa32dc86f8cb5229e332c31886290fa9000e01180bd04da008405d8fb7200e01a40338237043e03c4036824d004a02fc8ba825d08ea226400182630a9613740ce800920c214841c7485b835a04123d1c36d0f450ade33c82c282db06b40b642a385460ada429c5250a56214a1d8c5dd0c020ec442d4afd818a45d2002c59500092bb603d807d0d5d218e01891748fab16542d686e684f707bc13d43b190c601e403e87d503de217c13d83b10d4d218e2ef886295d71e6426a4ae98c121c943304ac38c760d0a227c0e301390016002844e844706cc2a341cf839e088a530c6470c8630da52ecb870bce2e2a52ac5850f2a181a460c1ad02d515ee2bd803291730efc29e486f8cfe1872248c5a3092104160828fb690db0dc4413c67d15d117de07b832f025d17d62fa80c50bed1fe61af86ee8f7b013c21c80768e2f19042b487f90cb91ace413865c8d2f16540764615828a38f2305c1471b151036359840d03ed15767f280ec8ab7041c26d455388ea102a25bc2b50735129e0bf80cd0121109631b84d8800714cc05f80bb00da01a40338025004218cc314823722ea3edc28184e7000621b2049c27701250e9e1d3861487f31a5c25341a1839208720b2c25b06c101ae25b842480bb0174299871700d601a4033855b03420fe445c88c108f6154c6e28de71b3e36fc06e84e70f7a09240d28dbb1fca072410e8323064e376c0b2860b0ab9154e46085330e2e019c20b84df0abe154c43748c180da019c299871700d237846f18d990aa213842af886e917301b403488b914ba108c0a18e6c9173106c20c8ac28c1702f405d868107190686460805d0ab614cc45c80bf00ce00940d0860b0a7645d400489e5a0da091a45cc6710ac1224e34085608aa7154c6d7455b80d2019c127855b1b2637440a08da88ab701b4034855b1e26050c72c455b80d2106c52a43f980da0fe42ad841b0ff7106478f455b9e260ff62118f1082cb14cc38b806900ce36c46f38d9f0aaa139c437405d80ba0ff40b2856500ba156c20d841500d22794754813f1cd11efe0f7830b0f771e042c2455b87fa01740b2856500ba01a4036855b0e8739bc09f8eaa8ab7017421083fd0342156c03680691d4e04fc733455b8b861fea0d0c0ad081e02fc25c41658cfa103c05f80ad02ca106420d81a109723d1a0d0c0690ab622e20b2c1a100da04fc0b241a180da01a47378e710846156c736416582863aaa02ec3fd00da01a4033816500ba06846f1405d87f2019c3a18de708de09246dd856500d6019c6df81c900d2367c05e80bb00ba1a041278db11b8a065c06d87bb1bb60e34191821d18661efc82e47bb832e01741938393043a1eec7f0474380ce01a420b8d9d028236ba1fcc06d00ce372c6e884171b9d05961fe8a6102ca27941fc470f86be1c3a1fcc06900ce0fe46cb81411b550fe6033806d00d2104c0d0cd99028236b20b2c0ad081e02fc25c855b0342) (ReplayFast.packedGroup 6 0xde40e24cfd9956016406683910d9a23040908d25005a06540e286dd0dc641dc38a80a904d634d467e48b9917204fc696c1411b8933f667e814b027e394268bcdbb0282363267ecd311b6d2b160a5813f1cb9232e340856501d215842428d16917339546c8841b1ca51b7e02c83150b1a34b236dc5271195154e340851d886a159223dc68108a215921a4c16d030234541a44463808202a4562808e86931a042b085650a9a114423d814b0692026c87580088693114407b81b1026213743088cfd090a0164066808907223f643a8812106ce0d246d28dcb1b9a0ecc0ca8463038911ee34085650ac203dc0d8813108a213743088cfd090a01640668089072215341308fd90ea204841b383491e260ecc78d84631d0e06540e244638dbe414c695840f08e905b668a868102da051c2b08d3f0c2905b634085651a2a1b3c340846308f605b40ca819b1a7203fc711416d8d02033468a818102da118c01b83910a9a071428e86de88f704fc69f814b1c35118e2b08d3f1a8505b60448ce10d0205b4367840f1172033468a81810722153469e8195038a1b7483b847b1b0a00dc048845108c638c223dc065072203340c0854d1a2a1b3c69e8195038a1b6c03c847b08a2350c20d85531c69350e6c38d41828235f223dcd150d9e34f423d8d3f8d9e06c426b84cd026111ee0328391019a06042a68195038a1b6c03c845108f6154c71b447b80ca0e440668195038a1b6c03c847b081534f620788b91afe387c20d8e209a73066c0cb8e1c9a6b09cc15d4d318b16342a132c1e104c934966928da7027e38e2697c39f1a5505b62b0816d09ad34b61f2802f02410e961d28d2b8c1e03a425c4d29885222e2693c0f7024134960a581411b11348e05780c30971348600c8d2086c70bb41b145898b12342a053c1cb04e2029a690c02f07c934761f28d1b806200bc17f83c282e717540b94d158d02345268bc2dd09713456007856492bb25740e189229a2719e42b241a983623db207fc0ff035116ae20b85aa9a1f0184031832c9a1b012412a49a981ee04ca375c9a90c3e1baa4d4c9a90cb9342e02d82169a13041c3674d07823a1c0a3cac6050f2a1602035c06b0cb517961b385e49a0b0d3404544d189a213fa681c67b076531ee1a48fa48bcb0d24313444d9ef631ea04bc5e5012e1132116c0dd0459340602f913e82bf039c03381b302bd11d623a83bd07e133f6214868c99f704fc7234cf982421b3a67bc2e706c51c96392865c8c5718e4315834299eb0b9c1a34cf39f520b9c37883468e171c2c03844258bc210942c74cf183c209b2362c3670d89024e067809299df3e3c004473980621ce21bec07f06f921c60ca887085070a0c5ea404b809601da37cc36d0df133b61b686748d7b1af432e4ceb85ce33a60878fae99cf14bc54642d5812a0b52672cef31d7a11847074ce3825613fc66884fc8eb3331c3ac48458a2a145c422488f8a4e223a41ec50f0a2e20f2670c36b0321337e0d9838a998b0f8c6624ccf999e2d52659d049001131fe32a8c7e94c329846594881902e1872163c29705320b1c136411586de06440c6811519bd21fe43f8da91102360a56bc271072920d61ee883495ab2b54573852715ad2b56292852b15a9337e041803299bb3b9477982731c1d021e0438cdc8e4f1c9c7718e0704ea3ada393c72704e209dc70147279bfa09cc75a4247848e1c9c004429b853609a25f6c29b04cd06a60d4813081a3010c0684bd583aa09aa5cecbd5173a2fb2001c003031a06440418cd701f2420402c800919bb0f0401949d7857a15d41e0858e8c2b185471389d71b0d185666d86151b3d336e09c813b1b613366152826c99af00c40168fb71eb2030c66ad1750011334e1a1833f035e04c2649c0af19250f1e1e38f7b09f117fe15685fe99a3123c155416982d2062a667cb0706ea2aea240c4812091293e72e8a4f1ba133361ba8b0299970efc6644b678a2a2d9a081c343020618f23acc6550eb1332617b82f9006533161b783dd1989331e17d82fd0065331608e8cc290fb374c43e8e5e82b33c7c78d8ed51e023c4c6e88f271d0e16540cf815899871ed418f82f70065330632a84d105fa18f265fcf550066045c26b4cbd8c760cfa65dc49d1e9532e67808ef307263a82370c12d0dc103ee07d80fd0c7932de04a818c996b031c04a8802996719045f44cb197e2142c5c74caf892e1592656c63b09a91eee3dd8304995313fc30884f8994f29d40938b2896e32d7c2938b709427284c2938a0e994b15ac3e44ab99792149c6074a3b8c8a2ae251cca3b0a4e289a512ca250a4e28e2651ca3f0a4e28aa3ecc6790fb10e3605880af0719115e22c845699430efc153483f8a4e20fa5cec44317391b161a986c4993f1a042f186cc993b049c72e4c9999160c62347c5e70d1d325e1a882b6992b22942b24c938166152a510c52b1441140e8c885029923400c0c646eb8dd6160a647c6510c7a15ee2bc857a988b19fc6224c8d879e136a645c1fd041600ca644c4cf0e11321e2938bb8990b432425146b181ba1ac2361c6450d85192e32d8f5f0ea91106172864b088117662b585d8886310c4304473f856a3d4439f83948da33ea43684c8387860f92640c4fd09fe123c2a34c798c8631e239fc69b0e7d31fe267863c831f01540c744eb898614d42754607856a)) (q (ReplayFast.packedGroup 6 0x24c05442738d021b32044c08904e637ca2b9c57312c5349627f80f719511b4609386d086130b9c1844c4398861bfa154ce8f1c9204fc6de422b84aa0aa41154d178cf60d9c1aa8319110f18bc33345f78c5a18cc4438666878b132436784d500b20f9401783c507820efc27c84ff036240c409785f700121fda68ac2ed0f3d1c9632087250c09342e030805f02a10b36166867f1181332e16d83b2803731b42be8f95003604823ddc2e70f7509de0368cca811302241398e4304ee393267ec3cb04fd33ee1ba8b0e920b201c2378904906f0634028818a81fb03f441b4cf78d7e08444854cc386da084466140e380a2038a368c10f029a1b447cb4ae9893a2ba265ec49d0861161662e858499570dd40dd846298f70d9c2f2805718f527560dd880c8dc732f46558bfd0c862f5c30f86e313a93356330814d0d3a1eba65ec641180a145c2df8b76995719042d98c04832f0db4102819698db00bc00e8120980314d45f849658a52259257fc1ad1f6d1e56340836b07590e2613183888f1f15a43ca422f845e1e3a573c2e519d12b962f38604958b3fac1c5490b8bc2163a35dc36f0d7524260d9854891830dac1d748b9914a0074600461981b61862445c36718f5220e13782be900f106440346ab839200ec40381f706f70dec3554491877e1242280c19b0a0121ee00e80768b5310442d4485981ae3402280c4710a01215603e905c8a7b10bc29e480781ae01c23f8cf890441168616f8cf682c304a41c9819902c116762d0859c892310ac24847eb92de14a45fe47cf8bbe0b4c18247cb969e2bfc1ba8ab48f872acc5a5837515f11f064dc89a306ea26b23c7cea11b52050c71d4275845e3a6a0a4c1430292052c70b427384e609d41388df484e737c41398e448f0b04b43e543c987921352387c70f052d1dc6073804a8ec72b9454d8375165d1d86541852f11e51d4e53e852f11dd1ad62648962802f005c01482170e1e1ad2394cf570ec60d8208ac081010a1d4a00fc01f010200ac00b80290f0a1ca408a878e8eb31d6442c852510a91d66293852b10f51ca63f885270fd51c3e00b80290e1d1ad61b886b48e2b18ec26b45f186de04742f84713911614a43e7470f85a6085a371c3cf0d051b7e338874e8dbb0204042866f0ce20a5a35ec25b0d0a0d8235ac081010a1d82354c13b1c5917ee2fd86a91aea09c46bc46a984e609d46dc46a18cfe1b3234ac0b7016a0e2a313c02b002e0f920c0d0e9030118961b486948bf735dc6db82771b811106261844308821e242eb45218fae1ccc3bf86210a41163662e87d68b131624573852d1211162629485251215129e2f083e3094d14c60708fca860b0db41028290821b0bac086830683a307240e8830489cb191483d8c06891b08ac12a447b8a821582231c6450d79118629f8806881b15bc2f386a0874f0dd41b0839504ae12321d2c56b0cba1e9c3d28733079e33ca1cec1ef0dd50d7600d853083eb1d6401941cb81aa072c01d827105761c3c0fa41c58aaa0712069c0d701a63a5a1a4c05f01aa444a18ac527126d0b0666a83c100110a3626486cf09aa016469342838d9e099602c84d484c7124c13240938a5e024a0cbc34b0c4d065626a862d1979001623e80048303066406d912082e7120c14e416d86c20dd439440fb8c4a13b2047c04104ee103404940378d020e4468a818102da15841a48cab045e023c08e836b0cea31d401b8cfb01f60e8423082c081f734541a4808f19561a041b585610aca08bc24283af086a0e9201bc68106d631b411786810aca15842428059019a0e442a683a10582065413785df050e03ec0e2819704ca05cc01b826282e7363c6cd81731b45099615685fa832b1634685803107ca12bc2f140fb8dc61c5416080cd09c9023e0668d1502da0d241178cab00b206041c8854d01f609bc3ee808f19f60a3418a82c1024203e46928195057605860e283790e25023e0668041011e1ad41bc81c5032606540b58d2481f734541a4822f01f6058467d422f958a220a07dc22f06921a040b685610aca060468a854d01f60e44020826504ea32ac24280591a560e941b38121005a2fb45628dc281f715341c880cd1a2a06040b686810aca15841a4822f0082099413a80fb195601641ef84af050604fc0a08dd10bc60e9a141c2831b1e364c1a98121005a2fb2141c391029639741d080711cc61aa40cc8d3884cb03343e087c3011e16dc35a8379038a06640cb8d950296398a117c349030234541c882c11a2e05b4340805902c20ecc1b38121005a34c20b0c0fb1a2a05b41a48cab00b206043408315024200b4685834d045e0f7c2c688ef125611ec46286750506240c1ce892f0ee224d207dc0cd1a2a05b41a48cab0d0215942b0848509a606041c8854d081e058436f83bf1f060b041ae8197038a03ec36e826520ee02a467d435d881e0efc7c1846319560d746c944639956052c09f8e5d06bb11841328cfa85830b040a5813f1ca90b066968d9084cb0c541608f7d0b1218f207dc391019a071436e9077195601641d9808b158a0d9c0908265005a03ec231858919f505862078cab090a016406683911a560e9469783670242230401680eb1a4a06540e286dd1fea05845628bed1b860d746e346df9172103c34085610722153467e867307661b7c68bc46119f7345c0a58cfa9a73) (ReplayFast.packedGroup 6 0x784135492b8a5e2d5a41dc83b12552dce2b48d2a8bf702240a185fa96b7211c26b4515970214545bc492b925e149c4954931926214bc2968b5a926324c4295892a8d1702c43454b6f858a0b440634b5d922e2c262978b0896b3135c26d84cb07ca01540c84b3f9eb2230256bcfb70ea1285e50b850f14212b3e5b9852716c128d61e786f10d8520fe41f8b5c942b28d45674a0f8ab609024d7cd1d09a9258e50a852b141d23a607280768e07047438148e789961352146c6370c760a32470c5f1023a22d426b417185b605c240fc0e10139005600a881e83eb00540fa4883802a220a45ac01511cd081e00a82068e03005438048af802a330a456c01519ed03f600a80fc8af700542bd48a7802a323a166c01505991afe00a86be82e300540b848a1802a3182043c015010d227e00a8cbe912f00546644871802a3312432c015198d213e00a8cb4909b00546454739802a1ce22d2c0150b4916de00a85b682ef00540bb484b802a3da2063c015018d212600a8f5a806700540194847802a3d520b1cd230ac503c61768d5506ea1a7c438839701e205ec0b1808d068120fe2938b6e907714bc2948b588da326bc36881bb118920e600a8c98905323a447047678ece196a3fec0f702611a3e2b7868e8f270edc1ec47258a1e335237ac6830a9517e621a84da88ff3c4c76a85951e4d110662381070982135a21dc6810ac9097638a831a817f1a041b583b2817b017418f4067823a019a056c11d0e2a1aea036c715063d01a62f3860680cf1aec02ec63b09b100962f08f66802b017400a88a70b7e213a00ac72500ce00542e788b5107e227c43280251159019e2e88014804b01b403385e712c61e4c302849708760f3c22d86f4802b20fc3928591167e017405f80bd015a01a40128015109a211c2e6835706a215a4425847f0ffa0b9444b81f3105220ec09388490bf245d441c83e50972179c7398e6b1cee110412e483f8e4a17242e3884c8e4b1c9402e884e8e4b17244508725107d22261ba8ad706c1218628781bb19a920fe02e88611112173c41f48898a4e2222430c05d1072173c430472598821e9c3bb85690afe19642c8806d00ce18042c083cf0ba610ec24b87250bce22ba5d7c37105211cc632085e70e61139e2738e6496d73a441938e3c967f01a4033822e9597177c6764a4589ce398a0c7c059031d28d62958aca9033070440c80d502a517a62f484990c0911662f384590c09265651a8a448ab301e403f8df683eb195427f85590c6618ec0fa49858c8635324b2c07d00f201fc70041f598fe07d2273c96509ce138479749659e62138c79c438989be396206ec3890011029e32085e71882103462487310f5a029c34d80dd0c09258e3bb87870fae117c3d9440d8c8210324b0c1431d611aa63548dc68f3b0db43ce42a385463f7c19f40cb92c2250c2968bae800b032c00244bd815e030c25e45d79aa6245222cc4590bad1b464de8995130a1b4446248e989ba2d9c2848b7c888f3c9c75e8f1f1e26111c76a470386961c0a473c63b0996133464586ba91c32d9c5b5851317b11c6626f84e11cc1167e0d6848b1f6e00bc8ba428d99fa16b20aec37102ba167c4a2837106da1c6426486cf0d062cfc1468c6d08563342146c64d09920a323c2c64d1a911c662cf815d06e2186e2de8944851b0a3427e459f86e2315430d859f05ce34240ae83710bda2594371468583c20a3a30dc15d06e20db4470459f86e216240aecd090b3e355c660837505da186c1b8836d02ba239c18387190d0a258c1b1415d8b3e355c660837106da1e1432283750cba1e9c395836311d2057451f47858c8a1e12660c3711ab5167e2cf83711ab1186e326837106da19c426486830ac20a3427f853f0b7a186a3c2c2ed0bd915062a08784947b19c42418fb28b3f0dc41b6859e91cf28f429488e68b3f195433684c905061b3c341812101ee330438d84fd0a7e167a6aec527128d356e57785291229355e1b483711233355c48e85271231356655185291201081e0fd82070065354e6a989289aaf14a459c459f8b3e186a4b0c52b0a5e25826aac37506c5354e1ba89009aa33bfc77686031e09352e1a882c2967f193414684fe92bf352c59f81bb12bd353e31786350c7633c26a6c645153534d63218bd6819f033c69a434980fa0d22116c47304590b561b582d48b5311bc2d440d381aa034a530c65914c10a0e26482828e7300ac39c410385fa040a163c5df058d1ac623986b099b7190c62540038cda000a225c019089504f609e8cda9107015c7d044479106111c707488383921a5c7fd86a30082201c6e880930def0944779444783921a5c619871103ca08642238ef304aa03743018883037d19d602a83c107c9111e2ca885d1ff61a8c2238007100e19d2223c59510ba1bdc87484470ceb09446e843a3873e0e8c33a4ac38c5a2b0a6a5c1bd038624926a4c3c50585351e2ef8f669a8b0dd469e4cd5824e33526a1c36b199515267bb8485015e152269fc6790ccd34f6176877282cf059c09847018d020dac38087949a730f6c26a47318e621972696c4111a59296e1148a5a993b143c64e4d2f8ad21f22696c5690b2d2ffe2f08369059e2ffa695c6410e2e0f3c62087a719e61e922c1c1ef112d0c262c187810611258e608815d130102a661b8c3d0bce30ea049c6ef20ee))) (q (q (ReplayFast.packedGroup 6 0xd9646d83438a522872056c5f110e1019e03380ad0b7e0b061678abd06a60db408f82c121be31f4182428d85320a5c162826c832f25ec55b8b5119562c0a056c067051a1be43ce85b30b7e065c08f80ad05f218bc31a863b09aa35fc31388a685831be41028255009201dc3d080b11a9d0a362d985bf18fe02b213ccba3128102b603382050b66065c2df8c41015a35644c2865d0f4a1c8c3d387771a7a1fac1ea8d83163d019e2d9806684c718ec26684cb109a0c72121cb5b09a903f632884c90d9e35f46b540678b72019c121865305ea08a41a5834304c60d9c2f2844b05ea194c1a58229067e0d0c0d7836719da1c0c38980fc84c7090c17a8653069608a419f8343035e2b1413181310af2040a131c5bf0519090e160824300ce28ec131865b0f4e1cac2018279020e04744bf8d7113d22fc45828c390e4a0bb412d817b82f60d9213cc35304f21b22201c7911aaa306c2968f9d12fd098e28b85bf1881090e0338a3b0cba1e9c3bb85bf1882145c4ee82430be2047445a84d9079e1f5c61c4243947619743d3872b17922342033c0670b7e090a07ec5e503fa31ec44580fd18f60bd4329834b04520cfc64c857b08021edc1318b86851b0bd4329834b04520cfc1a181af158a436429b838b080602dc2eb424385ea194c1a58229067e0d0c0d7828d06ce33b412185170bca0794264870309aa0f3c3f585850dc60ab62948d5c848717945ea8b8b10a226fc56885d704b6092c121428d85ea194c1a58229067e0d0c0d78ac521b214dc1c580b7018a0ab420185d719da0a3418b84d68d3f2d2c4ea896e8baf0bd4329834b04520d0c0958c891099100e1a586cb00960952033c2c10b7e164403384028b133f0c26384ec80cf019c620417d922214bc56c4067930a145c033817d156e2acc2c683d5152105f61a9865b0f4a1c8c0be8b0317de0bb43b983730f2a30520bec35306ce196c3d3872b086e05f432581e51f1a09e631a8c9e82fb1a045f189e115f2049c176825b0d3e0d941b98795075625bc158817d04f1019e4c2865b0f6210246b18589156e268c53d858d0c960ad41e781e5072a12dc03381bb0bad162632d87b108121e9439187a70f0e26e42c4858d0c9615ac35383cf07ae0794033891510662b245d68b2e922b358425b81bb1229100e2df82c116ce100c3c88d5509ae047462b4403930a196c6b18403156e16265a887b108121e943918ccd1371100e32581e5015a1622160c5bf0ca21324367828309aa046469284010806363c1c382c1114e02ac3a68077045e0c3422948a784ee229a6c7c36706a61e4413b88388af300b42bc4bad85da345426385708b13316c2c48bad0cc21e9c3d2872b0e4626946bc4bb1998a213419044cf805e10042674aa7880235fa4e9cbb1154d26e64dc89ad1a8a274a666c2b5199a0e5207dc12701f61dca6aac35306ce18ec26684cb107134f63f587d718292e8e294852f17452d6e1f083db198a2d6a4d2cd611aaa0dd44d2817b1a7a23222bcc0270af1230605880af071e23023a8cce101f21d4264ec9131939363608585709b17362c4a545718e46049c19681c901da1bbc1948571098a0d1a6b9c66f0ce20a4210ac11d00ce136410a8d72922704cc4d484cd09ad234647f897711a2249c0b289129b1714bc5ca493b8a4a24ea6c4c1070975361e570889e802b048401983db00292b861ed88a094b3296420387b10cbe297e32286411559296684f8c0714bd269e57089a7187e29624feca25140a27f44c4816513e12a5e3208a969ac7358c5594d8587c20f6c44b4d7d8ca20ffc2648d7c9b072e7c6a28adc899f133c6544d7f8c760be465442cd816202bc059838f059935e65438d789afb34943674d7991e214ac47b4a978c86191454b4bf58a4e14ac5fa4d7791f614bc5454d738406211a5d9c0b11ae5212e08e8835015a135c266884a963b191485c8bb292af2c742938b3692872f244a1852712ad2f262978bc895ef2c74297892693bb309455889dd15ee35845a34d759926158a6b9c38f16f135c6547852f11fd35be1ee82f719892b2e56587cf229e002246fc8db0a4e237a542c52f0a522a12543c52d0a5e2a1a6b6c65109921b3c6b5ccc9080234926b4c52d1675359e47c852f151135961c387c31e01358e5a58c2713c22be46b0c25b0e51357e1ee889e80a7014c02b81909aaf0f8c1ee8d5390ca1fdc2648ce30d7d2f465cb852717a135365cb852f129935263408f648b6f17843ee43ad875a15842db85649a6f14a42978ba09a5713242a04039807234da671c65519c525760dd895c967b14b459e4d1d924614bc58c4bb592ce14bc5da4cfb8a4e301267bc019200520de41b90030ea11ce60ae8296803b007439c4ced85ea0ccc09880f7063515e631b857909ae331608f8cc484cb099426b4cd589ae13546368ba89483145c5b64483890633f2510ca211481212642485648d830f843604cc985060f943414cc7825607d2662c1190065330e4908b338a522cca660c527177532fe08d889e99330bd44458c99196b03dc1a141038206334a64cc84d0bc9323e26788a696bf2d7c297893499171e0c1a34c7f8ca20f12630c1e50d7531562f888b498832d942938b7697030b3c686854496f31a044604abd86a61e72380c76d0e02224a535cb7914d62de467d8abc96f32b441ba8a8096af) (ReplayFast.packedGroup 6 0x1c5c1f585f11d550236620817b011a316a04bc91f1236023e275891c811b05ec06a83010132002c54b865b0f6210243d3877704be14bc222844b0c323a841cd8397047a094c1248e911b623a3410d8327007607e40478e3d0dca37ec0998135026e0df47f9808d003203ac0578e7f012e3a52225c44b0a5a041c2948861179911164ae8ea1047a244c274425f952e24f432d87a70eee329449d893881ab196404c800b152e196c3d8840912be3a842e98249049e08f412986011d1a3a647488db101aa097c74a837d1c7a329c1cb832713a50df60998135005a0304133417b82f635621a0ca71194a29b212dc8ff11e604e447d417b8132002c2b68c4106fa0d045998a970cb61e9c3bb87d7079e32942b5872b157e345426084d9020e0bb44d88b1104b605ec392437d98820d041be8cab15f10df654b865b0f4e1ebc34e87b108120d0429787870eee1d541e885290d4e06ec4ea839b1a160ddc22287c084e306ec4ea839b1a160ddc15982710d260df42ec434192522a5c32d87a708f2310432d87a50e3a1c8c3d38777068234bc36943418ade153449b83eb024e336c07d84ef09da17ac1bb851b0a721da41a044798eee24cc4b38ca5127d111615982710d26176423c84448c97192c303c69b07da179c09c86071191192e32d87a70e5623422b6c00b152e196c3d387770c962c345a6856d1689192e54b865b0c962a5c32d87a50e3a32ac0dd8c4115f62bd4571871707d6049c39283cf09da041c26084d88c971e9c3bb893512e225a4697894082a330bc15a89e2813302642e181508baf31a436141518d1e002c54b865b0f4e1ddc62081510bae192c2c2852f152e33ac52b464b91aa23ec47c8b7311d5175e51288fd19d6298a0a8c65901323104347835b00162a5c32d87a50e46175c363815103ca192c52c89ff145e35145034151868e196c29782d30f5e1a743d683ed0dd215bc381821904aa01bc50181bb13aa0c9c0a847038b360fac50d46e9941232ac50046c78d8e15e4369c94b1242351448646c791ba23646a288d68baf196c3d28723144a175c25d468f81320fcc62b44e9967a25745b5880c87e7177c10282d306da0a6433e86d3070e00245659074813319641f9835b0dd208240058a970cb61ebc34e87a50e3a1eb41f6868f0d8e35dc2b7859914fe29dc4fa88ff153220241f58c4b13aa33ac0dd8ce9021e13a42f5837f029a206404c81a48d8f196c3d38fa90d8e29443bd897e8d8f082432d87a50f5a0fb42cc86e7149a22cc25d80451a9916662b7840d0bce1cc412b859905620a3c10c8d0c8d1f2a5c32d8a25156e12ec083868f0d8e10941e787030e160d1c4bb470b8f5a0f9c65d8b5e8e070d1c4a043f38dd2002c32c83f28d573a347568ea1047a094c7488db10d56107c20c8ea919423aaa1f9c2090f460db432b830307ba0f8c2c383f3112e134c18c863d04a60982181c36d0f6a0c0c08f80bc8dd3196400585d28d8f043c4b8468f821e253a323cab1155a2abc09c8a948b571f5c6528a8f0b562a2a30cc70303762c0459d45f1879e0f261e482a68bd325a45a28cab15e916ae2f38d2d15c915b66978b1a86d3041c05e432d86d232da10ac0db0659071606d81c4815b02b42f882148abb17c4425455980f6156224cc66d0cd60a3222ac03b10b110de02f870a8807106448243f38f4622ba1a3c64515cd05860cd861881b303640b0432d88de16aa0e2c19b03890c0e3d188ac8273191c347400b8b7e002a089c777073a15ac3eb899913220f3c3218cf2802719843d28723073a15744da400b8b7216cc62080130806044c1818ab3002631042018113060619843d285910c8a22cc1a3800b10560114592400b8b22002c0f382e50f6210243d287230f5a1a6c3d3843702720cb4022c0450e460b946878d8c865b1ba444e413990e62f842f48f93096e06dc09c84550659002e00589ca868f09bc4598c41060619843228be3001701143d2872305ca343c08581270ae20cb4005885d03ef1fe40fb43038cc21e9c7d487770f4a15ac3eb8755194a15e41e783030de20d1c3218a828227100c620801309762acc33087a707e612ec3bb8ca514ad03be08387a50e3a1e9c3c3877702ea15ac3eb87550d4e0f441e7804709b213041a381cd01de044c363832500c2019427687ec8807310420180671491100e33087a70eee004c65280671455004e2d98c4100ce289433087b108121e9439187ad0d361e9c7d485910e26004c5a28bdf11362abc612864305ca22cc0938f9302221dcc196837703a203b422a86ef09320d7c7a881f68027019c2018c410e26289433087a50e461e9c3bb8591073a1bac0f981eb06060f44009856d0abb267c4e78d451355004e33087a50e4622646538a75106220bc196810b0aba004a2b6c10706e22d621e8c3d10ada1602419c52718151c4e51286610f4e3ea43bb84bb060e2abc31187c915191c0e49081c312b5100e2df84028d97070c47b46c9893a3d4234fca27096e261a2c2c9f3194a27ba2bcc6610f4e3ea43bb856b146a1f5a225cc8d0fad100e2c284030b0a16cc620844b0f861a7a201c067080615e22ebc10f129e24946a289108b0b019c2d98c4106ca28922bccb851449112e2b586610f4e1ddc7d48ca50fae0f3c37886c3150a23c21b2cc710cb61e9c3bb88e3194a0d92201c10f12f5)) (q (ReplayFast.packedGroup 6 0x3ea43788cf31f4e13b40d2837f05661a6207dca95073a2662077c56f0f5a0fb43d3877713e21f843ef89f313060fac3aa83d103d207c42cd89ed043a1bbc19484c705e61e7a06ac65906b62a5c32d87ad0d360fb43d3877701aa1804077810d01f60d02086c3cf19421f5c09b8a9481f709bc2b787a50e3a1eb41f687a71f521bc43cf8cf505d203ec1f58fa70b3608743798c3321621c441bf8699101a070415f40fb8eee2a546528a8281df1ddc2c240d5952e16ac32340cb80262ada04bc01300162ad2022c5e10412242c21285770aea32fa009cc41011a002c54b865b0f4a004c04b88e101aa025c506856f152e196c3d28c4709822c72009c0ef0b8603c400980cb0ade01140058a970cb61e943d38fa901f604343d683ed0272294207dc56f152e196c3d687a71f521e94086869b07da28cc03481e681df03c400980cb0ade0114046800b152e196c3d287230f5a0fb43d38fa901f60fac66d859b0bd6018c10d80ef021a35144ff40ef8cb61e9438e87a70f0e1ddc3eb86a707a215e407783d70e4a049c0db81c10b1103ee3d3872b1f5203ec4e58a2f02ca269a087c527179d03ee2bc89fc81e3238404640cb80260114046800b152e238407885c30dce196c3d280fb01961eb434d8a4b13163d4424e8a2281f71eb434d89cd17ce3d4424e8b9681e3196c3d28723021e03c42bc8d45140103c637380cb148d004e022808d00162a5c32d865911c20d6c51284bb0026041c07880fb0b861e943918bdf1a8a2bd207dc7ad0d36174c41a82a701f604de1f58f1281f7273c5f586c9173103c660f85c302a230bc5748bbc808b3104046800b152e196c3d387770f4a011404b88e101e2170c09b80fb164a32945884137952e196c3d280d58dce035450440f18cb2002c54b865b011a011404b88e106b61eb41f6817b05ca04dc35980f10272130c59b40f181e22caa09bc00b152e196c3d683ed011a011404b88e102f61e9437380d581962c9a04bca970cb61e9438e8ca716522d341f584ed09862cd2022c08d00162a5c32d87a50f4e1ddc04b88e101aa170c022856f029a04dc07dc3eb0e3a1c8c09384ed01f6130c19a414d8f4e3ea408687a4826f28bc6528a1a808b170c54b86e70cb6043c0228a4c821f28c42bc8bdc821b11047cb40d581aa1964005808d012e23841ad8a970ade09bc32d87a50e3a1c8c3d683ed021a0fac0938d4509da166c07d84ef0986086c1bb837d0ade336c2f587ad07ce1e9c3c3852b0a721dac45590d70bb6116c22f8f4a821b2fc4078c56f0cb61eb434d83ed0bce2b942cc85970ece079410484110e6a2e5206ac0d500161b9c32c8a970cb6023404b88e106b6011452580f1144501163d38fa90f4a301c0228f9681e32a5c32d87a70eee32941b887ad0d36127430482b1184608242f0809881ab002c5f440ad97ba35145794097811a0dc40058a970cb61e9c7d48659012e177c16988e106b6289460381e501330a4414c827d1a19025e046837100162a5c32d87a71f52196404b835b144a3e5c0838c3117de0fac09387a50e3a1e9c7d484ed0de2328472c813302d204d204bc7a50e461eb41f3800b18aa047410284d9015a0f3c04b8717176e2f7c65d8c24812f03545f2408d80162a5c32d87ad07da02640468097026e14bc53680971502002c0468099012e2a5c32d87ad07da04dc078865906b62a5c32d87a70a5e1ec420487af0d3a1eb41f68fa9037627541cd82b113de04340878ce9061620640a9814d0c46079403781a304aa08640d3859b07d60fa440081d2834f26741ce8aac826f22fc46a88fd11de096c1ce85c311f1025e04680970a5e04dc0d3417b940a282409c8a0a826f04dc04b8099011a002c54b85c30a5e05ec32d41e7931204e44c641a7868e280a09bc099011a04dc5c186d1073a286209bc097011a002c54b865b0f4e3ea409b877b06c905ee3d884090f4e3ea43bd81bb0d3d04de1a38a24812f023404c800b152e196c3d2871d0e4625ec09b856f012e245c46c88c312361f1c3e288b309760b9462381ed03ce0fac62584c3098a049c0858773065213bc2f5876b034e316429c4097812e20ea09bc6e711ca2534065c8b3008a12ea04bc09700162a5c32d897b01321eb42e1869b0196181c4a140cb826e233a04bc00b152e196c3d2808d12f61c8c363408d8016023404b80cb01e32a5c32d87ad07da339c2978a7d15062a2c09c85c31ae1032e4808097811a02640058a970cb603c40fc8931012e112c2e18444812f002c54b81f91262196c3d2871d012e07e4078808d0132002c54b865b0f5a05ec30385c3019507e6078808d0132002c54b865b03f2097c584800b152e112e2e1865b0f5a0fb42978af7163204e4588425f8f5a1a6c29785c304be11144dd806916c111163d3852f0f4a1c8c3d683ed0e56269412f837d95b604e4569425f8376097a0fcc0f10132002c54b865b0f4e1cac0fc8917118a059448140f1811a08342bf800b152e196c3d8840901e2257c2e184b50d56316c25b80ca84bf1ec42048bbf096e270a0fcc92901320234078800b152e196c0bd85c30cb6192c3d6417b8f4e1cac4678165121d04de4b986c9127d03c65a8897b0a9a002c54b865b0f6210243d3872b0a5e14a40788ad881d72f945a680d59a8a2bea046c00b02f602345438c4111e623ec47c88ed0d96) (ReplayFast.packedGroup 6 0x43e322865d0f4a1c8c17683750656050423140d78016145c287864501ae19743d287230f4e3ea4046810f14d6118c0a381411f2e0cac17689fa821f1b5c3a4810f020e3e5c3f7410f87be1b5c26a811b0c6e2284100890a811b002c28786450cba1e9c7d48777011a043c092ca1b0a4e28b2087c64505ca04240878b9481af002c28b80d70b922c3a06bc0d70c8a04245a540d785ca035a08ac6cf021b041c2f641098cba1e9c2b587330f061e7a053cc5f0d05009608d81170d7d002e053800b156d004e2d982090bc2172404c400b814e35640058f9f014e0094086865906b6002c08486610f5a16cc34d85f51e4e29ec00985271542179c54f411396622a72086c00b014e19843d387770d06170c1e787d71565009600580a70cc21e9c3bb815d04de19641ad8683050634ec1e787d7021208242f085b30b920f740128ebd01321b741288239113e374476a81c7007607dc0d041098cc21e9c3bb8683079e1f5c6b240fb98621c5c61340f1876e100a053c0a7032e002c7cf810c814f029c32280f10cb61eb434d810d00ce03ec0898943055a0422089c0fb1231029e05385e1021a0454005815d0c8a03c432d87b108121e9c395820d00ce03ec18183e307ba1ed444b8839049e0c1412b8113074e356a089c6450cb61e9c3c3895718e62d3a086c00b0c8a196c3d38fa90d9e041c7cb8ca281f7029c2ae80fa821327640348c0481f703c4053800b0b6617d432c835b0c8a196c3d38fa90d9e3c9c0838f9714a2179c52640f38bea3c9a078c5c3014d035e17689f8814f029c0058f570f4e1ddc06b80ef8d060f3c3eb87ea81af3e7c00540bd82ae0022053c0a7001502b680b87d6814f191432d87a71f521ddc046c6cf0d06041c1e78f970fae2922022c2d30bbe0262009ca8f132e01a4545400b802617240228ab7001601146ac400b91c219641ad80450026002c54b865b0f4e244c72e85cf011a196c3d6869b0f4e1e1c5568a891562023e2f387b308b61812046c061081e1e1c3bb87550ad61f5c3538047079e135426084cb057a1e7c78d81cd01e60ee4192874508be0f62022c0130b920114009800b12261964470835b152e196c3d38fa90eee02344898e5d193a023c1e784390fae3744517813b1f2d023e26a84db0996041c15e8f971e36286c2218a2c811b28947cb810709b610e443f404580261724009800b152e0114046808f015a330c32d87a70eee1f5c1e78755008e1e1c35387ad07da02f42b7840f0f5e1a7426a84db0982041c68a80a701ae173c49340ad923614bc588408f811e002c0098045011a2a5c06a80ad0cb61eb434d80ef1226049c0dd8e3c81df233403485cf12d503ae46e85291459035604b852f0a522e4a04bc3151291023e04b86590016004c022808d011e0d6c54b865b0f4e3ea464e80cb945e1dec4a540978cb2002c0098045011a023c1ad8c9d00162a5c32d87a70eee1f5c1e7856f00261eb434d87870b9e175c51984591435023e54b865b0f5e1a741b682050f6a04cc04b80cb011e24840938d69040a0db418083f300da391c5a38107081a1cc40e5814e811f08141b6840f152e196c3d387870eee1d543eb86a7079e011c06a865b0f5a0fb405e87af0d3a1e9438e808f06d2035e0938725029e06d40dc8d00811f023c48f40d58eee1f5c1e7856f152e0fcc26a84c11a2a029c56340cb952e196c3d3891b164a032c2968b2281971ddc3eb83cf0ade0fcc26a8b2b098234540534097840a0db454b865b0f5a0fb404b80bd015a1ed4099865b0f5e1a74093840f00da391c0838725029e06ec0db81c100761f3468040ad952e02b205ec56f0bd60fbc2cb40ad8cb61e9c3bb87550fae011c1e787870d4e103c26a84db0982041c05686b2812f2a5c32d87a70ade1ddc54b8d8b0fae0f3c26a84c11a2a2b7c2948906811b17a4022856900162a5c32d87a70e2e0f3c26a84c11a2a05f2022c01300162a5c32d87a50e4603ac04680451a3a196c3d387770f0e1ebc34e87b10812025c5da865b0f4e1ddc3aa856b0fae011c1e786e7081e196c3d384d509b61304083879f015b0bc4177865b0f5e1a743d2871d024e1c94276814f03820edc21b4097939a2c9c4a68bdd03761d5425b8270811b19641ad8c9d129a0d1c518404584de002c54b865b0f4e1ddc3d2872301d61b9c00987af0d3a0c041b682050f6a04cc6a68045124620b45a187550fae011c04b808d1939025e0838109063e0b8c2b8408d824e103c392814f037201c4352823d06be08dc725404580162a5c32d87a70f4a1c8c0758d4d015a08141b68777152e15ac3eb83cf017a041c26a84c11a2a218448740139882004c0058a970cb61eb41f680f1012e032c06a804514de04e42e18a76808b002c00980f1012e032c06a85c30026025c065856f00162a5c32d87ad07da196434d808d01e20d6c06a804501f60fac2cd8cdb01de1e9c7d481d1043a1bcc8588fe50bd604e44d0880901ae043207dc99900d2170c54c40ef93e204e42e189f4808b2a5c10485c30b32202c54c804507d6035e6508f1281ab19641ad8a970cb6035407780d713260e7453840d78ade2a5c32d87ad07da03ec1f5859b00c60f9c3d38fa90f4a336c2f581d1043a1bcc6198fe52162044c402899b021a0f3c6508f4b084e035c82e8193024a04d472c410d87d6196c3d2871d0f4e)))) (q (q (q (ReplayFast.packedGroup 6 0x2265788b4106ea2aaa039c0b1016617f200fc8e1003d01167a68088803f011403981fd0416026418d8301003e2b8466240998c760c4426b4073808a0c643da863b0c5e0bdc04c807309aa090c05a80b90dba15842b2854b085232a204cc31905ee18ec022801d00e6135412180ab016e12bc2df8439045501ce0228319195a1d646c24045808a02640d280e70abe02cc03980af0156092c18c87b50c7618bc26a82771952152a12ec1b91e09096e7998ee90baa3cea122c5f5001608ee66780a91e09026604c825c82fb002c1c38c41199e3c042868b9d1df904be79a8ddb08323cba04cc0990183244c11740998232011411782930c2211ec2af867d1a45011600e804501561a540d2874d04ea1d5c412404581821be431a82050c7618bc12d804505ee1e7408f8cc504be04bc2de86670cde0264162853104da0a5a097c5d3047618bc55340c1803a03042e6815281830304125812e82a7002c4a2412f818207f4105817d005e211c097831b09b218bc1df887f195204ca097c1fd0416211c106801d070e0c44117802f026604bc0618cb3191e174c32683cb0489030600e838706420c643da863b0c6a18bc17b8bb116ae03040d2804901ce039405780b30e0a13541df85471952054c53587c10e4e14343b140c1818208ba12fc63b1ade1352060c9a90526349406080af080208aa0a9cd5102a63c0a022c2050b72011212dc1a50092039405881f8848b1934692423b805e04cc11742359bb61054797422b85c21232111cbcb0a5e260200ec353003a0d9c12e421d8bea09140ab421b8bce308a101c22309f500763c8820303fa0d4c00e83671aaa046469c8bb084233074608853517e5080e1a98f8b0f2200746c28cac83f333c414741f78d52395a0d1ccd10556068c27e4137826e38520f6c5650ac203a430781e7890a12e20e3c503005e0af20dbc5a510dd068e0618292832739d43868d9e803b238400e414d9b8a3be420c8ef681132e345b1849f16f900761a9801c806f049c044401d86ce00dc0d280ab1aaa135c08c801d00620bdc41c401d86ce00dc0d280af05b602ac0458073016205f41c78367006e069416d83b3015635540f384d507ba19a436282f5003a174a09bc4230832384a033c19303d900de1b382c100ce1a0401b85e51f160c843c8863505ee09cc09b8d6f036e178a09dc13b12f104de0a680378d8a0d9c09b805b0f2207dc1608067026e016c1b381a31f96178c1398235006e08ea09bc4d50f223552033c36700ce3e2c31a81370d4219fc30983b2826f0d9c0338f8b06421e4409b8d6f1a2e071c4a24137829a019e3628067026e08342e9406780ce186a0cbc197105107de10183dd02fb225c0be419796ce065a0a1ced5028639220f6cf130ff637420f4c37b046d079e1b383551a0506de16e85b9036d074e6dd8ec308323b020e8cdbf1dba106476f41cd9e06397c1938ed683971e5c25c41c78cb2019c2e9415f82be15820e0c5a707963dfc67e41b994ba2e3a0dbc22b075506d628689d0834f12142b041a58e6e01dc08f832083471a0466541978a2614345ec41938326373c20b8dca8327106c1fe413786aa19ec09b866682a7054c60d417d998a0c6a0bdc49b178d05a625a8f1e82a730046074151818a164a0a7c1b3121203141c740f3815203ca09bc629026d05366568f8a827714a4604413786aa19ec333862d1a2e1354366858b0582178a09ac6bf10ca1fda07dc0fb024b2e9c2948946821f2e4c294893682132fd45d08525175503ee293852f12b103be69b893e81d703ac29786da81d7231c29489c081af190c3718529062902160428081052d03562ef808501021c3c14a40a78d4e1bf4349409791be14bc1a1408d8ad6322c2c0400b812e002c28b808d17161a0c1e78d7d0e9203ea04bc00b0a1e2fbc046c0970016145c04680d5014e1d243a940d5812e002c28b808d014e2a0434183cf1afa31dc3998d66814f143c3b04097801602342878517014e025c3a48a80814f002c470808d014e1b3c0838683079e2acc29089f6814f143c04bca830a4e2a4a046c6450016145c04680d5021e19743d38fa9012e1b3c3a481071f2e20ec3a488e113f5025e00580a70a1e145c04680d50c8a19743d884090f4e3ea404b89bd01ae24ac49640d791c228442e18f9716d2051c25b40978016029c287808d01aa191432e87b108121e9c7d486d7020e3e5c2e080d701d6025c0dd852f096e2e6a075c9c90a52232206bc8e102490356046800b0a2e143c06a8749161d03563228b0b0dae041c590865d0f4e3ea47cb8a0511c214a448d408d8c8a19743d38777011a2384077800b011a2384065c50f01a9029e00585170196029c08780d701d62b4206bc6450cba1e9c3bb80d70a5e042434183cf0fae2eea084c0d7014e002c087850f0a522b7a06bc645014e19743d387770016043c28780d701de241a053c00b0a2e032c06b80a701d62d72053c64501ae002c28780a70cba1e9c3bb852f02121a0c1e787d7162d0426005850f0c8a2c9408482ed1581029e48d80a7124103ae10883df0605032e00585170a1e035c32286590cba1e9c7d480cb01d61d2441d40eb8b92285c3bd892c8197191432e87a71f521ddc06586830d9e0f3c08387d71f2e238a065c6450cba1e9c7d480cb0e660f3c26d81071f2e03aa06bc8e101ad) (ReplayFast.packedGroup 6 0x1eb43c3869b1572047c034808f811e33ea05bc0ef01da170c01886550d0634ac367828307ba2fdc08b8139005202ac05b881d071601dc170871b0012054c2c387f682a70cbc19c825482730f7400f813481f7069c2b240ed98ae00c42e180ef003a0704530865d0f5a1a6c0a985c301da007407781c101f6298432e87ad07da07242978cb11076254409c897483932d7c297850b129d07063a4813a81db1724076415387be135431b890b0b1e19bc0758943016a2462097cb9f178604e45b240bd8a1e2902018c5c9025e0b3c05e812f006219642e1816501de0a6c422822b07c60f74432889f0472078a0a6c3e307ba04d2097c03106d602f40778659025e21145b3822b0d9e0f8c1ee8117026a19ac33489d7048e002403b83830596332a018c031017b319c0a985c3029a03bc05e834d05b61e540ddc16d070606d67ac811599ee04520b6c36b106d0596449843b01d2079a0a9c14d1196315a0a6c5b301da03bc0978c6681db03bc00e813b14c2170c0768942827f465421d413b8d9e0a0c2648c6d19c6048209bc34d04a904be1a680be822b1d4456b401386e20b3c00940ef98ce03bc2e181150bc2002c3ee82d5112610ec31884850c1a242a08ac0ef0016224c21d8485022a19ac340836b0b8617240f68d23176612e2094c2cf02ad047e4198bc4823316cc52640259216009421241159a9218c44eb858f0012000c7e08688821f039414c40f59432127451540bd859e16cc2f087dd13ae17d405e40ef8b86007407785c901ea025c6ac80fb0c8a0b9408a40f5812e356429785270c8a0b9408a80f481f7043c285883a81eb24bc285894881df250c2d985c9003a31dc07686cf1ab2362404b40ed907603b413c80ef18f2043a076c52f0a4e1d9c4a985e712a9038e3b18a6b07d61f2a05accaf1ea1028e0e480930d2d027632a863d09fe0ccc0044069938e2c7c5e18069178901c604e881700e1027e1e1809e805700a4015857c813f3df4343409987a6029a038c81f089e187202ec23100ba01da01dc03b100d01b67588def027e39ea02ec537067d007e5628008803b007c00e8d0701f500c628b883a803f0d2c00ec0310b86017400e803107e601b400e801f06ae2c1c61689eb02ca30ec5e5872f07ea1dbc608406d803a002a02ec01d00ba007c1ab8071183a01c4018806d0f9e095c00e8b4115e22aac322872906c20bb4396872b087e1cec1958141072d01c600f8357189a007403885111882173c018407196262cc40e1872080bb0174044406d91c2007c1ab801d0062173c2dc894518ee01b432e87a70f62316c6ad8d79021203ac395840911123122036c61900da1f0c5598721198501b628b8514806300c42ae801d003e0d5c005822280832e245b1844316e900c600e801f06ae002c61e801d003e0d5c0058ccf070e010405485f50062103c180806d04de081475f8b55049e08f41298ef51db6377415c803b03d201c2036c00b081e01b404c88e112f902662948c0c80db333c5838c37117630b44f588b716aa2aec2b482b50e7e19240b6839504b21cec3bb872b1a2a1bfc3c58363077607c423280f5097d01062df8031803e0d5c2e9801f04a623840184037990e2fea018c01f0492093c00e835700623104367806d09b6244c1b683cf06ba027c005826b027606ec01b87d70eea35646ad86bd01d500c600f809906ae00741c38c411ada002c667804100620d740fe853d04fe123c2af4041803a0e1c00f8357049208f41868313049e002c66781db02761ed46b681331882047c2c88301038207f426980870b3a010407180a30f421a2c13640a384d6096c2fd81b48083028c02081d103a6053404f8507039203b4137838d0dde30cc097835f0e2208dc0948db080830104051c50d17e502664708c5680bb2b542958b1f06ea2a42020c1d3029a07440e480ed0dde0d7c02e80410145017609b8d7a803f01742e78099003e01742e1862704b9026626d801f80ba173c02e85cd003e054c04c801f0ce2017405a81190b86054c187866d003a01641e781f70cae320a0fbcc4103ee0e1c23d829304e907de3e58ccf0f861e2c63b851718b9046608c8683026602d400f81f7003a19cc02e85cf023e0e1c338800b199e09d43b88251110201da115c683032d05f60278076816b16e402ec17d003a01742e880b482cb002c4f5800b18762c1c5aa8165157505f62df805d803a0e1c02e817d14d6090a106ca3d053907f60fe825f046905f60be820d003e0c5c02e86710ba6082e3cc84d682fb082c115817d00ba08ec00e801f056e32841c38099122609d43e58763048b0fac2868f12847705f400f86710476007c0fb817c83fb3cac6eb841b1e5907de33886730bee13520bec05d003a02d61c3824480bb017400f8317003a16f412e800b1179017600f822b0b7a007402e8bf7016a082c04cc671013102d60058ccf070e02d4367831d05f204cc0fb40b583fa05f202ec01f045616f4338801d0d06017408f8263016a01da02ec05d0639098e341800b199e0e1c4d4827484bf10842098dd884bb098c26b41bb977225b461489df169206ec15a8cbc848717d412e423b910e0c72115c01f06de315a105c7150639054e00e801f06de054a0fec00b061e19b435a811f023222f42bd41a5870e08ea05ac7711ae900de53c89b7006e2cb204cc7710ac9)) (q (ReplayFast.packedGroup 6 0x66c03281971da611c403080c900763b1442a905307e2137c76a403b80aa3b4406f8dbd032e3b4c0c9803b050a162c075403b9b7a00ec7594193832e3b4c238806101921a8c3568fc90732458c25485910c0201ca0c0c0b32091017e02f8dff00eb037c0c9405f9d1e3b5c0cd8079032e3b4c23880610192017c205875b0302128a02fc061032e017c6de80750abe2102030c1971da602cc67f840f1daa108c20e84171b7a3b3476780e501be0efc2488ec91bfe3a3c13f8ed90c06155c0d78ed7033e066c22981a309e6018472441af832e3b4c76a84171d9e1074766840f1d1e1a340d5c1411c91069e0cc8e28833f065c7698ed5083a3b342118dbd009e105c76783bf01562194747855701ca157c0cf808b01123b2a0d1c1971da611c403c80c907f2060622e8180833f02bc05880ab10ca0e3a0cec4911d9d06660ba817902d705ac740419781ce064e6de8e8f0323052c76a41819f1e3b420bbce8f1b7a0aa40a282931c5105960cc819f1cf9057e432834482b708241464153849e08e422341498fca3eda09ec34d0df501c660185271781015e0388a44805f103c02b8ca1054e05cc0178133032504e62ef8bae826328a42958a42825f1324326868309ae0f740d18d24822b040c2724105841200c2081c1e5006103fe1098201006503f60d787fc81df01a400540059d96371c77d8e09000a3c12076c4f108a503ae0ea801d042d033e1ff86511a4903362d1873c817718540a480bb027a182a05dc1491a823602038c71909cd015e14e82a7016621ea012cc6d0242219465a4015869a005402b80cd1f720d3400a807100ae03342d980250b16135202bc0150b920054114805700e300541a68071030204540a9801480e3171c1a681970b8601140b440578466009200ac34d00ae1a040388701002a02ec0668265024203dc19e8381019d02ee02b8071044e1a0405d80cf8706212205dc34d0e0200543408625044a03f42e880eb0445005626b84db0c5a13341f080ed0029015e1a6807100ae02ec066904c817708fc02bc0710b7e02ec03880cf069a033426b80570706041462b4057869a0b6c167833d01fe03dc02b836b0236324202bc5d1128a048402b80ea819f08e405dc0710ba20d3405d825503ca34141c180cd09ae041c3fe8543019e21f4530865d0faa2652066c62d020502ee11280710176033462b40cf8a86084443e40bb9a0a02ec1a6887e819b046c6c34071819a033c03886810702057c2b2400d89260032066c34d019a01c434080cf070603bc1cf83ac81df0d3434086fb0ca603b41148255042e34c400c805701dd03360678071069e0e0c1c0834d019a1a0408f85d309660592077c13115861362067c0710d020d3c1a6808b05ba0b242b2856102ee06c452d85d2819b0b742e94071869e0d341c8819700e205d41b580cd0706033c0248191023601dc16d824b19c9033e1a6836b0272293a066c34d034e31142e94071869e065c1a68391064601c40248e0f02b60e0475080cd025e1644329822901da3b54067826f059e03bc77940cf869a0e4419182671dca073c6198711019e1bda097c1971d4201242e982dd033a09a466e812f049603aa0adc34d032e069c2e982dd011501c61a78197069a0e441918dd10356174c300867f05ba3bcc04583811d421bec08f82691dca01c40ad8cdd1daa04bc11980ea8357069c1c1834d1ba23a840a28e2f0ffa08ba0d3c34d04523b5432980ed0b220e441918f0114b6022c11080ff059e2fb43798e8705b23b9209cc0ff0271063e103828e830317841048bff21be2e020bdc461018d059606384ad036e1d020b1c64f1a7d054e2e3822282731ff40c5412f93b606f4469411f8cde19cc1d9410586d60b3c16d811f020a3d6407c86c118dd049608d818f09b1047e16782db0f720e8a08ac6810f2a350c0dd41038c6e18ec081410d84ca361a022c045183205ec5c640fd80ae085a077c7f1057503b601682fb044a334a034c01d00d102f633f8d4680d3319c06b868100d20b3c5bc80ed017a1582076c069059e03b406b8b7902a203bc0d9838f016212e421d406981ae01a416d816d021a06b4449406981fa035c3408b790ac210ec0d984b100d103f6076816501f904360b681151f6d03f606b80ed16f203bc0d9838f016201a2077c1510d021b540b181ca81db035c33f82dd01da177c6a38481021a0022076c0fd01da191450f80ef073a0e944d640ed81da27da07ec0d705ba19fc5bc80fd1a8e04360ab81510b7217fa07ec0d705ba2de43b682cd02da06ac03440ef873a279a076c39d1345035e092801d01ad029e17580a681af025c2938d5b01ae3054371873281af0f3c173868301ae043426d40eb98ae00c43f580ed069a1a0437d80ef073a03aa077c0ed0bca025a076c0ef0062047c07e898501d9047e00e809681df00740188c77012e03b632e87a70f4a1ddc3f58d59182a0b9404640bd8d0206cc2b2851d09561bd201acf8f001206cc14f8cdf074218d401a862921360e3a05bc0db0a0100463c08010811f06041f84069836a05b2018c5b3004b319c2e480ef01da170c01880690bc20dc40428025079e02dc530865d0f4e1eb43c383e707da1a6c55c80bd023e023c097411f97de2e2c6188cbb178902de1ee83e30992195469583c719c604e2034c5c3006202dc530865d0f4e) (ReplayFast.packedGroup 6 0x20401983bf001a04b40fa400d81620a0c17d82fd000a020401983db096a0efc0248635029a0f3c17a8655099213e427f83c5067203ac033828b16de2b3c006849314ba054c752814b1ba902c614182fb05fa0014040803307b60efc0248635029a0bd431c82e30caa13242a0871b09f233541e283390a7e21b404a82b7109e12e4033883f0ba616b4150825503ca284c3d58b70800b0a0c17e82f5099200142a086cf10060482002c65509920a0c17d82fd01ca00cc1df84ff065e0ce406a82f507b603841e78635000a03ac03b80b1049607e2075c4b500ce095441f81e512c61eec50a40058caa132414182fb05fa039401983bf09fe0cbc19b8339025a03541ed84b509f2038404383cf05620bf432a82d116de0b1403b846b001a124c6a78067000a3edc0dc8965159e20fc0b28f231baa115452a40e585ea0bf4141815d0e9e33e2070c2fb02ba17840ad40d585f60574163820905f6057416385df05ea0bf431a86550992035410382d3077e0a5427c84ff19e204b4062854681a310ac3db40cd85fa2bfc3708fb6819701240878076817300cc3a78120816f02dc09586550856134205bc01d027616cc69040b39dde3bec1c98e9c814b194426740998a9e16ec0524011802230fa021c359008501be3c0878a80870074037834f13ee1744021806f143e15fc33d86670c5a02da021c5d100de0264021867b0b7a0b0c1a785c7145e20fc09383eb0a1a00bc73789a91c6501be05985cd017201bc04c867b0b7a0b0c2e885c7194220fc1228be081730f3c0378043069e02e42e680cb0f7e2682065c67b0df502e617280990ad20f3c02188a9060d01be2e8806f0166026402185bd0cf60b0c1a78ca10172032c066824517b503361a7867b0586010c300806f0172032c250851302d1032e5b68b7f024e142472e89a91c5d032679f8f490b2a3b7a05cc67b0cce18b418085c7016f1c0466a406f8b8e02641a78ab30ad202cc1e7867b0b021dd41d486670c7e0b0c54d85d115020fac2cd82190efa0fdc05b80990cf60b0c1a78a9b07d601bc2868426816f0d3c55980b703ca07bc12a82cf134502de1a78099156615a4021830914d102ce33d8aea813302642de8108813319ec333862d0e02026418085d10b8e335204cc01d0b7a2932021c1070cf6082a002c043000901460288660808f011c293850f173d011e05980cb0dc619743d387770f4a02dc04687330eaa0b8c630865d0f4e1ddc3aa8047079e1e94046856b0f0e143c5168b9310d60e7467982eb08be026205bc50f17a502ce06580b30a1e2f3a059c6e30cba1e9c7d480310aba079405986d7020e0c2c2878a2c816700c441e81ff041e357c45040ab84822b52006c0b90af6003204bc4c91a4902466da89611c81023e5e58527182101d600e835a80bb17143418075025d009e00c8026809b013402e407587be355a032c103213d0186264810c80bf11ec0bd40559a362ea2028c7a71f520c2c04b40439e023bec20d8dc6807f15d42c7403d8d220a5201dc05101f2060c090402d88563282013c027005a331a012cccf1d35001e24985fe80033a3c02a80011c52051c76a4001832236f400087bd01ee1a0c07e81950265000605580af000e18bc74780011bfe037c6de803b02ea05140bb8e2905ea0144012403b800e00046ff80df1b7a038476481971da600f476b84711d1e066c01d837906923b140ef8043020202bc058814502ee38a417a805104ce0254090403b800237fc02180e11d92037c01e8ed71d1e065c7698007015e07141c98ecb066e05da000c03d1dae3a3c0cb8ed30aaa11c403080c900f200ec251875d0eb641dc01f80910002058201fc03f1c523a3c0578198807f065c769803d1dae3a3c2aa847100c2032401f817f00be3b340328c85012101960cb8ed3016611744078ed080bf119c64280d08087037c154403d992600f474780431d9e13d402ac1ab1da9010e02f8ecd01be37fc02181971da6119c26e85a90e9641dc02a403d89ba017c76681971da636f40328ecf007a03c2032c4f50285017e0cb8ed300be11cc237819d1db1017e76a806500be001c317863b0156013c03a84ff077e21947e04075800e0cdc7e040659d1e3b2c0c88dbd009e3b5403a8dff00f213740038061032e3b4c05780ab028e05047148e4909ea0a4c767886500ca0ed4047405f9b7a052c7474007800e3a3a01dc19708d23b4a003c007032236f2003c0af01be37fc747800702ea05fc0bc816b1c51001e06f8dff032e3b4c02f8ecd08ce001c7678ed51d1e0394764803b00c2034435c8399045a3b640a08433019a13d4724405f800e3b3c01d80b319fe0efc21680ed04fd001e06f8dff1daa00ec0cb8ed3016e3b34003845d00bd001e0cb8ed308de3a3c06f8dff1daa018405782150ebe1d748299077043e38a402a800707e2137427187fd1c91015606f8dff00aa3a3a05bce8f01be37fc03081971da6119c02182150ebe1d1c3c9405f98ea3b4202ac0c9015e087c0d380908077065c7698ed70076154476a403b9dae017c767803b1bfe3a3c03c8065032e3b4c2388061019202cc0b0875b094611748248ed08077017c76780651dae01840cb8ed301c23b2474781811da201fc01d8ed90c0602da01dced101be36f40cb8ed31dae018402a803b1d990156238803d08ad00ee76883bd1d1e))) (q (q (ReplayFast.packedGroup 6 0x206c35b85c3104100ce01986790d9e1a0c0c481850aca11442ac40338fb600bc01988150a1a204a019c02f0b7a204c40a807b00f21b9c10683eb1c26061c744402f80f601e403e8aed0d5e1cbc0f7816f005e1adc2e3882a805f17342e3889c8053010c014402b90ea0522014c88d004f149c433402585be2bb200fc8790a4e215a00dc913005e39ba00bc0ab143d004e1df8ba88007132426b815d000e000c2648125004a005c002801300ea002c1c38ccf1e02371c0a5801a8027009c26484d5000e007c08e8017000a004c68d83dd0ca2174a009c0050f22000c26484d5003e047408b815d024a001c019801303c22ffc02a4013803e001c00985b71991004e01386510bea13240ae8003024a045c0028791006613540038025002e00a427b8293097a2fdc1ae82010062004c0548071008a08f47a28deb1e8200ac0644029804e19442fa84c902ba000c09281170f2200cc26a8007004a005c01480c3097a45d47c1835d040200c405480451e8a37ac0368f410057106c0204029800e001401481511f06080a014c0270ca217d4264815d0006049408b80050f2200cc26a8007004a005c26e802b09f63dbc0148f828057009c2fa84c902ba000c0928117000a1e44019832d09aa001c012801709ba3ddc2a3802988d60d741008031059e004c0548045047a3a2c6f58e771e6e3b84069851e804f13240ae800700060494012801f002e001405e807500162e441c38ccf1e02371c211853b1dfd009603b80df0319007e003800509921de43148d25038e00247e08495009613f401a85a513c9005e00284c90c9a1b3c0218d25002e0e1c67740178d061b3c002864d1f3e001c00686df00aa16bc02e4003800a132404180230d9e046c08b8183002e193434184ff00060efc0068033110619bc05840178d9e04740c181170236020c00380050992007c00b86510af60094474809b0d6a0bfc0eb81e10e7217844d7402582ba00143678183003e005c012800b070e009c6678d32804f020c367811b022e15ec328811d0306001426486b505fe075c34240258116047c01e40178d06005c00385d30d9e007c08b811b000a008c041800702ba17841ee80ff019608ba00fc00500ea1b3c0c182cf003e0924147401f800a01d43678183059e057434883af0cde09242a2401785a61b3c2ef818302ba0a6408b8295002e00141c2801f0cee079408e81550016095c06a401f9ece052400440178cfe0b5c59f400d82ba001c47a8784800f00146be85d1000a001c0068069002e2e92006c00d002f001c2a98682800f05740038017104e174400280750d06153420784dd001603cc05485f50a321d947e48bf71e3a11d42158f1680370e1c0124017800a002c00685d1003a1a0c1e7800500e204c43c5877f0d9e101c08382411f2e299a006c5d10d060f7c00e8005099228dc510800d0a56297c55282e5217217b2006ca8921722b32003c0050d062fdc004838702a2132426b80cf0bfe04a2002c4c9010e001c00d868300b60f6c00284d7057a00242df801d03f6003403080170439001600d8005010e001c3418655099216fc04f401b810e00ec00d8027003e00a405e85d2805319a409e401f800e092400380870992314432a8005003e3df400d809f0fee00ac45040278036007409d401f809a026a00dc0870992001407080070036132432a86830e36009c12580b68037132420084d50992001c628808707c9001e04380050caa132406680070052020401584990c79001e02c801b0d060f6c26486c10d9e045c01982250992016434180d100b21a0c32a84c9000e10ac27f400780b2006c34184c90d820f6c003812d0072057c12784c900b2001c00d812d000a00ec04386cf1f3e1a0c1ed80cd0d82045c019865518ea007c0f0810700721fdc2b383cf031e04e46b980950bea0abc02f808f00ce042438b8c5280730ccc86c904d04a9006e36784c909aa099405c40078d9e001c02c8005019a021c3fb802b0bca006c03081dd0d0610e41678136800f03342f28059000a19540ae84c90cd619a4318808509ae13541328bf7001a002416a83830702031c0bd83fb190213e404e833b000e00e40ab40cd8b7e016636780cd00b2021c26480050cd603863848cc8819b021c02c803b0bbe174a02cc28300b21a0c0438655099211dc27f405982ba021c0028655099204ac3418059019602dc64140b9803a003205bc0b70782113205bc09b20620022058c1e10e71021e2e48283000a132404385730fee15d40ae85e1041202146a940878e9218c42538005099213541ee8bf70b660024264808701363ef403b4087801218c4058403b800a1324341808707ba0f7c01d86690c620b0c2d78bf7001202c604e83330891021e3418005007619a431882c30caa13241e28bf70856027201dc3510075019e50f8ad504821c7c1e68581182d00ee00286550d060f0c3fb86cf099209940ae801d001a045c02182c301721d3c33781d903c207740af82910c560a7c096838a801b02dc09040058d0602c414182fb05fa0014040803307b60efc0248635029a021c1e782f50caa132400685cd019a041c01d84f909fe0f140d4812d06720cdc0339023107e05645c88afd0a42287a06acb070d5e294a066c28305f60bf4002808100660efc0ae84c9019a062c0588c56801b0a0c17d82fd000a) (ReplayFast.packedGroup 6 0x2402284b50006002c12985b300ba17d4010400b9cb63c7c0a08e9e8013002400985c3000a16cc0054003800619cc01480150ce203dc0038013000a008c1498611018611ec00691750b86006200ac003000a004c4d9801480071a0c1f1800500460a4c057801d1a4e000c30b40158026017a003c00700261b3c0838749004a16fc030801d0029004e36785c70c9a00142e8809700261a0a00bc06b1b95001600b85c7000a00ac08d805e8057001400b83e30db1001626484d7000a045c02f4005800a005c00e812100b21a0c69583dd006e00ac09a40378cd219b464a87fe8057016c0294017803a1b3c01b8683007a005c01f85d106a216f42fa802b1e4e12d40098f2301023c5a01fc5cb0cee1e1200bc0170ad215ac36780370d060f3c08380050b7a28943df89e2802f1b3c34183cf020e00f42c0877f080e005a01ecc97006f00143678025020e1a0c1e7800d0a4e01443df804c806b158407d854a803312d4022806d1e31005600c802e8013010c00e8015006a0d3402f800916f20dcc7e0803702aa00bc2d08040806b005402180bf00bd00c60188306802b010c449824f05ba0b2416d805f006e1e540aa81ad002a0e3a00cc03500950026021805f11260024083836b031605540d68019002b00fc3b6834d017e05c4245853f002a18a405080dd203e00f200cc10706d6062c01f8ce1004606fc05d4009820e0dac0c5868100120b741d98b79003214ec21d4019835a0b2a004c10706d6062c01f8ce10e82229445c8019010a183c7ac8008810b1d040838ce1007e06fc45c836b048e14ea036cf210a463a12010c02100d9020e2088c408103105c620407f882a310203ec419188101ee20d8c4080f3107c620407588423102038c413188101ae2118c4080d31434620406787d63102032c505188100de01f816c80630b9c1728030804b009401b4061804a01c202fc02504450116012804480bb0094054405b804a223a02cc0251749014e012886880a300944e2404d804a28a2025c02513d5011e0128bca808300945834031804a299a017c02514a500ae017802a804b00340208047006200943d38fa90a4e012c0328adc8097007451540478b9201060068cc10076035c07780250f4e1ddc020863b05c60bd402380ad1449011e01287a71f5242ea020cbc5004a1e9c3bb875503ca1aec51580250f4e1ddc3eb83cf15ba00943d38fa9141d00fe34082cf16f2000c2b081b3027d00f631a82a31a2100e601d8b10801717d40058075034900c601880390b1600f401881e5003a136c3418107008e014201ec039020a310401c801d007a00fc51285170cc21eb434d80f515ca046201fc039022a3104018800b03ca0104083803f0225010628b8b52807f0dac029868119c2400c2f788c0807b00f400e803103ca28e451d865d0f4e3ea484f8a65007a007451c8115007100c60188038807b170c01c403b8a4e003201cc00b00d23304006403583de310a019c41d188100be61385e7185500ae60f821b1841005600e801480530f7401f4025804a011c33040258d060f3c3678107000a1974310861f004a00a44f085810efe101c00e8005060e263a014c025001a0074651839d198100963a4800d004a149c5b240258a2e198200fc01f0d61006e00f905c801b006c608800d0ba22dda00dc02500362764014839d17f900a60068b7707be156c081800d16ee0c2c20387b10cba19042d88c048037006c0068b770dd6001c69a865d0f4e1e1c3bb87a503e609bc4488ba71816011c2c6808d07a6117c17380a6804f00b41e4401b820a2ff2006c00d1822007401386e30cbe1e9c7d48a3f00362ff401881e5213e2bba00dc01f003a28fc00d810b0222003460880270dc6197c3d3877711222e9c3758d2f07aa32941e881eb180a0cc42dc878d181e12743b3806b08fa17ca00dc00d1822007401386e30cbe1e9c3bb8a3f16f63ebc0f2862300622ff43e48ba6801b00a400685bd0fb22f5c60283eb004e2a8c093801a801b007451f80270b8e2ff40158679056e352c2de82531546301413082e50b0600344ec402b97f2010c59c81c30b9a303c2508431056a27640018c568053318c5fc4027804e2ff428b85c71821009e207857f0a2e144c2868c1117f200cc5eb4025803a28fa010c0910282052c6d1401f803e217c2938884803f007c01086a70f1210f43eb83cf0f5219843418046804322c400f80250f121ea40104025804a1b9c2d988a2804b01fc03e856f0bb5008632e80211046007c32180251a1221da00fc01f112a14a43e84021803a1fd200fc01f111a009c00fc02110a6007a010c02900f601fc03e802f06e20084431802b051200d474181831c563a4c0a38eea805700ac4b280358cf200d2015c6790ac201e403f802b0ab20dc40108863050e0a04702826f0a9a05d401c8e1101b237e201cc85b054a0e1432781f880570dc4015818c806b464462740218042335c01a8cd904da00240629048806b0084849807f00fa326c68c81230b3e347a017c67900fe01e403e802f004242b46358d19207a167c2b1402f805200742e8802f0fc61f9c3e987e9006a17343f9403580f201f424e86b7056a1bb430440338cf21e12017c0330fb6218c0178813102200d43838405087a1e6c01c88210bba0ec42da881b1a5e1b9a01cc679016900d603c807d04f6)) (q (ReplayFast.packedGroup 5 0x1dc400a4005800634a447380048027011c633401180ce01a46f1400180860002007c03f0001002e0148001804a0044015800900a6000c000800d0062000401c8067001e00440158001007200340b9800b1629003e008802b0012348c0b38013045e08fc008802b01ce00040068009006e003c25c8151090a0732009c22f047e004401580e7000200e40068173001212e424384850031003e299801a800300240008fc1002200ac0a884b88003000400480110056011425a4001802200ac06080e70012079c008802b018200340b98017016632e4009800f0046006c017823f17a200042ca878f17c5006e0208560802f0044015800901d212d425c804101f5003e007800d0006009c004800d186a2c545f8806500ce3c4a007c00d001230d40228009001e019c5f8400f808200d431684d5002200ac006804502e63a74789814b001e372a008c003004a005c24b8023001a002400e801b079e011c6508059005a020403585571b96094411f8eef0002018c01980b3029e3c540cd801102a2129478b40118c06004400f4033805e00e2016c00d0036328424b80091e260174027824b047e111c03980768037125c006801b1e163a840418f1309123c942af85551629006e24b800d00660204783829d0912157c02f4017801a00940288003002e006c01980811e0e017c14e401b802e00340128f0b0106016a00bc00d004a000c00b823f0002092c12880230012125c0168059003602042fa84468037036c031805106463bbc75c81a11866024c70586751e1e11b400d819b0a863c5200bc06100ba00b400b8f1280c30184019806b1b91018678580791ba1017e0408f07091e3c342a88b1480bb020403e8dd080b7009c78940599d42020474e405380a212d2010c02101c5001604c800480a3058c002404d80420222025c0210ec5012601087ca808f344c0024045856e0012021c6650009010633c8004807f198c002403d8b96001201cc021007100ee0108386806f008453940358cce0012018c021169d00be0328b14805700142e880051e3e00340158f1100f601c46e78f09009205f41288e0d0b9a08fc12580731de2000475d80a31e4500ae00680278006009a014c351000900962e880048047171c0024011943e2aa40088c128043010c0024019800211fc42184e10711005600a80191bb201d4797401980e201fc6ed40159e5a375c03d8f2a802702cc0388cb8801b16f4002400b80ca3c4a003c007001317340024007800a19e46898d230069001601d804680070074009802f0026000c34183cf0d9e041c0038cc9004a0014052803100de0182001c6cf0d06162c00980070b86) (q (ReplayFast.packedGroup 2 0x136a007c0470013000c5ed803b0006004c00b8009001e26a42fc400f800610bc01e824d00ad0026009803b0006003c00484d509b618cc31d8483002900260018017007634a448980090a92015a00bc017000f000c21a8006800310d400e800f0076000407d8cb30046015200bc03b0036001426d8025002b) (ReplayFast.packedGroup 1 0x58c6500060004026804700360014012800713521dc4025800d00920084034874300210006012803b001e002400d8007000a000400a4007800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31767 : (runProg 6 (evenMask 217) (s31767,get4 s31767 0) p31767).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h23 h28 h30 h46 h63 h64 h80 h84 h93 h102 h106 h108 h109 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s31767 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4335,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z897,(R Z5335 u93 93),Z897,Z897⟩,⟨Z1805,(R Z5829 u109 109),Z1805,Z1805⟩,⟨Z2878,Z6976,Z2878,Z2878⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4633 u109 109) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1106,(R (R Z5453 u63 63) u127 127),Z1106,Z1106⟩,⟨(R u71 Z2007 71),Z6120,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3306 126),(R Z7322 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4965 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,(R (R Z5581 u93 93) u117 117),Z1288,Z1288⟩,⟨(R Z2240 u108 108),Z6416,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3524,(R (R Z7737 u28 28) u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z5056 u63 63) u127 127),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1584,Z5696,Z1584,Z1584⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6733 u80 80),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4411 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z942 u20 20) u23 23),(R Z5367 u102 102),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨Z1833,Z5854,Z1833,Z1833⟩,⟨(R u57 Z2941 57),(R Z7064 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4690 u63 63) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1165 71),(R Z5485 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2047,Z6200,Z2047,Z2047⟩,⟨Z3341,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R Z487 u76 76),Z4985,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1340 u122 122),(R Z5617 u109 109),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u46 Z2304 46),Z6492,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3570,(R Z7760 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z720 7),Z5219,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1637,(R (R Z5727 u102 102) u109 109),Z1637,Z1637⟩,⟨(R u116 Z2644 116),Z6761,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4485,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1007 84),Z5397,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1876,Z5960,Z1876,Z1876⟩,⟨(R u57 Z3020 57),(R Z7201 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4923 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1206 u23 23),(R Z5512 u93 93),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨Z2083,Z6268,Z2083,Z2083⟩,⟨Z3386,(R Z7548 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z5008 u102 102) u117 117),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1390,(R (R Z5637 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2434,Z6572,Z2434,Z2434⟩,⟨Z3619,Z7826,Z3619,Z3619⟩⟩,⟨⟨(R u12 Z775 12),(R (R Z5260 u102 102) u109 109),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u65 Z1692 65),(R Z5745 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2704 116),Z6818,(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z4054⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4542 u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1047 u23 23),(R Z5426 u93 93),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z1931,Z6036,Z1931,Z1931⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7258,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4945,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1232,(R Z5553 u93 93),Z1232,Z1232⟩,⟨Z2196,(R Z6340 u80 80),Z2196,Z2196⟩,⟨Z3472,Z7626,Z3472,Z3472⟩⟩,⟨⟨Z620,Z5039,Z620,Z620⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5660 u102 102),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),Z6656,(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,Z3696⟩,⟨⟨(R u65 Z856 65),(R (R Z5302 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u106 Z1753 106),Z5804,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u126 Z2816 126),Z6864,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4255⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4359,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z903 84),Z5347,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1815,(R (R Z5833 u109 109) u117 117),Z1815,Z1815⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6992 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z247,(R Z4638 u109 109),Z247,Z247⟩,⟨Z1112,(R Z5458 u102 102),Z1112,Z1112⟩,⟨(R u71 Z2016 71),Z6144,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3320,(R Z7379 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u12 Z441 12),(R (R Z4971 u93 93) u109 109),(R u12 Z441 12),(R u12 Z441 12)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5587 u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u12 Z2249 12),(R Z6436 u108 108),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3531,(R Z7743 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z695,Z5199,Z695,Z695⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5703 u117 117),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2596,Z6748,Z2596,Z2596⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4434,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z952 84),(R Z5371 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1845,Z5860,Z1845,Z1845⟩,⟨(R u121 Z2954 121),(R Z7097 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z4707 u63 63) u127 127),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u71 Z1172 71),Z5491,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2055,Z6216,Z2055,Z2055⟩,⟨Z3355,(R (R Z7464 u80 80) u108 108),Z3355,Z3355⟩⟩,⟨⟨Z519,(R (R Z4990 u63 63) u127 127),Z519,Z519⟩,⟨Z1361,(R Z5621 u117 117),Z1361,Z1361⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6512,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3589,(R Z7767 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5227 u93 93) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1653 u80 80),(R Z5732 u102 102),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u116 Z2649 116),(R (R Z6783 u28 28) u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4498 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5407 u63 63) u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1893,Z5976,Z1893,Z1893⟩,⟨(R u57 Z3033 57),(R Z7217 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z334,Z4928,Z334,Z334⟩,⟨(R u84 Z1213 84),(R (R (R Z5520 u63 63) u93 93) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6284,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3425,(R Z7578 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u12 Z561 12),(R Z5021 u109 109),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1421,Z5641,Z1421,Z1421⟩,⟨(R Z2452 u127 127),(R Z6588 u108 108),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3642,(R Z7845 u108 108),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z814 1),(R Z5277 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),(R (R (R Z5751 u63 63) u102 102) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z6840 u28 28),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,(R Z4080 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4548 u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5430 u63 63) u93 93) u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u46 Z1939 46),Z6052,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u126 Z3195 126),(R Z7268 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4951 u63 63) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1244 57),(R (R Z5561 u93 93) u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2210,Z6360,Z2210,Z2210⟩,⟨Z3491,(R Z7656 u108 108),Z3491,Z3491⟩⟩,⟨⟨Z626,(R Z5043 u117 117),Z626,Z626⟩,⟨(R u126 Z1541 126),Z5677,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2509 57),(R Z6676 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3750⟩,⟨⟨Z871,(R (R Z5311 u63 63) u127 127),Z871,Z871⟩,⟨Z1771,(R (R Z5810 u63 63) u127 127),Z1771,Z1771⟩,⟨Z2828,Z6875,Z2828,Z2828⟩,(R Z4271 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4371 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z908,Z5354,Z908,Z908⟩,⟨Z1819,(R (R (R Z5837 u63 63) u109 109) u127 127),Z1819,Z1819⟩,⟨(R u116 Z2916 116),Z7003,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z269,(R (R (R Z4645 u63 63) u109 109) u127 127),Z269,Z269⟩,⟨Z1124,(R (R (R Z5463 u63 63) u102 102) u127 127),Z1124,Z1124⟩,⟨(R u71 Z2022 71),Z6168,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3324,(R (R Z7419 u80 80) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u12 Z454 12),(R (R Z4975 u93 93) u117 117),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1322,(R Z5599 u102 102),Z1322,Z1322⟩,⟨Z2259,(R Z6456 u28 28),Z2259,Z2259⟩,⟨Z3547,(R Z7749 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z5208 u93 93),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1606,(R (R Z5707 u63 63) u127 127),Z1606,Z1606⟩,⟨Z2613,Z6753,Z2613,Z2613⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4455 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z999 84),Z5385,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1851,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1851,Z1851⟩,⟨(R u121 Z2958 121),Z7152,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,Z5496,Z1182,Z1182⟩,⟨Z2074,(R Z6236 u80 80),Z2074,Z2074⟩,⟨Z3373,(R (R Z7485 u80 80) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R Z541 u76 76),Z4995,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1372,(R Z5625 u109 109),Z1372,Z1372⟩,⟨(R u46 (R Z2370 u42 42) 46),Z6532,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3609,Z7779,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z749 71),(R Z5236 u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1657 u80 80),(R Z5736 u102 102),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u116 Z2695 116),(R (R Z6789 u80 80) u108 108),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4512 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5416 u63 63) u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5992 u28 28),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u121 Z3058 121),(R Z7234 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4934,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1220 84),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2125 121),(R Z6304 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3433,(R Z7591 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R (R Z5028 u63 63) u127 127),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R u84 Z1429 84),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2459,(R Z6616 u108 108),Z2459,Z2459⟩,Z3651⟩,⟨⟨(R u1 Z825 1),Z5283,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1715,(R Z5791 u109 109),Z1715,Z1715⟩,⟨(R u116 (R u84 Z2712 84) 116),(R (R Z6844 u28 28) u108 108),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4595,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1077,Z5437,Z1077,Z1077⟩,⟨(R u7 Z1986 7),Z6076,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3203 126),Z7275,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4955 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1251 57),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2226,Z6376,Z2226,Z2226⟩,⟨Z3501,(R Z7692 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5047 u117 117),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u126 Z1546 126),(R (R Z5683 u109 109) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2524 57),(R Z6700 u108 108),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3762⟩,⟨⟨Z883,Z5318,Z883,Z883⟩,⟨Z1787,(R (R Z5815 u63 63) u127 127),Z1787,Z1787⟩,⟨(R (R Z2850 u23 23) u63 63),Z6903,(R (R Z2850 u23 23) u63 63),(R (R Z2850 u23 23) u63 63)⟩,(R Z4284 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4392 u93 93) u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R (R Z5362 u63 63) u127 127),Z917,Z917⟩,⟨Z1825,Z5850,Z1825,Z1825⟩,⟨(R u116 Z2923 116),(R Z7043 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4670 u63 63) u127 127),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1128,Z5478,Z1128,Z1128⟩,⟨Z2036,Z6184,Z2036,Z2036⟩,⟨Z3333,(R (R Z7440 u80 80) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u106 Z476 106),(R Z4980 u102 102),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1336 u122 122),(R Z5603 u102 102),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2263 u42 42),Z6472,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3563,(R Z7754 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z713 7),Z5213,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5721 u102 102) u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2635 u52 52),Z6757,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4470 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5393 u109 109) u117 117),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u116 Z1860 116),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2962 121),(R Z7184 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4730 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1202,(R (R Z5507 u63 63) u127 127),Z1202,Z1202⟩,⟨(R Z2079 u102 102),Z6252,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3380,(R Z7524 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z5004 u102 102) u109 109),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1381,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1381,Z1381⟩,⟨(R Z2425 u63 63),(R Z6552 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3614,(R Z7791 u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u12 Z769 12),(R (R Z5246 u63 63) u127 127),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R u1 Z1666 1),(R Z5741 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6795,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4528 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1028,(R Z5422 u93 93),Z1028,Z1028⟩,⟨Z1925,Z6012,Z1925,Z1925⟩,⟨Z3071,(R Z7250 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z342 7),Z4939,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1224,(R (R (R Z5538 u93 93) u102 102) u117 117),Z1224,Z1224⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6324 u80 80),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3445,(R Z7596 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z603,(R (R (R Z5035 u63 63) u109 109) u127 127),Z603,Z603⟩,⟨(R u84 Z1438 84),(R (R Z5655 u102 102) u109 109),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2479 u64 64),Z6636,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3665⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1734 u42 42),Z5800,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6849,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4249 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4623 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5441,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z6100,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3302 126),(R Z7287 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4960,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2236 u108 108),Z6400,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3517,(R Z7723 u108 108),Z3517,Z3517⟩⟩,⟨⟨Z654,(R Z5052 u117 117),Z654,Z654⟩,⟨(R Z1574 u23 23),Z5687,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u121 Z2547 121),Z6720,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3778⟩,⟨⟨(R Z888 u20 20),(R Z5327 u93 93),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1791,(R (R (R Z5822 u63 63) u109 109) u127 127),Z1791,Z1791⟩,⟨(R Z2874 u117 117),(R Z6940 u80 80),(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4316 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4340 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z899,(R Z5341 u102 102),Z899,Z899⟩,⟨Z1808,(R Z5830 u109 109),Z1808,Z1808⟩,⟨Z2888,(R Z6978 u108 108),Z2888,Z2888⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4634 u109 109) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1107,(R Z5455 u102 102),Z1107,Z1107⟩,⟨(R u71 Z2010 71),Z6124,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3317,Z7337,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z428 65),(R Z4967 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1296,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z1296,Z1296⟩,⟨Z2241,Z6424,Z2241,Z2241⟩,⟨Z3527,(R Z7738 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z683,Z5193,Z683,Z683⟩,⟨Z1585,(R (R Z5697 u63 63) u127 127),Z1585,Z1585⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6738 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4419 u63 63) u93 93) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z943 u23 23),(R Z5368 u102 102),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1836,(R (R Z5856 u63 63) u127 127),Z1836,Z1836⟩,⟨(R u57 Z2946 57),Z7065,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4691 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2052,Z6204,Z2052,Z2052⟩,⟨Z3351,(R (R Z7450 u28 28) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z493,Z4986,Z493,Z493⟩,⟨Z1341,Z5618,Z1341,Z1341⟩,⟨Z2310,(R Z6496 u28 28),Z2310,Z2310⟩,⟨Z3572,(R Z7762 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5221 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1641,(R (R (R Z5728 u102 102) u109 109) u117 117),Z1641,Z1641⟩,⟨(R u116 Z2645 116),Z6763,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4486,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1008 84),Z5401,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1879,Z5964,Z1879,Z1879⟩,⟨(R u57 Z3021 57),Z7203,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4924,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1207 u20 20) u23 23),(R (R Z5513 u93 93) u109 109),(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨(R u57 Z2095 57),Z6272,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3388,(R Z7557 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u12 Z555 12),(R Z5009 u102 102),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1391,Z5638,Z1391,Z1391⟩,⟨(R (R Z2448 u109 109) u127 127),Z6576,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3620,(R Z7827 u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u12 Z777 12),(R Z5263 u102 102),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u65 Z1694 65),(R (R (R Z5746 u63 63) u102 102) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6819 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z4056⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4543 u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1049 u23 23),(R (R Z5427 u93 93) u117 117),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u46 Z1933 46),Z6040,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u116 Z3106 116),(R Z7261 u108 108),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z364 71),Z4946,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1235,(R (R Z5555 u93 93) u117 117),Z1235,Z1235⟩,⟨Z2198,(R Z6348 u80 80),Z2198,Z2198⟩,⟨Z3473,(R Z7639 u108 108),Z3473,Z3473⟩⟩,⟨⟨Z621,Z5040,Z621,Z621⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5661 u102 102),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z6660 u108 108),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3716⟩,⟨⟨Z859,(R Z5303 u117 117),Z859,Z859⟩,⟨(R u106 Z1758 106),(R (R Z5806 u63 63) u127 127),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z2821 u102 102) u117 117),(R Z6865 u108 108),(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,Z4263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4360,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z904 84),Z5349,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1816,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z1816,Z1816⟩,⟨(R u116 Z2910 116),(R Z6994 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z259,(R Z4640 u109 109),Z259,Z259⟩,⟨Z1114,(R Z5459 u102 102),Z1114,Z1114⟩,⟨(R u71 Z2018 71),Z6148,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3321,Z7391,Z3321,Z3321⟩⟩,⟨⟨(R u12 Z443 12),(R Z4972 u93 93),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5589,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2250,Z6440,Z2250,Z2250⟩,⟨Z3534,(R (R Z7744 u28 28) u108 108),Z3534,Z3534⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z5203,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R (R Z5704 u63 63) u117 117) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u116 Z2602 116),(R Z6749 u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4447,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z969,(R (R (R Z5372 u63 63) u102 102) u127 127),Z969,Z969⟩,⟨(R u116 Z1847 116),(R (R Z5861 u63 63) u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2955 121),Z7112,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4709 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R (R Z5493 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2061,(R Z6220 u108 108),Z2061,Z2061⟩,⟨Z3357,(R (R Z7470 u80 80) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z535,(R Z4991 u102 102),Z535,Z535⟩,⟨(R Z1364 u28 28),Z5622,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6516,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3591,Z7769,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5231 u93 93) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1654,(R Z5733 u102 102),Z1654,Z1654⟩,⟨Z2658,(R Z6785 u80 80),Z2658,Z2658⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4502,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5409,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1895,Z5980,Z1895,Z1895⟩,⟨(R u57 Z3034 57),(R Z7223 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4929 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1215 84),(R (R Z5521 u93 93) u102 102),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6292,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3427,(R Z7588 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u12 Z564 12),Z5023,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u84 Z1422 84),(R (R Z5642 u63 63) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6592,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3644⟩,⟨⟨(R u1 Z817 1),Z5279,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1701 65),(R (R (R Z5752 u63 63) u102 102) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2709 116),(R Z6841 u28 28),(R u116 Z2709 116),(R u116 Z2709 116)⟩,(R Z4092 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4589 u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5431,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1977,Z6056,Z1977,Z1977⟩,⟨(R u126 Z3197 126),Z7271,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z387,(R Z4952 u93 93),Z387,Z387⟩,⟨(R u57 Z1245 57),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2212,(R Z6364 u28 28),Z2212,Z2212⟩,⟨Z3495,(R Z7674 u108 108),Z3495,Z3495⟩⟩,⟨⟨(R Z646 u93 93),Z5044,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u126 Z1542 126),Z5678,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2512 57),Z6680,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3752⟩,⟨⟨Z873,(R (R Z5312 u63 63) u127 127),Z873,Z873⟩,⟨Z1773,(R Z5811 u117 117),Z1773,Z1773⟩,⟨Z2837,Z6877,Z2837,Z2837⟩,(R Z4272 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4375 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z909,(R Z5355 u109 109),Z909,Z909⟩,⟨Z1820,Z5840,Z1820,Z1820⟩,⟨(R u116 Z2917 116),(R Z7018 u108 108),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z270,(R (R (R Z4646 u63 63) u109 109) u127 127),Z270,Z270⟩,⟨Z1125,(R Z5473 u109 109),Z1125,Z1125⟩,⟨(R u71 Z2023 71),Z6172,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3325,(R Z7428 u80 80),Z3325,Z3325⟩⟩,⟨⟨(R Z465 u42 42),(R Z4976 u93 93),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨Z1326,(R (R Z5600 u102 102) u109 109),Z1326,Z1326⟩,⟨(R u12 Z2260 12),Z6460,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3548,(R (R Z7750 u28 28) u108 108),Z3548,Z3548⟩⟩,⟨⟨Z705,Z5209,Z705,Z705⟩,⟨Z1614,(R (R Z5717 u102 102) u109 109),Z1614,Z1614⟩,⟨Z2631,(R Z6754 u28 28),Z2631,Z2631⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4465 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5387,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u116 Z1854 116),Z5866,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z2959 121),(R Z7154 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1196,(R (R Z5498 u63 63) u127 127),Z1196,Z1196⟩,⟨Z2076,Z6240,Z2076,Z2076⟩,⟨Z3375,(R Z7491 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z543 u76 76),Z4997,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1373,(R Z5626 u109 109),Z1373,Z1373⟩,⟨Z2401,(R Z6536 u28 28),Z2401,Z2401⟩,⟨Z3610,(R Z7783 u108 108),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z751 71),(R Z5239 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1658 u80 80),(R (R (R Z5737 u63 63) u102 102) u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6790 u80 80),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4523 u102 102) u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5417 u63 63) u127 127),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z5996,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z3059 121),Z7241,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4935,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1221 84),(R (R Z5533 u93 93) u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u106 Z2171 106),(R Z6308 u80 80),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3437,(R Z7592 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z5031 u109 109),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u84 Z1431 84),(R (R Z5651 u63 63) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2461,Z6620,Z2461,Z2461⟩,Z3656⟩,⟨⟨(R u1 Z827 1),(R (R Z5284 u63 63) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1718,(R (R Z5792 u109 109) u117 117),Z1718,Z1718⟩,⟨(R u116 Z2713 116),(R Z6845 u28 28),(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z4191⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4599,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1079,Z5438,Z1079,Z1079⟩,⟨(R u7 Z1987 7),Z6080,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3208 126),Z7282,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z401 1),Z4957,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 Z1254 57),(R Z5572 u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2230,Z6380,Z2230,Z2230⟩,⟨Z3503,(R (R Z7693 u28 28) u108 108),Z3503,Z3503⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z5048,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1553,(R Z5684 u109 109),Z1553,Z1553⟩,⟨(R u121 Z2535 121),Z6708,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3763⟩,⟨⟨Z884,Z5321,Z884,Z884⟩,⟨Z1788,(R (R Z5816 u63 63) u127 127),Z1788,Z1788⟩,⟨(R (R Z2851 u23 23) u63 63),Z6905,(R (R Z2851 u23 23) u63 63),(R (R Z2851 u23 23) u63 63)⟩,Z4303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4399 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z932,(R Z5364 u102 102),Z932,Z932⟩,⟨Z1827,(R (R Z5851 u63 63) u127 127),Z1827,Z1827⟩,⟨Z2924,(R Z7049 u108 108),Z2924,Z2924⟩⟩,⟨⟨(R Z296 u102 102),(R Z4679 u117 117),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1158 71),(R (R Z5480 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2041,Z6188,Z2041,Z2041⟩,⟨Z3335,(R (R Z7444 u28 28) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u106 Z484 106),Z4982,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1337 u122 122),(R (R Z5604 u102 102) u117 117),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u46 Z2296 46),Z6476,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3564,(R (R Z7755 u28 28) u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z714 7),Z5216,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5722 u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2637 u52 52),Z6758,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4478,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1004 84),(R Z5394 u109 109),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1866 u108 108),(R (R (R Z5871 u63 63) u117 117) u127 127),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z2963 121),(R (R Z7192 u28 28) u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4731 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1203 u20 20) u23 23),(R (R Z5508 u63 63) u127 127),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R Z2080 u102 102),(R Z6256 u28 28),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3382,(R Z7526 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u12 Z548 12),(R Z5005 u102 102),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1384,Z5632,Z1384,Z1384⟩,⟨(R Z2426 u63 63),(R (R Z6556 u28 28) u108 108),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3615,(R Z7793 u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u12 Z770 12),(R Z5247 u102 102),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u1 Z1668 1),(R (R (R Z5742 u63 63) u102 102) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2700 116),(R Z6802 u108 108),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3923⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4531 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1032,(R (R Z5423 u93 93) u109 109),Z1032,Z1032⟩,⟨(R u46 Z1926 46),(R Z6016 u108 108),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7252 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4941 u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1225 84),(R (R Z5539 u93 93) u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R Z6328 u80 80),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3469,Z7604,Z3469,Z3469⟩⟩,⟨⟨Z606,Z5036,Z606,Z606⟩,⟨(R Z1443 u76 76),(R Z5656 u102 102),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2488,(R Z6640 u108 108),Z2488,Z2488⟩,Z3689⟩,⟨⟨(R u65 Z849 65),Z5296,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1740 106),(R (R Z5801 u63 63) u127 127),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6852 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4624 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5442 u63 63) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z6104,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3303 126),(R Z7289 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4961,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),(R (R Z5577 u93 93) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2237 u108 108),Z6404,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3519,(R Z7734 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u46 Z656 46),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R Z1577 u23 23) u63 63),(R Z5689 u117 117),(R (R Z1577 u23 23) u63 63),(R (R Z1577 u23 23) u63 63)⟩,⟨(R u121 Z2548 121),(R Z6727 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3780⟩,⟨⟨(R u84 Z891 84),(R Z5328 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1796,(R Z5826 u109 109),Z1796,Z1796⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R Z6942 u80 80) u108 108),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z4319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4347,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z901 84),Z5343,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1813,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1813,Z1813⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6986,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4635 u109 109) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,(R (R Z5456 u102 102) u109 109),Z1108,Z1108⟩,⟨(R u71 Z2012 71),Z6128,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3318,(R Z7357 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4968 u93 93) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5585 u63 63) u93 93) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2247,Z6428,Z2247,Z2247⟩,⟨Z3528,(R Z7740 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z684,Z5196,Z684,Z684⟩,⟨(R Z1600 u93 93),Z5699,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6741,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4420 u63 63) u93 93) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z945 84),(R (R Z5369 u102 102) u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1839 u52 52),(R Z5857 u117 117),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z2947 57),(R (R Z7072 u28 28) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z313 7),(R Z4693 u117 117),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u71 Z1169 71),Z5488,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2053,Z6208,Z2053,Z2053⟩,⟨Z3352,(R (R Z7452 u28 28) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u12 Z500 12),(R Z4987 u117 117),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1355,Z5619,Z1355,Z1355⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6500,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3575,(R (R Z7763 u28 28) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z723 7),(R Z5222 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1643,(R (R Z5730 u102 102) u109 109),Z1643,Z1643⟩,⟨(R u116 Z2646 116),(R Z6769 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4488,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5402 u63 63) u127 127),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1885,Z5968,Z1885,Z1885⟩,⟨(R u57 Z3022 57),Z7204,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4925,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1209 84),(R (R Z5517 u93 93) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2097 57),Z6276,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3390,(R Z7568 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u12 Z557 12),(R Z5010 u102 102),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1392,(R Z5639 u117 117),Z1392,Z1392⟩,⟨(R (R Z2450 u109 109) u127 127),Z6580,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3632,Z7836,Z3632,Z3632⟩⟩,⟨⟨Z782,(R Z5266 u102 102),Z782,Z782⟩,⟨(R u65 Z1695 65),(R (R (R (R Z5749 u63 63) u102 102) u117 117) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2706 116),(R Z6835 u108 108),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z4069⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4546 u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1070 u93 93),(R Z5428 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u46 Z1935 46),(R Z6044 u80 80),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u116 Z3115 116),Z7262,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4947,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2206,Z6352,Z2206,Z2206⟩,⟨Z3488,(R (R Z7648 u28 28) u108 108),Z3488,Z3488⟩⟩,⟨⟨Z623,(R (R Z5041 u63 63) u127 127),Z623,Z623⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5662 u63 63) u102 102) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),Z6664,(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,Z3725⟩,⟨⟨Z864,(R (R Z5306 u63 63) u127 127),Z864,Z864⟩,⟨(R Z1761 u102 102),(R Z5807 u117 117),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2825,Z6866,Z2825,Z2825⟩,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4367 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z905 84),(R (R Z5351 u63 63) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1817,(R Z5835 u109 109),Z1817,Z1817⟩,⟨(R u116 Z2911 116),(R Z6996 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z267,(R Z4643 u109 109),Z267,Z267⟩,⟨Z1115,(R (R Z5460 u102 102) u117 117),Z1115,Z1115⟩,⟨(R u71 Z2019 71),Z6152,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3322,(R (R Z7407 u80 80) u108 108),Z3322,Z3322⟩⟩,⟨⟨Z446,(R Z4973 u93 93),Z446,Z446⟩,⟨Z1317,(R Z5594 u117 117),Z1317,Z1317⟩,⟨(R u12 Z2251 12),Z6448,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3545,(R Z7745 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z5205,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R Z1604 u127 127),Z5705,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2605,Z6750,Z2605,Z2605⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4449,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z997 84),(R Z5382 u109 109),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1848,(R (R Z5862 u63 63) u127 127),Z1848,Z1848⟩,⟨(R u121 Z2956 121),(R Z7128 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4714 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),Z5494,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2064,Z6224,Z2064,Z2064⟩,⟨Z3359,(R (R Z7479 u80 80) u108 108),Z3359,Z3359⟩⟩,⟨⟨Z538,Z4993,Z538,Z538⟩,⟨(R Z1365 u28 28),Z5623,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6520 u108 108),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3593,(R Z7772 u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1655 u80 80),(R (R Z5734 u102 102) u117 117),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2665,(R Z6786 u80 80),Z2665,Z2665⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4506,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1013 84),(R (R Z5411 u63 63) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1897,Z5984,Z1897,Z1897⟩,⟨(R u121 Z3047 121),Z7227,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4931,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1217,(R (R Z5524 u93 93) u109 109),Z1217,Z1217⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6296 u80 80),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3428,(R Z7589 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z5024,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u84 Z1425 84),(R Z5643 u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2454,Z6600,Z2454,Z2454⟩,Z3645⟩,⟨⟨(R u1 Z819 1),Z5280,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1706,(R Z5789 u109 109),Z1706,Z1706⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6842 u28 28),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z4099⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4590 u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5432 u102 102),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1981 7),Z6060,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3199 126),Z7273,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4953,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R (R Z5563 u93 93) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2213,Z6368,Z2213,Z2213⟩,⟨Z3498,(R Z7688 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z647 u109 109),Z5045,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u126 Z1544 126),(R (R Z5679 u63 63) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2515 57),Z6688,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3754⟩,⟨⟨Z881,(R Z5313 u93 93),Z881,Z881⟩,⟨Z1779,(R Z5812 u117 117),Z1779,Z1779⟩,⟨(R Z2848 u23 23),(R Z6878 u108 108),(R Z2848 u23 23),(R Z2848 u23 23)⟩,Z4277⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4387 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z910,Z5356,Z910,Z910⟩,⟨Z1822,Z5841,Z1822,Z1822⟩,⟨Z2920,(R Z7027 u108 108),Z2920,Z2920⟩⟩,⟨⟨Z287,(R (R (R Z4647 u63 63) u109 109) u127 127),Z287,Z287⟩,⟨Z1126,Z5475,Z1126,Z1126⟩,⟨Z2024,(R Z6176 u80 80),Z2024,Z2024⟩,⟨Z3326,(R (R Z7430 u80 80) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z472,(R (R (R Z4978 u63 63) u93 93) u127 127),Z472,Z472⟩,⟨Z1328,(R Z5601 u102 102),Z1328,Z1328⟩,⟨(R u12 Z2261 12),Z6464,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3550,(R Z7751 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z707 7),Z5210,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5719 u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2632,Z6755,Z2632,Z2632⟩,Z3828⟩⟩,⟨⟨⟨Z35,(R (R Z4467 u63 63) u127 127),Z35,Z35⟩,⟨(R u84 Z1001 84),(R (R Z5389 u63 63) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u116 Z1856 116),(R (R Z5867 u63 63) u127 127),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u121 Z2960 121),(R Z7159 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4722,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1197,(R (R Z5502 u63 63) u127 127),Z1197,Z1197⟩,⟨(R Z2077 u102 102),Z6244,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z3376,(R Z7508 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R Z544 u76 76),(R Z4998 u117 117),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1375,(R (R Z5628 u109 109) u117 117),Z1375,Z1375⟩,⟨Z2402,(R Z6544 u28 28),Z2402,Z2402⟩,⟨Z3611,(R Z7787 u108 108),Z3611,Z3611⟩⟩,⟨⟨(R u12 Z759 12),(R Z5243 u117 117),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1659,(R Z5738 u102 102),Z1659,Z1659⟩,⟨(R u116 Z2697 116),(R Z6792 u80 80),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4524 u102 102) u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1017 84),(R Z5418 u93 93),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),Z6004,(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z3060 121),(R Z7244 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4937,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1222,(R (R (R Z5534 u93 93) u102 102) u109 109),Z1222,Z1222⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R Z6312 u28 28) u80 80),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3441,(R (R Z7593 u28 28) u108 108),Z3441,Z3441⟩⟩,⟨⟨Z599,(R (R Z5032 u109 109) u117 117),Z599,Z599⟩,⟨Z1433,(R (R Z5652 u63 63) u127 127),Z1433,Z1433⟩,⟨Z2463,Z6628,Z2463,Z2463⟩,Z3658⟩,⟨⟨(R u65 Z843 65),(R Z5287 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1724,(R Z5794 u109 109),Z1724,Z1724⟩,⟨Z2735,(R Z6847 u28 28),Z2735,Z2735⟩,(R Z4211 u102 102)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4603,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1082,(R Z5439 u117 117),Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z6084,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z7283 u108 108),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4958 u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1265 121),(R (R Z5573 u93 93) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2233,Z6384,Z2233,Z2233⟩,⟨Z3505,Z7704,Z3505,Z3505⟩⟩,⟨⟨Z652,(R (R Z5050 u63 63) u127 127),Z652,Z652⟩,⟨Z1554,(R Z5685 u109 109),Z1554,Z1554⟩,⟨(R u121 Z2541 121),Z6717,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3775⟩,⟨⟨(R Z885 u20 20),Z5324,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1789,(R Z5818 u109 109),Z1789,Z1789⟩,⟨(R (R Z2872 u117 117) u127 127),Z6906,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R (R Z4311 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4402 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z938 u20 20) u23 23),(R (R Z5365 u102 102) u109 109),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z1829,(R (R Z5852 u63 63) u127 127),Z1829,Z1829⟩,⟨Z2928,Z7050,Z2928,Z2928⟩⟩,⟨⟨(R Z297 u102 102),Z4683,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1161 71),(R Z5481 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2042,Z6192,Z2042,Z2042⟩,⟨Z3337,(R (R Z7446 u28 28) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u106 Z485 106),(R Z4983 u109 109),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R Z1338 u122 122),(R Z5605 u102 102),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u46 Z2297 46),(R Z6480 u108 108),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3566,(R Z7758 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z716 7),Z5217,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1633,(R Z5723 u102 102),Z1633,Z1633⟩,⟨(R u116 Z2640 116),Z6759,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4480,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5395 u109 109),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1871,(R (R Z5872 u63 63) u127 127),Z1871,Z1871⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z7198 u80 80) u108 108),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4732 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1204 u20 20) u23 23),(R Z5509 u93 93),(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨Z2081,Z6260,Z2081,Z2081⟩,⟨Z3384,(R (R Z7527 u28 28) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u12 Z550 12),(R Z5006 u102 102),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1388,Z5633,Z1388,Z1388⟩,⟨(R Z2427 u63 63),(R Z6560 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3616,(R Z7799 u108 108),Z3616,Z3616⟩⟩,⟨⟨(R u12 Z771 12),Z5249,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u1 Z1672 1),(R (R Z5743 u102 102) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6808 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3939⟩⟩,⟨⟨⟨Z88,(R Z4535 u102 102),Z88,Z88⟩,⟨(R Z1044 u23 23),(R Z5424 u93 93),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1928,Z6020,Z1928,Z1928⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7253 u28 28) u108 108),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4943,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1226 84),(R (R (R (R Z5541 u63 63) u93 93) u102 102) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2189,(R Z6332 u80 80),Z2189,Z2189⟩,⟨Z3470,(R Z7614 u108 108),Z3470,Z3470⟩⟩,⟨⟨Z609,Z5037,Z609,Z609⟩,⟨Z1461,(R Z5657 u102 102),Z1461,Z1461⟩,⟨(R (R Z2501 u108 108) u110 110),Z6644,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3690⟩,⟨⟨(R u65 Z853 65),Z5300,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u106 Z1746 106),Z5802,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u126 Z2809 126),Z6855,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4252 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4631 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R Z5443 u102 102),Z1103,Z1103⟩,⟨(R u7 Z1996 7),Z6108,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3304 126),(R (R Z7297 u28 28) u80 80),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4962 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),(R Z5578 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2238 u108 108),Z6408,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3521,(R Z7735 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u46 Z661 46),Z5054,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R (R Z1578 u23 23) u63 63),Z5691,(R (R Z1578 u23 23) u63 63),(R (R Z1578 u23 23) u63 63)⟩,⟨(R Z2556 u117 117),Z6731,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3782⟩,⟨⟨(R u84 Z892 84),(R Z5331 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1797,(R (R (R Z5827 u63 63) u109 109) u127 127),Z1797,Z1797⟩,⟨(R Z2876 u127 127),(R Z6955 u108 108),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4356 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z902 84),Z5346,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1814,(R (R Z5832 u109 109) u117 117),Z1814,Z1814⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6988 u108 108),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4636 u109 109) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1109,(R Z5457 u102 102),Z1109,Z1109⟩,⟨(R u71 Z2013 71),Z6136,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3319,(R (R Z7358 u28 28) u108 108),Z3319,Z3319⟩⟩,⟨⟨Z440,(R Z4970 u93 93),Z440,Z440⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5586 u63 63) u93 93) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2248,Z6432,Z2248,Z2248⟩,⟨Z3530,(R Z7741 u28 28),Z3530,Z3530⟩⟩,⟨⟨Z686,(R Z5197 u102 102),Z686,Z686⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5701 u63 63) u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u116 Z2589 116),(R Z6744 u108 108),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4422,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z948 84),(R Z5370 u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1842 u52 52),(R (R (R Z5859 u63 63) u117 117) u127 127),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7078 u80 80) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4706 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),(R Z5490 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2054,Z6212,Z2054,Z2054⟩,⟨Z3353,(R Z7461 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u12 Z503 12),Z4988,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1358,Z5620,Z1358,Z1358⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6508,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3579,(R (R Z7765 u28 28) u108 108),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z725 7),(R Z5226 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1650,(R (R (R (R Z5731 u63 63) u102 102) u109 109) u127 127),Z1650,Z1650⟩,⟨(R u116 Z2647 116),(R Z6775 u108 108),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4490,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1010 84),Z5403,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1888,(R Z5972 u80 80),Z1888,Z1888⟩,⟨(R u57 Z3032 57),(R Z7211 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4926 u102 102),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1212,(R Z5518 u93 93),Z1212,Z1212⟩,⟨(R u57 Z2099 57),(R Z6280 u108 108),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3412,Z7572,Z3412,Z3412⟩⟩,⟨⟨(R u12 Z559 12),(R (R (R Z5011 u63 63) u102 102) u127 127),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1393,Z5640,Z1393,Z1393⟩,⟨(R (R Z2451 u109 109) u127 127),Z6584,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3635,(R Z7843 u108 108),Z3635,Z3635⟩⟩,⟨⟨Z811,(R (R (R Z5267 u63 63) u102 102) u127 127),Z811,Z811⟩,⟨(R u65 Z1698 65),(R Z5750 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6839 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z4071⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4547 u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5429 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1937,Z6048,Z1937,Z1937⟩,⟨(R (R Z3120 u108 108) u122 122),Z7265,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z367 71),Z4950,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1242 57),(R (R Z5559 u93 93) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,Z6356,Z2207,Z2207⟩,⟨Z3489,Z7654,Z3489,Z3489⟩⟩,⟨⟨Z625,Z5042,Z625,Z625⟩,⟨(R u126 Z1539 126),Z5673,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2507,Z6672,Z2507,Z2507⟩,Z3742⟩,⟨⟨Z869,(R (R (R Z5309 u63 63) u117 117) u127 127),Z869,Z869⟩,⟨Z1765,Z5808,Z1765,Z1765⟩,⟨Z2826,(R Z6874 u108 108),Z2826,Z2826⟩,Z4267⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4368 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z906 84),(R Z5352 u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1818,(R (R (R Z5836 u63 63) u109 109) u127 127),Z1818,Z1818⟩,⟨Z2914,(R (R Z6997 u28 28) u108 108),Z2914,Z2914⟩⟩,⟨⟨Z268,(R Z4644 u109 109),Z268,Z268⟩,⟨Z1123,(R Z5461 u102 102),Z1123,Z1123⟩,⟨(R u71 Z2021 71),Z6160,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3323,(R (R Z7413 u28 28) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u12 Z452 12),(R Z4974 u93 93),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1320,(R (R Z5597 u63 63) u127 127),Z1320,Z1320⟩,⟨(R u12 Z2252 12),Z6452,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3546,(R Z7748 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5207 u63 63) u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5706 u63 63) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2611 u122 122),Z6752,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4453 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z998 84),Z5384,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u116 Z1850 116),(R Z5863 u117 117),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u121 Z2957 121),(R (R Z7133 u28 28) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1177,(R Z5495 u117 117),Z1177,Z1177⟩,⟨Z2073,Z6232,Z2073,Z2073⟩,⟨Z3372,(R (R Z7483 u80 80) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R Z540 u76 76),(R Z4994 u109 109),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1370,(R (R Z5624 u63 63) u127 127),Z1370,Z1370⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6524,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3594,(R Z7778 u108 108),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z748 71),Z5235,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1656 u80 80),(R Z5735 u102 102),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u116 Z2694 116),(R Z6788 u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4510 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R (R (R Z1918 u102 102) u109 109) u117 117),Z5988,(R (R (R Z1918 u102 102) u109 109) u117 117),(R (R (R Z1918 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z3048 121),Z7232,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4932,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1219 84),(R Z5525 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2123 121),(R Z6300 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3430,(R Z7590 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z5025 u117 117),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1427,(R (R Z5646 u63 63) u127 127),Z1427,Z1427⟩,⟨(R u46 Z2456 46),Z6604,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3649⟩,⟨⟨(R u1 Z823 1),(R Z5281 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,(R Z5790 u109 109),Z1712,Z1712⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z6843 u28 28),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,Z4112⟩⟩,⟨⟨⟨Z141,Z4594,Z141,Z141⟩,⟨Z1076,Z5434,Z1076,Z1076⟩,⟨(R u7 Z1984 7),Z6068,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3201 126),(R Z7274 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z395 1),Z4954,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1250 57),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2214,Z6372,Z2214,Z2214⟩,⟨Z3500,(R Z7690 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z5046 u63 63) u127 127),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u126 Z1545 126),(R Z5681 u109 109),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2518 57),(R Z6692 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3756⟩,⟨⟨Z882,(R Z5316 u102 102),Z882,Z882⟩,⟨Z1782,(R (R (R Z5813 u63 63) u117 117) u127 127),Z1782,Z1782⟩,⟨(R (R Z2849 u23 23) u63 63),(R Z6880 u108 108),(R (R Z2849 u23 23) u63 63),(R (R Z2849 u23 23) u63 63)⟩,Z4280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4390 u93 93) u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z915,Z5361,Z915,Z915⟩,⟨Z1823,(R (R Z5842 u63 63) u127 127),Z1823,Z1823⟩,⟨(R u116 Z2921 116),(R Z7038 u80 80),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z294,(R (R (R Z4648 u63 63) u109 109) u127 127),Z294,Z294⟩,⟨Z1127,Z5476,Z1127,Z1127⟩,⟨Z2030,Z6180,Z2030,Z2030⟩,⟨Z3328,(R Z7439 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u106 Z473 106),Z4979,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1331,(R Z5602 u102 102),Z1331,Z1331⟩,⟨(R u12 Z2262 12),Z6468,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3551,(R Z7753 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R u7 Z710 7),(R Z5211 u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5720 u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2634 u52 52),Z6756,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4468 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1002 84),(R Z5390 u109 109),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1857,(R (R Z5868 u63 63) u127 127),Z1857,Z1857⟩,⟨(R u121 Z2961 121),Z7160,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4729 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1198,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1198,Z1198⟩,⟨(R Z2078 u102 102),Z6248,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3378,(R Z7518 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z545,(R Z5003 u102 102),Z545,Z545⟩,⟨Z1379,(R Z5629 u109 109),Z1379,Z1379⟩,⟨Z2423,(R Z6548 u28 28),Z2423,Z2423⟩,⟨Z3613,Z7790,Z3613,Z3613⟩⟩,⟨⟨(R u12 Z764 12),Z5245,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u1 Z1663 1),(R (R Z5739 u102 102) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2698 116),Z6794,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4527 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,(R (R Z5420 u93 93) u102 102),Z1023,Z1023⟩,⟨(R (R Z1923 u109 109) u117 117),Z6008,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R Z3069 u127 127),(R Z7248 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4938 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1223,(R (R Z5535 u93 93) u102 102),Z1223,Z1223⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z6316 u80 80),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3443,(R Z7594 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z602,(R Z5033 u109 109),Z602,Z602⟩,⟨(R u84 Z1435 84),(R Z5654 u102 102),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2472,Z6632,Z2472,Z2472⟩,Z3663⟩,⟨⟨(R u65 Z845 65),(R (R Z5288 u109 109) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1728,(R (R (R Z5795 u63 63) u109 109) u127 127),Z1728,Z1728⟩,⟨(R (R Z2740 u54 54) u61 61),Z6848,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4619 u63 63) u127 127),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1088,Z5440,Z1088,Z1088⟩,⟨(R u7 Z1992 7),Z6092,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3301 126),Z7286,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4959,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),(R Z5574 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2235,Z6392,Z2235,Z2235⟩,⟨Z3506,(R Z7714 u108 108),Z3506,Z3506⟩⟩,⟨⟨Z653,(R Z5051 u117 117),Z653,Z653⟩,⟨Z1559,(R (R (R Z5686 u63 63) u109 109) u127 127),Z1559,Z1559⟩,⟨(R u121 Z2542 121),Z6719,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3776⟩,⟨⟨(R Z887 u20 20),(R (R Z5326 u63 63) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1790,(R Z5821 u109 109),Z1790,Z1790⟩,⟨(R (R Z2873 u117 117) u127 127),Z6926,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R Z4313 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4408 u93 93) u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z940 u20 20) u23 23),(R Z5366 u102 102),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z1831,(R Z5853 u117 117),Z1831,Z1831⟩,⟨(R u57 Z2939 57),Z7061,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z298 u102 102),Z4686,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1163 71),(R Z5483 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2044,(R Z6196 u28 28),Z2044,Z2044⟩,⟨Z3339,(R (R Z7448 u28 28) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u106 Z486 106),Z4984,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R Z1339 u122 122),(R (R (R Z5607 u63 63) u102 102) u127 127),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u46 Z2299 46),Z6484,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3568,(R (R Z7759 u28 28) u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z719 7),(R Z5218 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1634,(R (R (R Z5724 u63 63) u102 102) u127 127),Z1634,Z1634⟩,⟨(R u116 Z2642 116),(R Z6760 u108 108),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4482 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R (R Z5396 u63 63) u109 109) u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1873,Z5956,Z1873,Z1873⟩,⟨Z3018,(R Z7199 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z329 71),Z4922,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1205 u20 20) u23 23),(R (R Z5510 u93 93) u102 102),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨(R Z2082 u102 102),Z6264,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z3385,Z7538,Z3385,Z3385⟩⟩,⟨⟨(R u12 Z551 12),(R Z5007 u102 102),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1389,(R Z5634 u117 117),Z1389,Z1389⟩,⟨Z2432,(R Z6568 u28 28),Z2432,Z2432⟩,⟨Z3617,(R Z7823 u108 108),Z3617,Z3617⟩⟩,⟨⟨Z774,(R (R Z5257 u63 63) u127 127),Z774,Z774⟩,⟨(R u65 Z1689 65),(R Z5744 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z6814 u108 108),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,(R (R Z3971 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4539 u102 102) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1046 u23 23),(R Z5425 u93 93),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u46 Z1929 46),Z6028,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7254 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4944 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1228,(R (R Z5551 u93 93) u109 109),Z1228,Z1228⟩,⟨Z2194,(R (R Z6336 u80 80) u108 108),Z2194,Z2194⟩,⟨Z3471,(R Z7623 u108 108),Z3471,Z3471⟩⟩,⟨⟨Z615,(R Z5038 u117 117),Z615,Z615⟩,⟨Z1464,(R (R Z5659 u102 102) u117 117),Z1464,Z1464⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),Z6652,(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,Z3691⟩,⟨⟨(R u65 Z854 65),Z5301,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 Z1752 106),(R Z5803 u117 117),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u126 Z2813 126),(R Z6859 u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4253⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4632 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,Z5451,Z1105,Z1105⟩,⟨(R u7 Z1997 7),(R Z6112 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3305 126),(R (R Z7303 u80 80) u108 108),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4963,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1282 u93 93),(R (R (R Z5580 u63 63) u93 93) u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2239 u108 108),(R Z6412 u28 28),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3522,(R Z7736 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z663,(R (R Z5055 u63 63) u127 127),Z663,Z663⟩,⟨(R (R Z1579 u23 23) u63 63),(R (R Z5692 u63 63) u127 127),(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,⟨Z2560,Z6732,Z2560,Z2560⟩,Z3783⟩,⟨⟨(R u84 Z894 84),(R Z5334 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1799,(R (R Z5828 u109 109) u117 117),Z1799,Z1799⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6961 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4328 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31767 ok31767)
