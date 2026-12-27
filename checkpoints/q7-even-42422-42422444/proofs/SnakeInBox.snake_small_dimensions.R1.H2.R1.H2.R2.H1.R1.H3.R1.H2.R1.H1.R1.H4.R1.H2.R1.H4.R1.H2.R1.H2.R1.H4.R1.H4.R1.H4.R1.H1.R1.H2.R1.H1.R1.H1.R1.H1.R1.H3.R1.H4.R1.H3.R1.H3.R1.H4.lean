import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s27781 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8486313007608072929308) (lf 155653) (lf 155653)) (node (lf 128654404575394) (lf 1053944574500438074) (lf 128654404575394) (lf 128654404575394)) (node (lf 7584096337) (lf 1130500274633703462) (lf 7584096337) (lf 7584096337)) (node (lf 210014103650366) (lf 7674728330355460833316) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 3288473613) (lf 8043618178033072422952) (lf 3288473613) (lf 3288473613)) (node (lf 434197) (lf 9150566961834990714964) (lf 434197) (lf 434197)) (node (lf 136903762043093) (lf 1130534361910591562) (lf 136903762043093) (lf 136903762043093)) (lf 3227961)) (node (node (lf 981886983818403986) (lf 9150422824656682041388) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4362477601) (lf 1130493675550572552) (lf 4362477601) (lf 4362477601)) (node (lf 1603336999258325028) (lf 7969930263337716285448) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 774704900767711243)) (node (node (lf 99517145063587) (lf 8265060178308352278580) (lf 99517145063587) (lf 99517145063587)) (node (lf 565257) (lf 1130496975025029142) (lf 565257) (lf 565257)) (node (lf 7449960551) (lf 7453340371076686266388) (lf 7449960551) (lf 7449960551)) (lf 1035940071326973963))) (node (node (node (lf 2483101701) (lf 8633995046589074866204) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 8043735284817523802176) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 1103492970789290026) (lf 14295916691) (lf 14295916691)) (node (lf 3178765) (lf 7969903258232626429990) (lf 3178765) (lf 3178765))) (node (node (lf 46732801187861) (lf 8265060171711282511912) (lf 46732801187861) (lf 46732801187861)) (node (lf 991285) (lf 1008923970986836054) (lf 991285) (lf 991285)) (node (lf 12765570287405265141786) (lf 8781280757807751200776) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3375445)) (node (node (lf 86321998758028) (lf 9150503889449974857772) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235326147) (lf 1103503963624030216) (lf 15235326147) (lf 15235326147)) (node (lf 9076870067985174806694) (lf 7969687071156861091852) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 981879282806915079)) (node (node (lf 126455112851618) (lf 8486466143189543338036) (lf 126455112851618) (lf 126455112851618)) (node (lf 120410282221763) (lf 1130491477735243802) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507192107185) (lf 7969849206241004863510) (lf 132507192107185) (lf 132507192107185)) (lf 119853479051275))) (node (node (node (lf 73735) (lf 9150566931048665137180) (lf 73735) (lf 73735)) (node (lf 4228243499) (lf 8486511185782886891584) (lf 4228243499) (lf 4228243499)) (node (lf 1098997070630109332) (lf 1103489673596534846) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3211543) (lf 7305793463174249873470) (lf 3211543) (lf 3211543))) (node (node (lf 1252047976952643590) (lf 981877084455125032) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 105015911276699) (lf 1117012562409193562) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025195735) (lf 8781370829800298774536) (lf 123710025195735) (lf 123710025195735)) (lf 3375457)) (node (node (lf 1297089471455658000) (lf 1008900881242652716) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 117111747289283) (lf 1103490769752735756) (lf 117111747289283) (lf 117111747289283)) (node (lf 991345) (lf 7969759128750899150860) (lf 991345) (lf 991345)) (lf 1053941275965161483)) (node (node (lf 3288670245) (lf 1053941275965554740) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082885) (lf 1130496975696117792) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023651) (lf 7969759136447480545306) (lf 2023651) (lf 2023651)) (lf 1080990361923141643))) (node (node (node (lf 81000833945388945089052676) (lf 8043555127638289121320) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131953275011240) (lf 8043744298613848326220) (lf 131953275011240) (lf 131953275011240)) (node (lf 122609976533143) (lf 1130522266879852612) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227941) (lf 8191246189211708604484) (lf 3227941) (lf 3227941))) (node (node (lf 118757994446984) (lf 9150666016837537234984) (lf 118757994446984) (lf 118757994446984)) (node (lf 1564735) (lf 1080990361923141732) (lf 1564735) (lf 1564735)) (node (lf 123709622460577) (lf 7453340364479616499720) (lf 123709622460577) (lf 123709622460577)) (lf 3391859)) (node (node (lf 11208532131) (lf 8264979113515059462196) (lf 11208532131) (lf 11208532131)) (node (lf 126458200121538) (lf 1130507970007253012) (lf 126458200121538) (lf 126458200121538)) (node (lf 9224444022773874507946) (lf 8781541968785162420236) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 918839882200645643)) (node (node (lf 96768365985928) (lf 8855301948771138011194) (lf 96768365985928) (lf 96768365985928)) (node (lf 6376005711) (lf 1130494776941264932) (lf 6376005711) (lf 6376005711)) (node (lf 136356019618006) (lf 7969849211738563002400) (lf 136356019618006) (lf 136356019618006)) (lf 7084324429206577840156)))) (node (node (node (node (lf 548899) (lf 7084387479601361141788) (lf 548899) (lf 548899)) (node (lf 1417261) (lf 8855473085556978401338) (lf 1417261) (lf 1417261)) (node (lf 15034097868) (lf 1130511269750145062) (lf 15034097868) (lf 15034097868)) (node (lf 3219847) (lf 7453250308979743342630) (lf 3219847) (lf 3219847))) (node (node (lf 5435957257) (lf 8855274917277769089064) (lf 5435957257) (lf 5435957257)) (node (lf 134152566751396) (lf 9150593983432754987092) (lf 134152566751396) (lf 134152566751396)) (node (lf 16711885015) (lf 1130534362313244752) (lf 16711885015) (lf 16711885015)) (lf 3457347)) (node (node (lf 2214830107) (lf 8043645201829859950636) (lf 2214830107) (lf 2214830107)) (node (lf 12953567408) (lf 1130500272620437512) (lf 12953567408) (lf 12953567408)) (node (lf 6912794663) (lf 6272568601973985820684) (lf 6912794663) (lf 6912794663)) (lf 1053928081825431563)) (node (node (lf 99517145063557) (lf 9150503893848021368884) (lf 99517145063557) (lf 99517145063557)) (node (lf 729097) (lf 1130507970141470742) (lf 729097) (lf 729097)) (node (lf 132507192090855) (lf 7453178242589612261398) (lf 132507192090855) (lf 132507192090855)) (lf 981901273039798283))) (node (node (node (lf 2483200005) (lf 954848889621086236) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577741) (lf 8634031095177303195712) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569923) (lf 1130534359763107882) (lf 14698569923) (lf 14698569923)) (node (lf 3293453) (lf 7231979454286396899370) (lf 3293453) (lf 3293453))) (node (node (lf 12147925139) (lf 8043735271623384268840) (lf 12147925139) (lf 12147925139)) (node (lf 4362510377) (lf 1080981565830103126) (lf 4362510377) (lf 4362510377)) (node (lf 1126021967331803290) (lf 7674521149379438624776) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3490133)) (node (node (lf 1564833) (lf 8043744281021662281772) (lf 1564833) (lf 1564833)) (node (lf 14161633475) (lf 1130484879725854732) (lf 14161633475) (lf 14161633475)) (node (lf 6913040425) (lf 7305631306099873546252) (lf 6913040425) (lf 6913040425)) (lf 1035922479140667403)) (node (node (lf 26940786663461) (lf 8265123228703135580212) (lf 26940786663461) (lf 26940786663461)) (node (lf 128656552321218) (lf 1130500273828397082) (lf 128656552321218) (lf 128656552321218)) (node (lf 132507124990128) (lf 7453376400973216923670) (lf 132507124990128) (lf 132507124990128)) (lf 1080983764853276683))) (node (node (node (lf 1122313) (lf 9150593952646429409308) (lf 1122313) (lf 1122313)) (node (lf 7449600047) (lf 1053947873035321408) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721031) (lf 1130514569895690302) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162395) (lf 8781532989073698357310) (lf 3162395) (lf 3162395))) (node (node (lf 14563860629) (lf 8486511172588747358248) (lf 14563860629) (lf 14563860629)) (node (lf 1126004372998013082) (lf 9150639022727563657306) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1843297) (lf 7674584199774221926408) (lf 1843297) (lf 1843297)) (lf 3514795)) (node (node (lf 12953329821) (lf 1035922479141126188) (lf 12953329821) (lf 12953329821)) (node (lf 116561454579844) (lf 1103500665357533196) (lf 116561454579844) (lf 116561454579844)) (node (lf 1925227) (lf 7231979437793722482700) (lf 1925227) (lf 1925227)) (lf 864793387331960839)) (node (node (lf 3288670217) (lf 8855473082258443518004) (lf 3288670217) (lf 3288670217)) (node (lf 130305886871693) (lf 1130507970812559392) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056403) (lf 7674701303260138422298) (lf 2056403) (lf 2056403)) (lf 1117024657037197323))) (node (node (node (lf 112711552966797) (lf 7084360464600666636328) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466419) (lf 8486484170782192386124) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 1130534361507938372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227943) (lf 8191291225207982391364) (lf 3227943) (lf 3227943))) (node (node (lf 50031738724379) (lf 7896017206044386557996) (lf 50031738724379) (lf 50031738724379)) (node (lf 532543) (lf 1117024657037197412) (lf 532543) (lf 532543)) (node (lf 1013431976446263456) (lf 7453367386077380771848) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3252619)) (node (node (lf 12013854883) (lf 7527136372163099492404) (lf 12013854883) (lf 12013854883)) (node (lf 4765294601) (lf 1103496267847827476) (lf 4765294601) (lf 4765294601)) (node (lf 16175177933) (lf 8781559983183671934988) (lf 16175177933) (lf 16175177933)) (lf 1008911876090232843)) (node (node (lf 58827831877675) (lf 9150503897146556252218) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 1130507971080994852) (lf 7449731147) (lf 7449731147)) (node (lf 136905708437720) (lf 7969876233336327274528) (lf 136905708437720) (lf 136905708437720)) (lf 774704904525938716)))) (node (node (node (node (lf 1597573) (lf 8633913981795782049820) (lf 1597573) (lf 1597573)) (node (lf 3020251173) (lf 9150666026733141884986) (lf 3020251173) (lf 3020251173)) (node (lf 1728595) (lf 1130517866820010022) (lf 1728595) (lf 1728595)) (node (lf 3285391) (lf 7453340380972290916390) (lf 3285391) (lf 3285391))) (node (node (lf 1204243) (lf 7896071247040891846696) (lf 1204243) (lf 1204243)) (node (lf 516135) (lf 1117009263874310228) (lf 516135) (lf 516135)) (node (lf 16711950553) (lf 1103512765488545886) (lf 16711950553) (lf 16711950553)) (lf 3162443)) (node (node (lf 2214830101) (lf 8633941012189639344172) (lf 2214830101) (lf 2214830101)) (node (lf 1597507) (lf 1130511267736879112) (lf 1597507) (lf 1597507)) (node (lf 135805726941383) (lf 8191029985643268849676) (lf 135805726941383) (lf 135805726941383)) (lf 864783491727163403)) (node (node (lf 774711505958748292) (lf 954862083760619572) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 58829040083011) (lf 1130512368188047382) (lf 58829040083011) (lf 58829040083011)) (node (lf 16108085482) (lf 7231862349700968775702) (lf 16108085482) (lf 16108085482)) (lf 1117009263874179083))) (node (node (node (lf 11074084997) (lf 8486466129995403804700) (lf 11074084997) (lf 11074084997)) (node (lf 1062946280693907596) (lf 8486466149786613104704) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48933972254741) (lf 1103490772168654896) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260687) (lf 7969876238833885413418) (lf 3260687) (lf 3260687))) (node (node (lf 14295474325) (lf 8855392010868080934952) (lf 14295474325) (lf 14295474325)) (node (lf 1405189058732654632) (lf 9150666042126304673878) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 53332690034767) (lf 7453178234893030866952) (lf 53332690034767) (lf 53332690034767)) (lf 3359067)) (node (node (lf 1826971) (lf 8855401020266358947884) (lf 1826971) (lf 1826971)) (node (lf 6778560579) (lf 1103469879031496716) (lf 6778560579) (lf 6778560579)) (node (lf 8121016361) (lf 7453223273088327909388) (lf 8121016361) (lf 8121016361)) (lf 837768490630152203)) (node (node (lf 3288670247) (lf 8855419039062914973748) (lf 3288670247) (lf 3288670247)) (node (lf 44535388921925) (lf 1103492969715548186) (lf 44535388921925) (lf 44535388921925)) (node (lf 679987) (lf 6272613645666841002010) (lf 679987) (lf 679987)) (lf 1053965465221333003))) (node (node (node (lf 11275411588) (lf 8634112140179386712092) (lf 11275411588) (lf 11275411588)) (node (lf 91882494582086001678942224) (lf 8855473088855513284672) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12617996333166656897094) (lf 1130525565012131902) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 3293467) (lf 7674755366246876266558) (lf 3293467) (lf 3293467))) (node (node (lf 10805747849) (lf 1035920280117870632) (lf 10805747849) (lf 10805747849)) (node (lf 483373) (lf 1080987063388242016) (lf 483373) (lf 483373)) (node (lf 53332287299617) (lf 7453232278088559411208) (lf 53332287299617) (lf 53332287299617)) (lf 3359083)) (node (node (lf 12953329821) (lf 8634112148975479734316) (lf 12953329821) (lf 12953329821)) (node (lf 6912860231) (lf 1130534357749841932) (lf 6912860231) (lf 6912860231)) (node (lf 1630363545428901930) (lf 8191210129628363997196) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 963872580610506763)) (node (node (lf 97318121824421) (lf 9150666023434607001652) (lf 97318121824421) (lf 97318121824421)) (node (lf 130305886822541) (lf 1103492970118201376) (lf 130305886822541) (lf 130305886822541)) (node (lf 1728691) (lf 7674755346455666966554) (lf 1728691) (lf 1728691)) (lf 8043537106642709839900))) (node (node (node (lf 112161730035853) (lf 8043591156435308150824) (lf 112161730035853) (lf 112161730035853)) (node (lf 12550840499) (lf 1035940071327170636) (lf 12550840499) (lf 12550840499)) (node (lf 66526426882133) (lf 1103500669249847366) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244331) (lf 8191291226307494019142) (lf 3244331) (lf 3244331))) (node (node (lf 10404369013426366930954) (lf 8486313016404165951532) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12886466746) (lf 1130480481410842632) (lf 12886466746) (lf 12886466746)) (node (lf 7181492323) (lf 7453376393276635529224) (lf 7181492323) (lf 7181492323)) (lf 3416479)) (node (node (lf 1351717) (lf 8265006135112823734324) (lf 1351717) (lf 1351717)) (node (lf 729159) (lf 1130534358286712852) (lf 729159) (lf 729159)) (node (lf 1957999) (lf 7231844334202947633172) (lf 1957999) (lf 1957999)) (lf 1053947873035026443)) (node (node (lf 90068884532267570048622602) (lf 8265123232001670463546) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1712209) (lf 1130512369127571492) (lf 1712209) (lf 1712209)) (node (lf 2056379) (lf 7010510435711887654948) (lf 2056379) (lf 2056379)) (lf 6862999529118679597084)))) (node (node (node (node (lf 106663500726404) (lf 8043645193033766928412) (lf 106663500726404) (lf 106663500726404)) (node (lf 3020201997) (lf 918839883811356736) (lf 3020201997) (lf 3020201997)) (node (lf 6107586627) (lf 1130534359494672422) (lf 6107586627) (lf 6107586627)) (node (lf 3211529) (lf 7453367402570055188518) (lf 3211529) (lf 3211529))) (node (node (lf 10134659219) (lf 8486367057400671240232) (lf 10134659219) (lf 10134659219)) (node (lf 4228276247) (lf 981902373222563926) (lf 4228276247) (lf 4228276247)) (node (lf 1558297154224275530) (lf 6272523563778688778248) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3440973)) (node (node (lf 88521223348365) (lf 8265060173910305767468) (lf 88521223348365) (lf 88521223348365)) (node (lf 97322144410151951708749891) (lf 1130514566271811592) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1108016365720846502) (lf 7231817308207136849932) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 864785690750451723)) (node (node (lf 2751782947) (lf 9150539922645040398388) (lf 2751782947) (lf 2751782947)) (node (lf 99739700883462732043010058) (lf 1103500666028621846) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211025) (lf 8191102048734865047574) (lf 7584211025) (lf 7584211025)) (lf 1035945568885194763))) (node (node (node (lf 13221601413) (lf 981870487385358364) (lf 13221601413) (lf 13221601413)) (node (lf 3288719399) (lf 981890278594658368) (lf 3288719399) (lf 3288719399)) (node (lf 1531270608053633044) (lf 1103500667773452336) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227925) (lf 7969849220534656024624) (lf 3227925) (lf 3227925))) (node (node (lf 117110136348821) (lf 8486466136592473571368) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638576050203) (lf 9150593986731289870426) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338127) (lf 7231844327605877866504) (lf 6510338127) (lf 6510338127)) (lf 3490139)) (node (node (lf 999903581619568790) (lf 8486484153190006341676) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 6778626117) (lf 1130496974353940492) (lf 6778626117) (lf 6778626117)) (node (lf 7584129065) (lf 7010528436916257636364) (lf 7584129065) (lf 7584129065)) (lf 963869282075574283)) (node (node (lf 335911) (lf 8634085131775761973300) (lf 335911) (lf 335911)) (node (lf 12248998395249496195084) (lf 1130534358689366042) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2007267) (lf 7453232287984164061210) (lf 2007267) (lf 2007267)) (lf 128649974808587))) (node (node (node (lf 614411) (lf 9150638988642703196188) (lf 614411) (lf 614411)) (node (lf 132503030833321) (lf 9150666030031676768320) (lf 132503030833321) (lf 132503030833321)) (node (lf 122610110881943) (lf 1103492972534120516) (lf 122610110881943) (lf 122610110881943)) (node (lf 3277089) (lf 7969930293024530235454) (lf 3277089) (lf 3277089))) (node (node (lf 87970997764232) (lf 8855473075661373751336) (lf 87970997764232) (lf 87970997764232)) (node (lf 532509) (lf 8855491120846208843872) (lf 532509) (lf 532509)) (node (lf 1585320401054597152) (lf 7453250292487068925960) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3506539)) (node (node (lf 1335331) (lf 9150638997438796218412) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 1130491477332590612) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407411765419) (lf 8191237151226128269324) (lf 131407411765419) (lf 131407411765419)) (lf 1035930175722176523)) (node (node (lf 792726454291169416) (lf 8265006138411358617658) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1062962225558880396) (lf 1103500666699710496) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007221) (lf 7453250305681208459296) (lf 2007221) (lf 2007221)) (lf 8855193845887406506012))) (node (node (node (lf 647215) (lf 8633886966795087544360) (lf 647215) (lf 647215)) (node (lf 12550824083) (lf 9150666036628746534988) (lf 12550824083) (lf 12550824083)) (node (lf 6510288981) (lf 1130517869235929162) (lf 6510288981) (lf 6510288981)) (lf 3211569)) (node (node (lf 14698127515) (lf 7084387488397454164012) (lf 14698127515) (lf 14698127515)) (node (lf 4362592305) (lf 1130488177992351752) (lf 4362592305) (lf 4362592305)) (node (lf 15504007331) (lf 8781541966586139164680) (lf 15504007331) (lf 15504007331)) (lf 3441023)) (node (node (lf 55528894341157) (lf 8855301945472603127860) (lf 55528894341157) (lf 55528894341157)) (node (lf 663621) (lf 1103472078725873686) (lf 663621) (lf 663621)) (node (lf 62129856929839) (lf 8191075026037589147668) (lf 62129856929839) (lf 62129856929839)) (lf 1116998268757737483)) (node (node (lf 129204227498147) (lf 8486511182484352008250) (lf 129204227498147) (lf 129204227498147)) (node (lf 62128917192783) (lf 1103503965503078436) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449862207) (lf 7231979450987862016036) (lf 7449862207) (lf 7449862207)) (lf 7896017197248293535772))))) (node (node (node (node (node (lf 286725) (lf 8633886960198017777692) (lf 286725) (lf 286725)) (node (lf 128655344107691) (lf 1080966172667314234) (lf 128655344107691) (lf 128655344107691)) (node (lf 101553901350691461298487312) (lf 1103486373450989606) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3162371) (lf 7453376408669798318116) (lf 3162371) (lf 3162371))) (node (node (lf 5435957261) (lf 8264979106917989695528) (lf 5435957261) (lf 5435957261)) (node (lf 3557072917) (lf 1008922871475208276) (lf 3557072917) (lf 3557072917)) (node (lf 14564384981) (lf 1103500669920936016) (lf 14564384981) (lf 14564384981)) (lf 3277113)) (node (node (lf 1286173) (lf 7527136367765052981292) (lf 1286173) (lf 1286173)) (node (lf 4362477601) (lf 1130494775062216712) (lf 4362477601) (lf 4362477601)) (node (lf 1892455) (lf 8191291192222633558024) (lf 1892455) (lf 1892455)) (lf 810733698323546123)) (node (node (lf 99517413499043) (lf 918833286741590068) (lf 99517413499043) (lf 99517413499043)) (node (lf 729169) (lf 1103478675795738646) (lf 729169) (lf 729169)) (node (lf 61030076833871) (lf 7453367392674450538516) (lf 61030076833871) (lf 61030076833871)) (lf 1053954470104891403))) (node (node (node (lf 4630585349) (lf 7896161312436369653788) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125925) (lf 8265096213702441074752) (lf 130303739125925) (lf 130303739125925)) (node (lf 14698602707) (lf 1130514568553513002) (lf 14698602707) (lf 14698602707)) (node (lf 3195149) (lf 8191264187117543702566) (lf 3195149) (lf 3195149))) (node (node (lf 46732801122309) (lf 918826689671823400) (lf 46732801122309) (lf 46732801122309)) (node (lf 532521) (lf 8855446079352376918102) (lf 532521) (lf 532521)) (node (lf 122610245001371) (lf 7453151213295266594824) (lf 122610245001371) (lf 122610245001371)) (lf 3391829)) (node (node (lf 87971467526284) (lf 8043735273822407524396) (lf 87971467526284) (lf 87971467526284)) (node (lf 13624729795) (lf 1130525561388253192) (lf 13624729795) (lf 13624729795)) (node (lf 7584145509) (lf 8191048000041778364428) (lf 7584145509) (lf 7584145509)) (lf 981879282806915083)) (node (node (lf 15436415143) (lf 8634040095779488186420) (lf 15436415143) (lf 15436415143)) (node (lf 129206375243971) (lf 1130493676758532122) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507191877809) (lf 8191210135125922136086) (lf 132507191877809) (lf 132507191877809)) (lf 1035947767908483083))) (node (node (node (lf 188423) (lf 1008892085149630492) (lf 188423) (lf 188423)) (node (lf 7449468971) (lf 8634085138372831739968) (lf 7449468971) (lf 7449468971)) (node (lf 1098995421161226388) (lf 1130511271360757822) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227927) (lf 7453367415764194721854) (lf 3227927) (lf 3227927))) (node (node (lf 1761431) (lf 8486484150990983086120) (lf 1761431) (lf 1761431)) (node (lf 105015911211163) (lf 8634112174264247173210) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321435) (lf 6125057697579801018376) (lf 15101321435) (lf 15101321435)) (lf 3408225)) (node (node (lf 10625756967207516209168) (lf 8634085127377715462188) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 116561924366530) (lf 1130512367516958732) (lf 116561924366530) (lf 116561924366530)) (node (lf 8121098281) (lf 8191120057635816423436) (lf 8121098281) (lf 8121098281)) (lf 1080962874132037643)) (node (node (lf 2751766537) (lf 1080962874132430900) (lf 2751766537) (lf 2751766537)) (node (lf 114912724082829) (lf 1103478676466827296) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023635) (lf 8191120065332397817882) (lf 2023635) (lf 2023635)) (lf 1117019159478976523))) (node (node (node (lf 81000834017446539126980612) (lf 8264916056523206393896) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131954281685164) (lf 9150548943038434689100) (lf 131954281685164) (lf 131954281685164)) (node (lf 9076798002144061571270) (lf 1103503967650562116) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3309861) (lf 7674755369545411149892) (lf 3309861) (lf 3309861))) (node (node (lf 118757994430600) (lf 6862999537914772619308) (lf 118757994430600) (lf 118757994430600)) (node (lf 4362592315) (lf 1117019159478976612) (lf 4362592315) (lf 4362592315)) (node (lf 123709958062288) (lf 7674701293364533772296) (lf 123709958062288) (lf 123709958062288)) (lf 3424627)) (node (node (lf 11476967587) (lf 837768493448773684) (lf 11476967587) (lf 11476967587)) (node (lf 5436399685) (lf 1103489670777962516) (lf 5436399685) (lf 5436399685)) (node (lf 16175177963) (lf 7674755338759085572108) (lf 16175177963) (lf 16175177963)) (lf 954868679756480523)) (node (node (lf 1400875) (lf 9150449853951027707962) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 1130496975964553252) (lf 7449747535) (lf 7449747535)) (node (lf 2039929) (lf 8191210140623480274976) (lf 2039929) (lf 2039929)) (lf 7822194192156302082076)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7527109337371195686940) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 9150620990736868098106) (lf 26941055131685) (lf 26941055131685)) (node (lf 16107839692) (lf 1130512369261789222) (lf 16107839692) (lf 16107839692)) (node (lf 3227907) (lf 7453277330577507614758) (lf 3227907) (lf 3227907))) (node (node (lf 3288604689) (lf 9150422822457658785832) (lf 3288604689) (lf 3288604689)) (node (lf 134152566751380) (lf 1035944469373681748) (lf 134152566751380) (lf 134152566751380)) (node (lf 136904298930389) (lf 1103503968992739416) (lf 136904298930389) (lf 136904298930389)) (lf 3162439)) (node (node (lf 15944730714125) (lf 8265006130714777223212) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953567392) (lf 1103486371437723656) (lf 12953567392) (lf 12953567392)) (node (lf 61029808136231) (lf 7010438364923710062604) (lf 61029808136231) (lf 61029808136231)) (lf 1080949679992307723)) (node (node (lf 99517413499013) (lf 7896161325630509187124) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 1103489670912180246) (lf 1663051) (lf 1663051)) (node (lf 131957436268774) (lf 7453205264187376533526) (lf 131957436268774) (lf 131957436268774)) (lf 116554944118795))) (node (node (node (lf 4630814725) (lf 8486457122796149047324) (lf 4630814725) (lf 4630814725)) (node (lf 130303739076749) (lf 9150539929242110165056) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569875) (lf 1103486374122078256) (lf 14698569875) (lf 14698569875)) (node (lf 3162383) (lf 7453340383171314171946) (lf 3162383) (lf 3162383))) (node (node (lf 99516339626131) (lf 8265096200508301541416) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120705077) (lf 8855473100950141190230) (lf 8120705077) (lf 8120705077)) (node (lf 1126020317460381850) (lf 6272586614173472079880) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3359063)) (node (node (lf 1826977) (lf 8265105209906579554348) (lf 1826977) (lf 1826977)) (node (lf 15235375299) (lf 1130485979237498892) (lf 15235375299) (lf 15235375299)) (node (lf 8121098343) (lf 7453205258689818394636) (lf 8121098343) (lf 8121098343)) (lf 1053936877918584843)) (node (node (lf 2751782949) (lf 981883681524891700) (lf 2751782949) (lf 2751782949)) (node (lf 128657491853515) (lf 1130507970409906202) (lf 128657491853515) (lf 128657491853515)) (node (lf 1085498367919390896) (lf 7674755344256643710998) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 1117012562409111563))) (node (node (node (lf 2751537157) (lf 1053928081826021404) (lf 2751537157) (lf 2751537157)) (node (lf 1450033) (lf 1080969471202197568) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 1130517868430622782) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195163) (lf 7453376422963449479230) (lf 3195163) (lf 3195163))) (node (node (lf 10805764233) (lf 8634085125178692206632) (lf 10805764233) (lf 10805764233)) (node (lf 1126002723126591642) (lf 9150666044325327929434) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332690018385) (lf 6272640657369000624136) (lf 53332690018385) (lf 53332690018385)) (lf 3391845)) (node (node (lf 15100813469) (lf 1053936877919043628) (lf 15100813469) (lf 15100813469)) (node (lf 954875284410613892) (lf 1130522263121756172) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61030076604459) (lf 7305766414088694906892) (lf 61030076604459) (lf 61030076604459)) (lf 864793387331960843)) (node (node (lf 401449) (lf 9150620987438333214772) (lf 401449) (lf 401449)) (node (lf 130306155323589) (lf 1103489671583268896) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056371) (lf 7969849208440028119066) (lf 2056371) (lf 2056371)) (lf 6641584557038233780252))) (node (node (node (lf 94568470126724) (lf 7527082322370501181480) (lf 94568470126724) (lf 94568470126724)) (node (lf 434227) (lf 8855419052257054507084) (lf 434227) (lf 434227)) (node (lf 1777753) (lf 1130514570432561222) (lf 1777753) (lf 1777753)) (node (lf 3309863) (lf 8191327254005001420868) (lf 3309863) (lf 3309863))) (node (node (lf 50031738707987) (lf 8043591158634331406380) (lf 50031738707987) (lf 50031738707987)) (node (lf 516155) (lf 9150666050922397696102) (lf 516155) (lf 516155)) (node (lf 123709555343520) (lf 7674728314962298044424) (lf 123709555343520) (lf 123709555343520)) (lf 3449251)) (node (node (lf 15235080355) (lf 7822284277342989189172) (lf 15235080355) (lf 15235080355)) (node (lf 5973352519) (lf 1103500665894404116) (lf 5973352519) (lf 5973352519)) (node (lf 16175177901) (lf 7969930265536739541004) (lf 16175177901) (lf 16175177901)) (lf 105559827677195)) (node (node (lf 58827831894059) (lf 9150539925943575281722) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989319) (lf 1103489671851704356) (lf 6375989319) (lf 6375989319)) (node (lf 16712106200) (lf 8191237162221244547104) (lf 16712106200) (lf 16712106200)) (lf 8486276978811053899804)))) (node (node (node (node (lf 1335443) (lf 9150422815860589019164) (lf 1335443) (lf 1335443)) (node (lf 24741897609229) (lf 7822338327135587500096) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 1103500667102363686) (lf 5839167571) (lf 5839167571)) (node (lf 3293443) (lf 7969849215037097885734) (lf 3293443) (lf 3293443))) (node (node (lf 1543675923) (lf 8043645199630836695080) (lf 1543675923) (lf 1543675923)) (node (lf 516119) (lf 8855491114249139077204) (lf 516119) (lf 516119)) (node (lf 1117015867454570708) (lf 1130534363252768862) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3195211)) (node (node (lf 88521223397525) (lf 8855301941074556616748) (lf 88521223397525) (lf 88521223397525)) (node (lf 4765294659) (lf 1103490769484300296) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 8781325796003048243212) (lf 131407143297191) (lf 131407143297191)) (lf 1053934678895296523)) (node (node (lf 810740302977712260) (lf 8486457135990288580660) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 58829979623499) (lf 1103492969447112726) (lf 58829979623499) (lf 58829979623499)) (node (lf 16108085478) (lf 7453223278585886048278) (lf 16108085478) (lf 16108085478)) (lf 981902372551442443))) (node (node (node (lf 13221568645) (lf 8855401011470265925660) (lf 13221568645) (lf 13221568645)) (node (lf 1062944631225090188) (lf 8634040102376557953088) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1531272257522516036) (lf 1130512369932877872) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293455) (lf 7674755355251759988778) (lf 3293455) (lf 3293455))) (node (node (lf 12147925125) (lf 9150539916047970631720) (lf 12147925125) (lf 12147925125)) (node (lf 1531963) (lf 1008926170010091610) (lf 1531963) (lf 1531963)) (node (lf 6510338139) (lf 7674539163777948139528) (lf 6510338139) (lf 6510338139)) (lf 3391835)) (node (node (lf 1564823) (lf 9150548925446248644652) (lf 1564823) (lf 1564823)) (node (lf 46734412128323) (lf 1130491476795719692) (lf 46734412128323) (lf 46734412128323)) (node (lf 843817) (lf 7969732107153134878732) (lf 843817) (lf 843817)) (lf 864790088797028363)) (node (node (lf 26940786663433) (lf 9150566944242804670516) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921869) (lf 1130514567479771162) (lf 44535388921869) (lf 44535388921869)) (node (lf 203416228479026) (lf 7453205266386399789082) (lf 203416228479026) (lf 203416228479026)) (lf 1080987063388209163))) (node (node (node (lf 106507) (lf 8855473069064303984668) (lf 106507) (lf 106507)) (node (lf 91882494649641645491191824) (lf 9150620994035402981440) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12617996333166656897046) (lf 1130534361105285182) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3178785) (lf 7969903271426765963326) (lf 3178785) (lf 3178785))) (node (node (lf 14563942549) (lf 1053934678895788072) (lf 14563942549) (lf 14563942549)) (node (lf 483357) (lf 1117015860944076896) (lf 483357) (lf 483357)) (node (lf 1585320401457315920) (lf 7674593206973476683784) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391851)) (node (node (lf 15100813469) (lf 8855473077860397006892) (lf 15100813469) (lf 15100813469)) (node (lf 6912925767) (lf 1130485979774369812) (lf 6912925767) (lf 6912925767)) (node (lf 1630361895557480490) (lf 7453367388276404027404) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 981886979388424203)) (node (node (lf 92919941079177) (lf 7527136375461634375738) (lf 92919941079177) (lf 92919941079177)) (node (lf 1062963875027697860) (lf 1130514567882424352) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9224480056518695862450) (lf 7969903251635556663322) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 8264898035527627112476))) (node (node (node (lf 139275) (lf 8264952085320225423400) (lf 139275) (lf 139275)) (node (lf 12148170915) (lf 1117004865827799116) (lf 12148170915) (lf 12148170915)) (node (lf 6510288983) (lf 1103503967784779846) (lf 6510288983) (lf 6510288983)) (node (lf 3260715) (lf 8781587036667273412678) (lf 3260715) (lf 3260715))) (node (node (lf 10404369013426299748362) (lf 8633886968994110799916) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1581121) (lf 1103463281693196296) (lf 1581121) (lf 1581121)) (node (lf 6913024067) (lf 7674737322161552801800) (lf 6913024067) (lf 6913024067)) (lf 3359103)) (node (node (lf 29140078370853) (lf 864790091213045812) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973270537) (lf 1130488178931875862) (lf 5973270537) (lf 5973270537)) (node (lf 62129856929895) (lf 7305631310497920057364) (lf 62129856929895) (lf 62129856929895)) (lf 1080969471201902599)) (node (node (lf 90068884532266470469812234) (lf 8634058113476532584506) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 53331750412365) (lf 1130514568150859812) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056429) (lf 7231871364596804927524) (lf 2056429) (lf 2056429)) (lf 7084360458003596869660)))) (node (node (node (node (lf 1089541) (lf 8265006121918684200988) (lf 1089541) (lf 1089541)) (node (lf 97318390292645) (lf 8633995066380284166208) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430150867) (lf 1130500274902138922) (lf 14430150867) (lf 14430150867)) (node (lf 3227913) (lf 7969876236634862157862) (lf 3227913) (lf 3227913))) (node (node (lf 10403094675) (lf 8855301938875533361192) (lf 10403094675) (lf 10403094675)) (node (lf 4228177943) (lf 8634058128869695373398) (lf 4228177943) (lf 4228177943)) (node (lf 1558297154224275482) (lf 7231754255613330292744) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3457357)) (node (node (lf 720662262378037388) (lf 918828888695078956) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13356277955) (lf 1103496267042521096) (lf 13356277955) (lf 13356277955)) (node (lf 1071983720075411622) (lf 7305604284502109274124) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 918828887084204043)) (node (node (lf 88859811084653856798556166) (lf 8043744285419708792884) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291179273090748661770) (lf 1130525562327777302) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584210993) (lf 7453250300183650320406) (lf 7584210993) (lf 7584210993)) (lf 1053959967663112203))) (node (node (node (lf 11074183301) (lf 8486484144393913319452) (lf 11074183301) (lf 11074183301)) (node (lf 4228259887) (lf 8855419045659984740416) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522401300) (lf 1103503966308384816) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3277077) (lf 8191264192615101841456) (lf 3277077) (lf 3277077))) (node (node (lf 7822230220957683957892) (lf 8855401018067335692328) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 32439015923739) (lf 1035947767908565082) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909938767) (lf 7305631303900850290696) (lf 52232909938767) (lf 52232909938767)) (lf 3277151)) (node (node (lf 1318945) (lf 8634058105779951190060) (lf 1318945) (lf 1318945)) (node (lf 6778691653) (lf 1130500272888872972) (lf 6778691653) (lf 6778691653)) (node (lf 991333) (lf 7231889365801174908940) (lf 991333) (lf 991333)) (lf 981883680853491723)) (node (node (lf 2751782921) (lf 8855446060660679245876) (lf 2751782921) (lf 2751782921)) (node (lf 1495239061920104460) (lf 1103472079396962336) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2007251) (lf 7231889373497756303386) (lf 2007251) (lf 2007251)) (lf 131948912345099))) (node (node (node (lf 1155085) (lf 9150666010240467468316) (lf 1155085) (lf 1155085)) (node (lf 132504104607917) (lf 8043735291414593568844) (lf 132504104607917) (lf 132504104607917)) (node (lf 135804250415303) (lf 1130514570298343492) (lf 135804250415303) (lf 135804250415303)) (node (lf 3293473) (lf 8191327250706466537534) (lf 3293473) (lf 3293473))) (node (node (lf 972865490509791368) (lf 9150620980841263448104) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 434221) (lf 9150639026026098540640) (lf 434221) (lf 434221)) (node (lf 123710025179345) (lf 7674611221371986198536) (lf 123710025179345) (lf 123710025179345)) (lf 3285391)) (node (node (lf 2617548835) (lf 9150666019036560490540) (lf 2617548835) (lf 2617548835)) (node (lf 14362927298) (lf 1130494775867523092) (lf 14362927298) (lf 14362927298)) (node (lf 9224444023324234498250) (lf 7453376395475658784780) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 1053944574500093963)) (node (node (lf 96768366002340) (lf 864793389747929146) (lf 96768366002340) (lf 96768366002340)) (node (lf 1062963875027648652) (lf 1130525562998865952) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16712130791) (lf 7969786161343779700768) (lf 16712130791) (lf 16712130791)) (lf 9150341751067296202780))) (node (node (node (lf 9961593105863934033926) (lf 8855247895680004816936) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 1482805) (lf 8043744303011894837332) (lf 1482805) (lf 1482805)) (node (lf 66526963769429) (lf 1130522267282505802) (lf 66526963769429) (lf 66526963769429)) (lf 3244337)) (node (node (lf 120407060603027) (lf 8043618180232095678508) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362592289) (lf 1103469878763061256) (lf 4362592289) (lf 4362592289)) (node (lf 15772442819) (lf 7674755336560062316552) (lf 15772442819) (lf 15772442819)) (lf 3473791)) (node (node (lf 88253503491431971867082756) (lf 9150449850652492824628) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436383241) (lf 1130493676490096662) (lf 5436383241) (lf 5436383241)) (node (lf 7584211047) (lf 7453223277486374420500) (lf 7584211047) (lf 7584211047)) (lf 981896874993221643)) (node (node (lf 129205167038635) (lf 8634085135074296856634) (lf 129205167038635) (lf 129205167038635)) (node (lf 6510223437) (lf 1130525563267301412) (lf 6510223437) (lf 6510223437)) (node (lf 25636487262) (lf 7453340379872779288612) (lf 25636487262) (lf 25636487262)) (lf 8043591149838238384156))))) (node (node (node (node (node (lf 286739) (lf 8855247889082935050268) (lf 286739) (lf 286739)) (node (lf 1053944578930204834) (lf 1116994970223149114) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 132506252353741) (lf 1130507971215212582) (lf 132506252353741) (lf 132506252353741)) (node (lf 3187075) (lf 7969903257133114802212) (lf 3187075) (lf 3187075))) (node (node (lf 2214731785) (lf 837761896379007016) (lf 2214731785) (lf 2214731785)) (node (lf 3557072917) (lf 8486511196778003169364) (lf 3557072917) (lf 3557072917)) (node (lf 136904298930391) (lf 1130525566220091472) (lf 136904298930391) (lf 136904298930391)) (lf 3359035)) (node (node (lf 18143888236565) (lf 7822284272944942678060) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691323553) (lf 1130496974085505032) (lf 106115691323553) (lf 106115691323553)) (node (lf 7449927751) (lf 8781587002582412951560) (lf 7449927751) (lf 7449927751)) (lf 864776894657298443)) (node (node (lf 99517413531813) (lf 8486421107193269551156) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973352457) (lf 1130500273559961622) (lf 5973352457) (lf 5973352457)) (node (lf 7449960527) (lf 7674755343157132083220) (lf 7449960527) (lf 7449960527)) (lf 1080976068271767563))) (node (node (node (lf 2483134469) (lf 8043735265026314502172) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125901) (lf 954868680830386240) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430134467) (lf 1130517867088445482) (lf 14430134467) (lf 14430134467)) (node (lf 3244301) (lf 8781559997477323096102) (lf 3244301) (lf 3244301))) (node (node (lf 10182836931262867980292) (lf 8855355982071061905448) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 991297) (lf 9150593984532266614870) (lf 991297) (lf 991297)) (node (lf 1126021967331868874) (lf 5903633718300100444168) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3424597)) (node (node (lf 1319067) (lf 8634031084182186917932) (lf 1319067) (lf 1319067)) (node (lf 14161600707) (lf 1103512759717183496) (lf 14161600707) (lf 14161600707)) (node (lf 8121016421) (lf 8781343810401557757964) (lf 8121016421) (lf 8121016421)) (lf 1008900880973791243)) (node (node (lf 15436406946) (lf 8855401024664405458996) (lf 15436406946) (lf 15436406946)) (node (lf 129207314768067) (lf 1130494776270176282) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507057660081) (lf 7305793441184017317910) (lf 132507057660081) (lf 132507057660081)) (lf 1053962166686400519))) (node (node (node (lf 319495) (lf 8486511165991677591580) (lf 319495) (lf 319495)) (node (lf 4228243495) (lf 9150593972437638709312) (lf 4228243495) (lf 4228243495)) (node (lf 1098997070629994644) (lf 1130512370872401982) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3277079) (lf 7674728344649111994430) (lf 3277079) (lf 3277079))) (node (node (lf 10805764245) (lf 9150566937645734903848) (lf 10805764245) (lf 10805764245)) (node (lf 1126004372998078634) (lf 8855473103149164445786) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101321431) (lf 7231862342004387381256) (lf 15101321431) (lf 15101321431)) (lf 3473761)) (node (node (lf 1297089473536073744) (lf 8855446056262632734764) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 954875284410613892) (lf 1130514566540247052) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 925737) (lf 8781415867995595816972) (lf 925737) (lf 925737)) (lf 1116991671687872519)) (node (node (lf 335909) (lf 1116991671688265780) (lf 335909) (lf 335909)) (node (lf 130305886871749) (lf 1130500274231050272) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023603) (lf 7674638252865355120666) (lf 2023603) (lf 2023603)) (lf 1080992560946429963))) (node (node (node (lf 95118293049477) (lf 774711501595705384) (lf 95118293049477) (lf 95118293049477)) (node (lf 131954281685160) (lf 8265123241897275113548) (lf 131954281685160) (lf 131954281685160)) (node (lf 9076798002144061571222) (lf 1130525565414785092) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162407) (lf 7969903274725300846660) (lf 3162407) (lf 3162407))) (node (node (lf 1269787) (lf 7527082324569524437036) (lf 1269787) (lf 1269787)) (node (lf 4362592315) (lf 1080992560946430052) (lf 4362592315) (lf 4362592315)) (node (lf 123709958062240) (lf 7969849198544423469064) (lf 123709958062240) (lf 123709958062240)) (lf 3473779)) (node (node (lf 15235063971) (lf 8633913994989921583156) (lf 15235063971) (lf 15235063971)) (node (lf 5973270597) (lf 1130512368053829652) (lf 5973270597) (lf 5973270597)) (node (lf 15906726093) (lf 7969903243938975268876) (lf 15906726093) (lf 15906726093)) (lf 963875879145439243)) (node (node (lf 32438747504683) (lf 8043699252721969889338) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302214727) (lf 1130500274499485732) (lf 5302214727) (lf 5302214727)) (node (lf 991321) (lf 7305793446681575456800) (lf 991321) (lf 991321)) (lf 7895981168451274506268)))) (node (node (node (node (lf 1204357) (lf 8043618171436002656284) (lf 1204357) (lf 1204357)) (node (lf 3288703019) (lf 8855491099955487916090) (lf 3288703019) (lf 3288703019)) (node (lf 131956429430988) (lf 1103492970520854566) (lf 131956429430988) (lf 131956429430988)) (node (lf 3252619) (lf 8191147093527231856678) (lf 3252619) (lf 3252619))) (node (node (lf 5436088337) (lf 7527136365566029725736) (lf 5436088337) (lf 5436088337)) (node (lf 1098977826827436180) (lf 1053958868151599188) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101272277) (lf 1103512765085892696) (lf 15101272277) (lf 15101272277)) (lf 3227975)) (node (node (lf 1946378261) (lf 864785693166534700) (lf 1946378261) (lf 1946378261)) (node (lf 106115624206496) (lf 1130507969201946632) (lf 106115624206496) (lf 106115624206496)) (node (lf 131407143526599) (lf 7453160222693544607756) (lf 131407143526599) (lf 131407143526599)) (lf 1116978477548142603)) (node (node (lf 6641602578041397330052) (lf 8043735278220454035508) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 50033081294923) (lf 1130511268676403222) (lf 50033081294923) (lf 50033081294923)) (node (lf 131957436268774) (lf 6125057705276382412822) (lf 131957436268774) (lf 131957436268774)) (lf 1035944469373550603))) (node (node (node (lf 9463472261) (lf 8855392004271011168284) (lf 9463472261) (lf 9463472261)) (node (lf 792728653582860428) (lf 8043744292016778559552) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8043744303020015894674) (lf 1130507971886301232) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3211535) (lf 7969849217236121141290) (lf 3211535) (lf 3211535))) (node (node (lf 10537312389) (lf 954855486690852904) (lf 10537312389) (lf 10537312389)) (node (lf 8120606761) (lf 8855491115348650704982) (lf 8120606761) (lf 8120606761)) (node (lf 1826911) (lf 7231817306008113594376) (lf 1826911) (lf 1826911)) (lf 3424599)) (node (node (lf 1269911) (lf 963864884968865836) (lf 1269911) (lf 1269911)) (node (lf 8338874188302428700867) (lf 1103466580496564236) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 925799) (lf 7674566187574735667212) (lf 925799) (lf 925799)) (lf 1080958476085461003)) (node (node (lf 22542605918217) (lf 8486484157588052852788) (lf 22542605918217) (lf 22542605918217)) (node (lf 128657491845314) (lf 1130511268944838682) (lf 128657491845314) (lf 128657491845314)) (node (lf 132506990543024) (lf 8191264178321450680342) (lf 132506990543024) (lf 132506990543024)) (lf 123152013983755))) (node (node (node (lf 9740061023700435124228) (lf 1080949679992897564) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 62126769446957) (lf 1116998268758032448) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106488855) (lf 1103500668712976446) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244315) (lf 7674737351848366751806) (lf 3244315) (lf 3244315))) (node (node (lf 14563942551) (lf 8855446054063609479208) (lf 14563942551) (lf 14563942551)) (node (lf 532539) (lf 1035951066443448416) (lf 532539) (lf 532539)) (node (lf 53332690018337) (lf 6494001586253917896712) (lf 53332690018337) (lf 53332690018337)) (lf 3424613)) (node (node (lf 1581217) (lf 1080958476085919788) (lf 1581217) (lf 1581217)) (node (lf 116561924366468) (lf 1103503963892465676) (lf 116561924366468) (lf 116561924366468)) (node (lf 1630363545429098570) (lf 7453340366678639755276) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 918836583665713163)) (node (node (lf 3288670217) (lf 8855491096656953032756) (lf 3288670217) (lf 3288670217)) (node (lf 114912724033677) (lf 1130511269347491872) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859795) (lf 7453367395972985421850) (lf 1859795) (lf 1859795)) (lf 7084306414808068325404))) (node (node (node (lf 112160656171140) (lf 7822230227550390878248) (lf 112160656171140) (lf 112160656171140)) (node (lf 483379) (lf 9150566957436944203852) (lf 483379) (lf 483379)) (node (lf 53332287348821) (lf 1103496271203270726) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162411) (lf 7674755370644922777670) (lf 3162411) (lf 3162411))) (node (node (lf 10404224881745549475850) (lf 8264952087519248678956) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 4228341807) (lf 9150666053121420951658) (lf 4228341807) (lf 4228341807)) (node (lf 6913040483) (lf 7969876220142187741192) (lf 6913040483) (lf 6913040483)) (lf 3187075)) (node (node (lf 12013887651) (lf 7896071253637961613364) (lf 12013887651) (lf 12013887651)) (node (lf 663623) (lf 1130525562193559572) (lf 663623) (lf 663623)) (node (lf 15906480301) (lf 7453160227091591118868) (lf 15906480301) (lf 15906480301)) (lf 1035933474257109003)) (node (node (lf 90067113590792198824411146) (lf 8043744288718243676218) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 1130511269615927332) (lf 7449731143) (lf 7449731143)) (node (lf 2056427) (lf 7674755349754201849888) (lf 2056427) (lf 2056427)) (lf 8633850931400998748188)))) (node (node (node (node (lf 1597587) (lf 7822284264148849655836) (lf 1597587) (lf 1597587)) (node (lf 3020251149) (lf 7896125303430559924288) (lf 3020251149) (lf 3020251149)) (node (lf 6107603027) (lf 1103503965637296166) (lf 6107603027) (lf 6107603027)) (node (lf 3318163) (lf 8191210143922015158310) (lf 3318163) (lf 3318163))) (node (node (lf 1812111379) (lf 8265006128515753967656) (lf 1812111379) (lf 1812111379)) (node (lf 319511) (lf 9150639019429028773972) (lf 319511) (lf 319511)) (node (lf 1794139) (lf 5534653800828964536328) (lf 1794139) (lf 1794139)) (lf 3260747)) (node (node (lf 88521223397517) (lf 9150449846254446313516) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033730115) (lf 1130512367248523272) (lf 5033730115) (lf 5033730115)) (node (lf 135805189808295) (lf 6272586616372495335436) (lf 135805189808295) (lf 135805189808295)) (lf 1116985074618007563)) (node (node (lf 810742502000967812) (lf 8634031088580233429044) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 58829979639883) (lf 1130514567211335702) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040935654) (lf 7453232285785140805654) (lf 16040935654) (lf 16040935654)) (lf 1008923970718318603))) (node (node (node (lf 10000375941) (lf 9150548916650155622428) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693858444) (lf 9150548936441364922432) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1531272257522515988) (lf 1130514568956166192) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3178773) (lf 7969930282029413957674) (lf 3178773) (lf 3178773))) (node (node (lf 14295670933) (lf 8043744278822639026216) (lf 14295670933) (lf 14295670933)) (node (lf 4228341787) (lf 8634085152666482901082) (lf 4228341787) (lf 4228341787)) (node (lf 53332690001999) (lf 6125039683181291503624) (lf 53332690001999) (lf 53332690001999)) (lf 3440987)) (node (node (lf 1826967) (lf 8265123224305089069100) (lf 1826967) (lf 1826967)) (node (lf 55531042021443) (lf 1130493675819008012) (lf 55531042021443) (lf 55531042021443)) (node (lf 8121098341) (lf 7453232280287582666764) (lf 8121098341) (lf 8121098341)) (lf 918833285130780683)) (node (node (lf 3288670247) (lf 1008905279289163828) (lf 3288670247) (lf 3288670247)) (node (lf 42336231399437) (lf 1130517866014703642) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023669) (lf 7674566195271317061658) (lf 2023669) (lf 2023669)) (lf 1117015860944044043))) (node (node (node (lf 221195) (lf 9150620974244193681436) (lf 221195) (lf 221195)) (node (lf 91882494649641645491159056) (lf 8855491103254022799424) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 119311441748167) (lf 1103490773510832196) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211553) (lf 8191264200311683235902) (lf 3211553) (lf 3211553))) (node (node (lf 14563844233) (lf 1080956277062664232) (lf 14563844233) (lf 14563844233)) (node (lf 532533) (lf 8634112177562782056544) (lf 532533) (lf 532533)) (node (lf 1585320401457315872) (lf 8191102041038283653128) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3441003)) (node (node (lf 123708011454621) (lf 9150620983040286703660) (lf 123708011454621) (lf 123708011454621)) (node (lf 56630151012419) (lf 1130488178797658132) (lf 56630151012419) (lf 56630151012419)) (node (lf 131407546245323) (lf 7674728317161321299980) (lf 131407546245323) (lf 131407546245323)) (lf 1008908577555300359)) (node (node (lf 97318121824393) (lf 7896071256936496496698) (lf 97318121824393) (lf 97318121824393)) (node (lf 936861435992506508) (lf 1103496268653133856) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2040053) (lf 7453223284083444187168) (lf 2040053) (lf 2040053)) (lf 756690506016423964))) (node (node (node (lf 385041) (lf 810740298614734888) (lf 385041) (lf 385041)) (node (lf 12148170899) (lf 9150621000632472748108) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769431) (lf 1130525565549002822) (lf 66526963769431) (lf 66526963769431)) (node (lf 3309867) (lf 8191327260602071187536) (lf 3309867) (lf 3309867))) (node (node (lf 10537361555) (lf 8855247897879028072492) (lf 10537361555) (lf 10537361555)) (node (lf 532543) (lf 1103464381204840456) (lf 532543) (lf 532543)) (node (lf 15772475619) (lf 7969885227341442498568) (lf 15772475619) (lf 15772475619)) (lf 3383707)) (node (node (lf 55528357437477) (lf 8486367063997741006900) (lf 55528357437477) (lf 55528357437477)) (node (lf 581641) (lf 1103469879702585366) (lf 581641) (lf 581641)) (node (lf 7584211051) (lf 7453205263087864905748) (lf 7584211051) (lf 7584211051)) (lf 1080969471201902603)) (node (node (lf 90068884532267569981440010) (lf 9150566947541339553850) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62127843434573) (lf 1103496268921569316) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007277) (lf 7453232293481722200100) (lf 2007277) (lf 2007277)) (lf 7527082315773431414812)))) (node (node (node (node (lf 872488965) (lf 864776897073512476) (lf 872488965) (lf 872488965)) (node (lf 97318390292621) (lf 9150503900445091135552) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698586323) (lf 1130507971483648042) (lf 14698586323) (lf 14698586323)) (node (lf 3260681) (lf 7453376409769309945894) (lf 3260681) (lf 3260681))) (node (node (lf 14161191059) (lf 9150449844055423057960) (lf 14161191059) (lf 14161191059)) (node (lf 532533) (lf 8855419057754612645974) (lf 532533) (lf 532533)) (node (lf 1558297154224209946) (lf 7453115184498247565320) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3490125)) (node (node (lf 87971467575444) (lf 8486421102795223040044) (lf 87971467575444) (lf 87971467575444)) (node (lf 13624713411) (lf 1130517864806744072) (lf 13624713411) (lf 13624713411)) (node (lf 1108012517094375590) (lf 7453178237092054122508) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 954857684640038923)) (node (node (lf 11275657378) (lf 8265105214304626065460) (lf 11275657378) (lf 11275657378)) (node (lf 99740291233317385855918090) (lf 1130534358420930582) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856716849) (lf 7453277321781414592534) (lf 62129856716849) (lf 62129856716849)) (lf 1117010363385823243))) (node (node (node (lf 13221666949) (lf 8634058096983858167836) (lf 13221666949) (lf 13221666949)) (node (lf 7449485359) (lf 9150566950839874437184) (lf 7449485359) (lf 7449485359)) (node (lf 119311307415701) (lf 1130525564072607792) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293461) (lf 7969930285327948841008) (lf 3293461) (lf 3293461))) (node (node (lf 1237015) (lf 9150548923247225389096) (lf 1237015) (lf 1237015)) (node (lf 11584834533905444192282) (lf 1053962166686482522) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6376087639) (lf 7453205256490795139080) (lf 6376087639) (lf 6376087639)) (lf 3318163)) (node (node (lf 53330676293661) (lf 8855419034664868462636) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042086981) (lf 1130507969470382092) (lf 55531042086981) (lf 55531042086981)) (node (lf 8120999977) (lf 7305676342096147333132) (lf 8120999977) (lf 8120999977)) (lf 98962757812235)) (node (node (lf 3288670245) (lf 9150593965840568942644) (lf 3288670245) (lf 3288670245)) (node (lf 1495237412451287052) (lf 1130493677161185312) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007219) (lf 7453250302382673575962) (lf 2007219) (lf 2007219)) (lf 136347495727115))) (node (node (node (lf 42334217805837) (lf 7084324435803647606824) (lf 42334217805837) (lf 42334217805837)) (node (lf 132504104607913) (lf 8486457149184428113996) (lf 132504104607913) (lf 132504104607913)) (node (lf 119311441649815) (lf 1103496271069052996) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178789) (lf 7674737355146901635140) (lf 3178789) (lf 3178789))) (node (node (lf 118757994446996) (lf 8855491090059883266088) (lf 118757994446996) (lf 118757994446996)) (node (lf 434205) (lf 9150666047623862812768) (lf 434205) (lf 434205)) (node (lf 123710025179297) (lf 7231979435594699227144) (lf 123710025179297) (lf 123710025179297)) (lf 3482023)) (node (node (lf 2885984291) (lf 7084387492795500675124) (lf 2885984291) (lf 2885984291)) (node (lf 15436669122) (lf 1130496974890811412) (lf 15436669122) (lf 15436669122)) (node (lf 9224444023324234498218) (lf 7674737324360576057356) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 1080966172666970123)) (node (node (lf 92919873962120) (lf 8486367067296275890234) (lf 92919873962120) (lf 92919873962120)) (node (lf 5436465227) (lf 1130534359092019232) (lf 5436465227) (lf 5436465227)) (node (lf 16712130775) (lf 7231979448788838760480) (lf 16712130775) (lf 16712130775)) (lf 6641602571436743295004))) (node (node (node (lf 1140957193) (lf 9150395800859894513704) (lf 1140957193) (lf 1140957193)) (node (lf 434227) (lf 8265105231896812109908) (lf 434227) (lf 434227)) (node (lf 8120901717) (lf 1103503968053215306) (lf 8120901717) (lf 8120901717)) (lf 3260721)) (node (node (lf 120409073885339) (lf 837764095402262572) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356162593) (lf 1130491476527284232) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772442787) (lf 8191264170624869285896) (lf 15772442787) (lf 15772442787)) (lf 3506559)) (node (node (lf 88255274414891845003001860) (lf 7822338320538517733428) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 729157) (lf 1103473178237517846) (lf 729157) (lf 729157)) (node (lf 62129856897103) (lf 7453232284685629177876) (lf 62129856897103) (lf 62129856897103)) (lf 1008918473160097803)) (node (node (lf 129205167022243) (lf 9150593969139103825978) (lf 129205167022243) (lf 129205167022243)) (node (lf 7583965261) (lf 1130534359360454692) (lf 7583965261) (lf 7583965261)) (node (lf 25636487230) (lf 7969849213937586257956) (lf 25636487230) (lf 25636487230)) (lf 8264952078723155656732))))) (node (node (node (node (node (lf 548883) (lf 9150395794262824747036) (lf 548883) (lf 548883)) (node (lf 128655344099490) (lf 8634112156672061128762) (lf 128655344099490) (lf 128655344099490)) (node (lf 131956429430988) (lf 1103489671985922086) (lf 131956429430988) (lf 131956429430988)) (node (lf 3195139) (lf 7969930278730879074340) (lf 3195139) (lf 3195139))) (node (node (lf 3288473609) (lf 8633913988392851816488) (lf 3288473609) (lf 3288473609)) (node (lf 99517816152213) (lf 8855446078252865290324) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272279) (lf 1103512764549021776) (lf 15101272279) (lf 15101272279)) (lf 3350935)) (node (node (lf 18143888236557) (lf 7896071249239915102252) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115624206496) (lf 1103478674856214536) (lf 106115624206496) (lf 106115624206496)) (node (lf 7449927719) (lf 7453151215494289850380) (lf 7449927719) (lf 7449927719)) (lf 1035913683047514123)) (node (node (lf 95119098552453) (lf 8855355988668131672116) (lf 95119098552453) (lf 95119098552453)) (node (lf 663561) (lf 1103486372377247766) (lf 663561) (lf 663561)) (node (lf 7449960495) (lf 8191264177221939052564) (lf 7449960495) (lf 7449960495)) (lf 963886874261880843))) (node (node (node (lf 4630618117) (lf 8265096193911231774748) (lf 4630618117) (lf 4630618117)) (node (lf 97318390243469) (lf 8486457142587358347328) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 1130525563669954602) (lf 14430134419) (lf 14430134419)) (node (lf 3260685) (lf 7453277332776530870314) (lf 3260685) (lf 3260685))) (node (node (lf 10182981046450943836164) (lf 9150503887250951602216) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 991273) (lf 1035945568885309526) (lf 991273) (lf 991273)) (node (lf 1126021967331868826) (lf 7453160220494521352200) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3473749)) (node (node (lf 1319063) (lf 9150539918246993887276) (lf 1319063) (lf 1319063)) (node (lf 15235342531) (lf 1130534357481406472) (lf 15235342531) (lf 15235342531)) (node (lf 843877) (lf 7231844329804901122060) (lf 843877) (lf 843877)) (lf 94564711235595)) (node (node (lf 1384489) (lf 9150548929844295155764) (lf 1384489) (lf 1384489)) (node (lf 119860459299010) (lf 1130496975293464602) (lf 119860459299010) (lf 119860459299010)) (node (lf 132507124990160) (lf 7969876227838769135638) (lf 132507124990160) (lf 132507124990160)) (lf 1053962166686400523))) (node (node (node (lf 581639) (lf 8855446047466539712540) (lf 581639) (lf 581639)) (node (lf 7449468967) (lf 1035933474257403968) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 1103492972131467326) (lf 1761367) (lf 1761367)) (node (lf 3326231) (lf 7969876249829001691198) (lf 3326231) (lf 3326231))) (node (node (lf 10134659209) (lf 1008898682219397160) (lf 10134659209) (lf 10134659209)) (node (lf 1126004372998078618) (lf 8855491117547673960538) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123160269373654) (lf 7453223270889304653832) (lf 123160269373654) (lf 123160269373654)) (lf 3490145)) (node (node (lf 1319069) (lf 9150593961442522431532) (lf 1319069) (lf 1319069)) (node (lf 112163408068740) (lf 1103496267310956556) (lf 112163408068740) (lf 112163408068740)) (node (lf 991273) (lf 7453277316283856453644) (lf 991273) (lf 991273)) (lf 1116991671687872523)) (node (node (lf 2751766537) (lf 8634112153373526245428) (lf 2751766537) (lf 2751766537)) (node (lf 112713566560397) (lf 1103486373048336416) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056419) (lf 7453340374375221149722) (lf 2056419) (lf 2056419)) (lf 1117021358502264843))) (node (node (node (lf 112710479093893) (lf 9150359772062875484200) (lf 112710479093893) (lf 112710479093893)) (node (lf 1080969475564863656) (lf 981896875664425036) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 9076770979996205891734) (lf 1103512763743715396) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211559) (lf 7969930296323065118788) (lf 3211559) (lf 3211559))) (node (node (lf 50029725442067) (lf 7822230229749414133804) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362592303) (lf 1117021358502264932) (lf 4362592303) (lf 4362592303)) (node (lf 123709957996704) (lf 7305793433487435923464) (lf 123709957996704) (lf 123709957996704)) (lf 3506547)) (node (node (lf 11476983971) (lf 9150422829054728552500) (lf 11476983971) (lf 11476983971)) (node (lf 581701) (lf 1130514567077117972) (lf 581701) (lf 581701)) (node (lf 15906726061) (lf 8191264172823892541452) (lf 15906726061) (lf 15906726061)) (lf 981890277923356683)) (node (node (lf 58827026571307) (lf 8633995063081749282874) (lf 58827026571307) (lf 58827026571307)) (node (lf 6375989323) (lf 1103486373316771876) (lf 6375989323) (lf 6375989323)) (node (lf 16712122612) (lf 7674728328156437577760) (lf 16712122612) (lf 16712122612)) (lf 8043555121041219354652)))) (node (node (node (node (lf 1335429) (lf 837755299309240348) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 9150639005135377612858) (lf 26941055131661) (lf 26941055131661)) (node (lf 16107962577) (lf 1130514568285077542) (lf 16107962577) (lf 16107962577)) (node (lf 3260675) (lf 7231979452087373643814) (lf 3260675) (lf 3260675))) (node (node (lf 5436219409) (lf 7822284270745919422504) (lf 5436219409) (lf 5436219409)) (node (lf 134152566636692) (lf 1080980466318475348) (lf 134152566636692) (lf 134152566636692)) (node (lf 16711885013) (lf 1130534362850115672) (lf 16711885013) (lf 16711885013)) (lf 3260743)) (node (node (lf 18143888187405) (lf 8486367059599694495788) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953452704) (lf 1103489669972656136) (lf 12953452704) (lf 12953452704)) (node (lf 127008828350631) (lf 7674521151578461880332) (lf 127008828350631) (lf 127008828350631)) (lf 837761893560287243)) (node (node (lf 810742502202319010) (lf 8265096207105371308084) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 50032947060803) (lf 1103490770423824406) (lf 50032947060803) (lf 50032947060803)) (node (lf 131957436268774) (lf 7010501420816051503126) (lf 131957436268774) (lf 131957436268774)) (lf 1053958868151468043))) (node (node (node (lf 10000343173) (lf 9150539909450900865052) (lf 10000343173) (lf 10000343173)) (node (lf 1062946280693907620) (lf 963875880085143616) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 46734814781461) (lf 1103489672657010736) (lf 46734814781461) (lf 46734814781461)) (node (lf 3244303) (lf 8781505956480817807402) (lf 3244303) (lf 3244303))) (node (node (lf 12147990677) (lf 8486457129393218813992) (lf 12147990677) (lf 12147990677)) (node (lf 8120705065) (lf 9150639020528540401750) (lf 8120705065) (lf 8120705065)) (node (lf 53332690034775) (lf 7305604282303086018568) (lf 53332690034775) (lf 53332690034775)) (lf 3490135)) (node (node (lf 1564827) (lf 8634040091381441675308) (lf 1564827) (lf 1564827)) (node (lf 1613893) (lf 1130488178260787212) (lf 1613893) (lf 1613893)) (node (lf 991335) (lf 7231862344203410636812) (lf 991335) (lf 991335)) (lf 1116987273641295883)) (node (node (lf 2751782949) (lf 8634058110177997701172) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 1130512368456482842) (lf 1679437) (lf 1679437)) (node (lf 811091) (lf 8781559988681230073878) (lf 811091) (lf 811091)) (lf 1035951066443415563))) (node (node (node (lf 11342520453) (lf 1116978477548732444) (lf 11342520453) (lf 11342520453)) (node (lf 91880723694654925561987088) (lf 8634112159970596012096) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232641372183) (lf 1130522266477199422) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277083) (lf 7969885257028256448574) (lf 3277083) (lf 3277083))) (node (node (lf 14563860617) (lf 9150593959243499175976) (lf 14563860617) (lf 14563860617)) (node (lf 483381) (lf 1053965465221365856) (lf 483381) (lf 483381)) (node (lf 53332689952801) (lf 7010510420318724866056) (lf 53332689952801) (lf 53332689952801)) (lf 3506533)) (node (node (lf 1843361) (lf 1116987273641754668) (lf 1843361) (lf 1843361)) (node (lf 1630279) (lf 1130525561656688652) (lf 1630279) (lf 1630279)) (node (lf 1630363545429098538) (lf 7969849200743446724620) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 954865381221548043)) (node (node (lf 335881) (lf 9150639001836842729524) (lf 335881) (lf 335881)) (node (lf 130306155323533) (lf 1130512368859136032) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859763) (lf 7674728324857902694426) (lf 1859763) (lf 1859763)) (lf 7527028272577902870556))) (node (node (node (lf 112161729912964) (lf 7896017203845363302440) (lf 112161729912964) (lf 112161729912964)) (node (lf 417827) (lf 9150593979034708475980) (lf 417827) (lf 417827)) (node (lf 5973401685) (lf 1130517868967493702) (lf 5973401685) (lf 5973401685)) (node (lf 3195179) (lf 7969930297422576746566) (lf 3195179) (lf 3195179))) (node (node (lf 10404368996933625331722) (lf 810742497637990444) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 12953575611) (lf 1103458883646619656) (lf 12953575611) (lf 12953575611)) (node (lf 7181475939) (lf 8191237149027105013768) (lf 7181475939) (lf 7181475939)) (lf 3219847)) (node (node (lf 15235113123) (lf 8043645206227906461748) (lf 15235113123) (lf 15235113123)) (node (lf 5436399625) (lf 1103512760522489876) (lf 5436399625) (lf 5436399625)) (node (lf 1080994218401956012) (lf 7453178241490100633620) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 1053947873035026439)) (node (node (lf 90068884478223274941366282) (lf 8265105217603160948794) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 1103490771363348516) (lf 7449862223) (lf 7449862223)) (node (lf 2056411) (lf 8191291205416773091360) (lf 2056411) (lf 2056411)) (lf 9150359765465805717532)))) (node (node (node (node (lf 1597603) (lf 7896071240443822080028) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 8043699256020504772672) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 1130525563401519142) (lf 6107619411) (lf 6107619411)) (node (lf 3178761) (lf 7305793449980110340134) (lf 3178761) (lf 3178761))) (node (node (lf 1812127763) (lf 864783494143279144) (lf 1812127763) (lf 1812127763)) (node (lf 4228276263) (lf 9150666041026793046100) (lf 4228276263) (lf 4228276263)) (node (lf 52232909840411) (lf 6124949611188743929864) (lf 52232909840411) (lf 52232909840411)) (lf 3375437)) (node (node (lf 86322065875085) (lf 8043699245025388494892) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 1103492968507588616) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720846534) (lf 7010456379322219577356) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 837764092583575563)) (node (node (lf 810742502202318980) (lf 8855392017465150701620) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 58829979607107) (lf 1130517865746268182) (lf 58829979607107) (lf 58829979607107)) (node (lf 1974385) (lf 7969741119849947774998) (lf 1974385) (lf 1974385)) (lf 117654455762955))) (node (node (node (lf 11074117765) (lf 8265123215508996046876) (lf 11074117765) (lf 11074117765)) (node (lf 3288719403) (lf 8265123235300205346880) (lf 3288719403) (lf 3288719403)) (node (lf 12544182333624451366932) (lf 1103496269726875696) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3195157) (lf 7453340386469849055280) (lf 3195157) (lf 3195157))) (node (node (lf 99516339626117) (lf 963862685945610280) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959775259) (lf 8855446081551400173658) (lf 3959775259) (lf 3959775259)) (node (lf 6510338135) (lf 6272613635771236352008) (lf 6510338135) (lf 6510338135)) (lf 3473755)) (node (node (lf 1827007) (lf 981879283478380588) (lf 1827007) (lf 1827007)) (node (lf 5704884293) (lf 1130494775330652172) (lf 5704884293) (lf 5704884293)) (node (lf 925797) (lf 7674593209172499939340) (lf 925797) (lf 925797)) (lf 954862082686615563)) (node (node (lf 2751782921) (lf 8486511179185817124916) (lf 2751782921) (lf 2751782921)) (node (lf 1495239061920104516) (lf 1130525562596212762) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2056437) (lf 7453223280784909303834) (lf 2056437) (lf 2056437)) (lf 126450683117579))) (node (node (node (lf 352267) (lf 8855491083462813499420) (lf 352267) (lf 352267)) (node (lf 106114751766697) (lf 9150639008433912496192) (lf 106114751766697) (lf 106114751766697)) (node (lf 122610110881991) (lf 1130512371275055172) (lf 122610110881991) (lf 122610110881991)) (node (lf 3244321) (lf 8781560010671462629438) (lf 3244321) (lf 3244321))) (node (node (lf 14563942537) (lf 1116985074618499112) (lf 14563942537) (lf 14563942537)) (node (lf 532525) (lf 8855473106447699329120) (lf 532525) (lf 532525)) (node (lf 1585320401457250336) (lf 8781397851398063046664) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3457387)) (node (node (lf 15101075617) (lf 8855491092258906521644) (lf 15101075617) (lf 15101075617)) (node (lf 98531217821735768159698950) (lf 1103469879568367636) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307900137643) (lf 7969876222341210996748) (lf 130307900137643) (lf 130307900137643)) (lf 102261292744715)) (node (node (lf 97318121808009) (lf 8043645209526441345082) (lf 97318121808009) (lf 97318121808009)) (node (lf 1062963875027697804) (lf 1130517866417356832) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007253) (lf 7453232291282698944544) (lf 2007253) (lf 2007253)) (lf 8633832917002489233436))) (node (node (node (lf 385035) (lf 8486313014205142695976) (lf 385035) (lf 385035)) (node (lf 12550824099) (lf 9150639015030982262860) (lf 12550824099) (lf 12550824099)) (node (lf 8120901719) (lf 1130534361642156102) (lf 8120901719) (lf 8120901719)) (node (lf 3178801) (lf 8781623070961850581072) (lf 3178801) (lf 3178801))) (node (node (lf 12550643867) (lf 9150395803058917769260) (lf 12550643867) (lf 12550643867)) (node (lf 4362592289) (lf 1130485978969063432) (lf 4362592289) (lf 4362592289)) (node (lf 15504007363) (lf 8191246156226359771144) (lf 15504007363) (lf 15504007363)) (lf 3408255)) (node (node (lf 55528894308389) (lf 8633941016587685855284) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973352517) (lf 1130491477466808342) (lf 5973352517) (lf 5973352517)) (node (lf 62129856929871) (lf 7674566191972782178324) (lf 62129856929871) (lf 62129856929871)) (lf 1116998268757737479)) (node (node (lf 102815948431523) (lf 1008908577824047162) (lf 102815948431523) (lf 102815948431523)) (node (lf 7583965263) (lf 1103500666968145956) (lf 7583965263) (lf 7583965263)) (node (lf 16779215084) (lf 8191102056431446442020) (lf 16779215084) (lf 16779215084)) (lf 7822230220953321111580)))) (node (node (node (node (lf 1409359877) (lf 9150449837458353291292) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577771) (lf 7896161332227578953792) (lf 130304007577771) (lf 130304007577771)) (node (lf 14295916739) (lf 1130512369530224682) (lf 14295916739) (lf 14295916739)) (node (lf 3293449) (lf 7674755353052736733222) (lf 3293449) (lf 3293449))) (node (node (lf 1220629) (lf 7822338313941447966760) (lf 1220629) (lf 1220629)) (node (lf 434217) (lf 9150566962934502342742) (lf 434217) (lf 434217)) (node (lf 1558295504352788506) (lf 7674476113383164837896) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3178833)) (node (node (lf 87971467575436) (lf 8633995055385167888428) (lf 87971467575436) (lf 87971467575436)) (node (lf 14161584323) (lf 1103500665089097736) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720617126) (lf 7674539165976971395084) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 963864884028997643)) (node (node (lf 126455112851618) (lf 963869283015376948) (lf 126455112851618) (lf 126455112851618)) (node (lf 99740291233317385788735498) (lf 1103469879971020826) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7583965233) (lf 7453340372176197894166) (lf 7583965233) (lf 7583965233)) (lf 1008926169741606923))) (node (node (node (lf 13221798021) (lf 8855419025868775440412) (lf 13221798021) (lf 13221798021)) (node (lf 3154468903) (lf 1008911876358930496) (lf 3154468903) (lf 3154468903)) (node (lf 1098997070630109380) (lf 1130534360165761072) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3162391) (lf 8781623053369664536624) (lf 3162391) (lf 3162391))) (node (node (lf 5838659603) (lf 8265123222106065813544) (lf 5838659603) (lf 5838659603)) (node (lf 105015911276715) (lf 1080983764853358682) (lf 105015911276715) (lf 105015911276715)) (node (lf 12913153249393756520526) (lf 7674566185375712411656) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3342687)) (node (node (lf 1297071879269613584) (lf 9150566939844758159404) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 55531042021381) (lf 1130511268005314572) (lf 55531042021381) (lf 55531042021381)) (node (lf 827433) (lf 7453250294686092181516) (lf 827433) (lf 827433)) (lf 1035926877187244043)) (node (node (lf 26940786647049) (lf 1035926877187637300) (lf 26940786647049) (lf 26940786647049)) (node (lf 1495239061920055308) (lf 1130494776672829472) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2056439) (lf 7674611231267590848538) (lf 2056439) (lf 2056439)) (lf 1053968763756265483))) (node (node (node (lf 80999653353768227677749252) (lf 7895981175048344272936) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105564995944616) (lf 9150539935839179931724) (lf 105564995944616) (lf 105564995944616)) (node (lf 135804653068487) (lf 1103500669115629636) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195173) (lf 7969885260326791331908) (lf 3195173) (lf 3195173))) (node (node (lf 118757323341960) (lf 9150638995239772962856) (lf 118757323341960) (lf 118757323341960)) (node (lf 368669) (lf 1053968763756265572) (lf 368669) (lf 368669)) (node (lf 123710025113761) (lf 7305766411889671651336) (lf 123710025113761) (lf 123710025113761)) (lf 3359091)) (node (node (lf 2886000675) (lf 8043618184630142189620) (lf 2886000675) (lf 2886000675)) (node (lf 15436792007) (lf 1103478675661520916) (lf 15436792007) (lf 15436792007)) (node (lf 9224435015574619766954) (lf 8191246158425383026700) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 1116994970222805003)) (node (node (lf 96768366002312) (lf 8633941019886220738618) (lf 96768366002312) (lf 96768366002312)) (node (lf 5436465223) (lf 1103473179177041956) (lf 5436465223) (lf 5436465223)) (node (lf 16577781975) (lf 7453340377673756033056) (lf 16577781975) (lf 16577781975)) (lf 6862963500321660567580))) (node (node (node (lf 2214731789) (lf 7084387486198430908456) (lf 2214731789) (lf 2214731789)) (node (lf 434213) (lf 9150548947436481200212) (lf 434213) (lf 434213)) (node (lf 8120967257) (lf 1130525565817438282) (lf 8120967257) (lf 8120967257)) (lf 3309873)) (node (node (lf 14698373275) (lf 8633913990591875072044) (lf 14698373275) (lf 14698373275)) (node (lf 532513) (lf 1103472077786349576) (lf 532513) (lf 532513)) (node (lf 6778560549) (lf 8781559980984648679432) (lf 6778560549) (lf 6778560549)) (lf 756690501989793803)) (node (node (lf 95119098552483) (lf 8043699249423435006004) (lf 95119098552483) (lf 95119098552483)) (node (lf 5973254153) (lf 1130494776001740822) (lf 5973254153) (lf 5973254153)) (node (lf 7584211023) (lf 7453250299084138692628) (lf 7584211023) (lf 7584211023)) (lf 112156897542155)) (node (node (lf 102266125508770) (lf 1035930175722520634) (lf 102266125508770) (lf 102266125508770)) (node (lf 62128917192781) (lf 1130496976098770982) (lf 62128917192781) (lf 62128917192781)) (node (lf 25636356158) (lf 7453367401470543560740) (lf 25636356158) (lf 25636356158)) (lf 810733701544968220))))))
set_option maxRecDepth 524288 in
private def p27781 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3dac59a8b389e633cc47ad4f758bde17b46118e9d183d3dce2f785ed07563d6c1d78f71803a01827b7c6e90cd13db60d481b316013dae10b820f17c53da632b8f678dd2186a7b2c5ef0bda2c6474e8b149df301140d98ef89ebb01547ae4f619ec2010c2f885ef0182111c17882f3028a132426384b7182d3d8e6078e9d18153d8604b8f5c8d0b1bd43424f5f863a0f6a7aec12f17493d6e2f785ed1d3a0eac5a183c318dd3d66045808715f93c762f68a4f0af63c727abc44b15352cd61058b349eab1bbc3114edd9dba09427a9c08b02562efa7a8c03700d53d3e7788f408ccf015c022815f1e6607bc3338f4d8dde19ba7a5c155061d3d260228f329e8f041c03d80611e8b18ac37686209e87020410b82509e8300b40354f3f8be217b42ba8a069de3032c7784f3d805a00bc0904f3b8aea254a79cc3e907da31aa79bc045008e302a79ac159040d3cce0af819a9ddb17bc2f68eec86af0c5c22783569e6300740264f2f8bde17b41f483ed186a3a746194f2d9d3a31d2795c097025e2e9a794cbaf1d3a2eca129c25300f53c9e01880509e4b017c1278f238c463c8637786789e3f1ba43214f1d8bda29542c08a509e37022c1818ede9e330c0c5e74f178c861ba431742538c66094c30ac6150cfd3c562a58b949e27015402b8ba69e23046476c4f0f8dda18fa306c0430c193c360218021010a3b6e026807b1db6185a785c1291e1317c418782f09e0f1b6c3274f05861e05440354f0382a20c3a5f6cbed16020da45f8460982520c3a1ccc5f10bda3c0a0cbc5f30be217b41cc81971dee18241178f0382ce081a304cef7032e0e642f885ef0bda172c2df85b7051218241788257026e04bc0ce8c931772005c1d68c81092e21c415085e711893c060ae8057079a0f0c6348c8100560c540054eff8a060d5a77ec2f3027d18260cb8bfd0c12069c0e18ee9164d3bde60c81331ded065e3048399041217c41108227185230fc02b8237026e04cc0948c93173a2f7476b80430116065c60c81b11dbe181617982f0832f18241cc82211852015c1138c3f046e04dc6498ed702662e74021812917ba022c03d862b0c0a19dc1048161032e093c0d3819c832f04a45ee86090732089c0cb4ef9803e013277bc2951739184637686648c132d441cc8ef702522f7403f80530be63be461482330c2204dc099812f19262e745dc810700863b5c304807b047e30640e8819c8c232d441cc812917ba04bc5dc81071df230a42f9823302c2306411f8045002e01fc02985ef0bda04dc09983ad19262e746408ed7012e125c3084efb8dde192a77ccb5107323bdc0948bdd00fe014c10485f10bde17b410d820717fa005c012812f1772041c02f86210c0a192409b8133075a324c5ce8c81012e125c0774ef78be617c42f682311deb08d434ac163040d1846077807b0c961bbc3164399825218447778c2900ae2f7409b8133025e324c5ce8bb91dae2dc404b8ef500fe02140468b51164e3224016806f075e0f0c1e68c8118d2125c18a80ef0732193c36d86949deb025c02180570be217bc2f6860900f607940f380ed13e6192425986050ca60502304c09700861822779c057046e0c0c045813f00f63b6c3294ef1818e0472774c02d00a1183604b807b0c1318ac316862f0c0a182430686530c96190c0a080ef095e0302390c6ef0c6d184677485ef0e423bbc61485ed0b9216fc09b8133025e04a46498b9d1772025c3088c811d3a31dc234844f12513bbe2f885ed04053bb61e183aa9dd717c41784ee98bde17b42e485bf026e04cc097812919262ee45ee84bd0966125c5b88c811d3a0eac23487e51256047c1e184e69dcf3a742344ee58dee1b4e37886d29dc719ac770c07b0c2a18ca0cbc303187d063e0c7800f032d3b7e1278edd80f619dc76dc6ed0c550f7e2f785ed011e093c33b86050c5601ec1ee83df1da918465dc8bdd16e23b5c02a85f10bde17b424b893b11f607ac3f380ef023e0474325864f006a01bc3048611075e18b434a839900f60c540468c69079a32225b8c103020a041c5b88b511db300d40354ed78bde17b41f583e71dab31dc74e8c8090bf17bc2e485bf10c212f4259885f10c6121c2324ed382c20672768c03300a13b3e2df85b70bd13b362e385bf0a3112060ab830e82d7175c24085e882d305a40b585d29d97123c75a4ec98bae17da763c5d50bcd3b1605785d504e20a2a761c4d31d831a8c37886c29d7f0a944864ebd8162047220dc5d70836120c05884409d770fc42d34eb98bae09c405a828a9ce715ec1a98e729d6f17742448eb58baa17a2371c6e30b651a9637586a49d6717542ed85e69d631a84358c6f50d613abe2d986b50dd61b8a756c4510d421aae37a86aa9d5717c416382c904ee0802754c46f1d4f104c2194ea5807a0d32751c2cb1d43058c1004e9f86460e9a74ec32307593a6e2ec82889d333a64680836d19e93a661c1837119e53a5e3328e958dda19da165c5f105953a4e13882889d2312cc26b4e8f82563a2a2f5c5d50bd53a360eb8050830702a40c180189d172c6424b8b229d0f0c747434e8986360d72743c3c1074d3a160b381fe8d971bc43654e838b9216ec740c56d0bed39fe1c9849e8de7144c73e45798dea1bca210c41f084200622bbc5770af201ea73ec167034939ee2578417093139e61fe840114dd) (q (ReplayFast.packedGroup 6 0x4bc5c482fd02622e6c7c3807b0c561bb433b82550b2e3e8a048c12d1dfa2cac00e813117363e1c0978b89048a04945bb808500823f6c03d862d0dde181c31586ed0ca6185c31080e50c6e17bc2f8804d034e06640488101020604fc02f82f30723082412f4091825a04945bb85ef0bda0054048809b075a002c5a98b950722043c0304efd825a04c45cd8f87025e2e24122812516ee02140208fdb00f618ac37686530c2e3e145a9801f009a069c0d68b7b1dfa3eaa7edc05700a62e047eccfc916553e1e2f785ed07ce0fac5ca8e9d172101de092812f008217bc2f685f105363e1c5e48085009a185c30c86ed0dde18ac31f86231fae01dc11c823f185a30747778fc9040e082459e801300be040c0804fd7825e04945e480850262314402085ef0bda3f5c5b080930182113c6228e9d189201641f3807a9faf04bc0928bc9010a04c462880410bde17c47c2809b167a0404029810300f60f9c1f083eb1ee631227c6cc2d05362e1277ec103024a04b45bd8b771dfa3e327eacf1f0c993f4e17489de9fa31af433a4fcf8bda17c45f2869518353f367e68bb89f83058c7e04fcd857230a27e5c16304613f262f685f1043a080a7a2cf4500f53f1e316807a9f8b02140928bbe9f87306c15c8c2c9f8317b42f8821b04093da67b4813e9f7f0ae40764fbd9ece18927ddc2b903d93ee620b84af09353ede2f785f1001a00ec01b8101024a048a7dacf1f0cad3ece36d86728c6f073c31b4fb180be3ebe33a86bd0c513eb6113825e9f57089c7a84fa982a204727d3c5b70b960a2a7d2c13b0615184e33a800b0d7a184a7d1c12d0bda04c42c88b9b12cb17e45ce45e992ca0bac2f44f97801a00b4091810093f70b8418549658bd20ba452482e11f2e27ec5b98965018a0c2a7d0c5a30b2127ee7cb85ed0be217a41748a4905c217bc09689fb102204040988125001a026c5cd830d16ee2d4c2fc810f173a2cac2c8825b00d527ee0968f970bde17b42f889f30bd20ba452482e112ca044c1868131173617e42598b9d13f616442d184e692cb17c42f685b70b963e8414589649f430a7c31b4f97852617a27c6c1251f46097a2f4c5f11f1a0bc45d585b70bde172c2f885e91f2e0a2a7c6cfa10c6e3e947c68baa9f4b069c097813316e60a547698ba49f47089c0914fa18b6e172c14485e89f2f02a405781008bd318dc2db85ef0b7e17b4153829f135e273c2f484890922268c4dc8417097a3e4c74ac49b14031bdc359c6f10d65250e319807a910f2eac0968b888faf1abc36486fc8d471bc435146378bda17c431b88870b6e172c16982cf0fae21e4057828a8ccf121c27246378bde17b42f8863711fe250c500812d1d2a30b45c48043024a2f240988c510cce30741038399002e30141d68239189201641f38f1a8ccf022c2f68057046e3e5c62985910b2a165c2818edd0cce0fac602851318893e5e1f7823700ae3c6a7c8c12506193c161038c1c9d2b0ba41848a4896ab19b474a824e949317b42f882eb13bd280647f8943061223fc5d48943175617b42f88fa112860bac5d5494391fe04bc7be8ba891ff18dc47f812f0c6e23fc09485ef0bda17c4178825704ba04cc09b893b1dde255c5db8ba7097a12cc500892f1286075424380e0940317b45d2823f0cce140c2bd858d1ded23fe5008bab05d623fa500c12d1f1a23fc2f68a4904b228044884a498b7e16dc2f68b5514aa179c52b853514912d5647f8a0185ca2e242db85cb0b7e17b414a829d054a30140e882891f2d23fe2db85cb0bda17c447f825713be3bac500812d05d22e2414a829d180a25940e8828894030ba45d5463796aa04bc5aa8f050c6e28040998f90940316dc2e585ed0be207445d18289140225927c8cb73052a2e925aac6371f462eac2f685f1041216dc2e582e913be080c5d38f9117460a24109896516aa2cba7d1c5b70b7e17b42f88f8d13be0a942f38a0e9e0b18dc7828fa51f4528060bc8a009f4b17b42f8830913be0ba46168303024a2f227d1c6371e0a17b42f88bab17520c247d0c2f913bd3e7e0aa830c9e0b0824777812f174e2ea4105820f17462cbc01b85f11e0a0bc27c9c4b70bfd18de1758f931f3e3e5431b4f9f825e3e760968f99852a2e227c4cc4907d2314a31bc12d025e2e2402182090b6e16fc2f685f1180a3e645f481d302c2074458682050bce30b47c38c1d010e083c0268b3d0c323e143778b610c6e024c7c4829d1f370a8452b4f99825a04bc10485ed0be204941018c1d0416084c6168b3d03aa3e1406c4f978bce273a7cac12f1f193e4e175820917563bbc5d38f13026607945b98295175617c40948ba1026e2edc0998b7305e217b45d2830f04ba07440ea859117462be40cb83ef1e192d5610485ed02f20a0c5248b551e220c2a7c8c2e1061207447c7c29117493e36092830a9f17082c5d14f898bde17c47c28b61014a040c080800d00d53e162f785f11f093e1e2f785f1003a007c59e8b611f0b026c08b81009f070f340374f81974e152c5d94e8b9d162be27bfc5ad0b213df61258f0a9ef7171c2df85ed1ef314742ca4f3180863de411b8edd1e6231d41ba8b229ef32c147b1c375183d3cc61f583e7162a3cc46354b5987d60f9c7b14b2996b23de45948105165d3de6087810716a92d665ac8ba102162cca7bbc08b16653dae376866c966b) (ReplayFast.packedGroup 6 0xeb45ca849716fe058c5bd81ad04063e1c7f78055008216542c88503171a3b8c122823917122e1409485a304b22ddc5cb84e7099e22fa771cee3033515de378824b17363e1c5bf8fef00ee2dcc02a80410bda08fc2bb8b9d0b2a164428181bb033619ac35e863300f62e360438089170a168c5cb45778de2092c5cd807716e617bc2f685f10aee2e542c1c4970a960adc4f945778bde17b474e83ad17220c741b48b8c84971bc409a8b7f03761bc409a8137171204ac5bb82fb0de204d45bf8fef00ee2dcc02a8137171209140958b77010a01042f785ed0aee066c281824b0b2a2e145ce850b17223a745ca83e900f618ac31686ed0dde18843378fed17020ae42a581f484973fbc03b8b7300aa2ddc0428b890082092c1868a491d2e2e742c185729fdf17b42f8815902be081c5c0457780821bc409a8137171201dc5b98b7f02562ddc0428055048a17b433586650d7a1bb431986771fde3e3418682551492165c2bb859117393fbe09a86f102562ddc042807716e601545bf813717120914020866b0d7a18cc03d86690dd219c431485ef0b8e16fc2f68fed1702057c15c81f50b0a2e742ca85910b4614745cb8e9d07ba2e527f6c077026a2dcc02a812b16ee02142f685f104063f241048f8516553c762f785ed07d20fb43034573848e0104043807b0c5618bc37686e90cee19a412a819b0b2e15cc2818f1c9d2f08e42f685950b22140c2cb819b1d2e09527f5c2071781218e095813717911bc614a88628dc31bc437085b29f8b31440948bda9ebb08240f64ee7976e04ac5d0486390c62efc0948c0505d2218c5df812b182e19140948c0500ee2e9402a80410bde17b42f88f5d183216442cb8ee717fe081c101801704120eb460784971ec2096c60080870476094a7b0c5ef0be20bac4eb4ee790c62efc0958c17017a04a46028077174a17bc2df85ed0be2172415c8f6113ae125c25e8c0f1dce27527b0c863029a2efa7aec863177e04ac60b812916b717e4602486380ee01042f785ed0be204ec0428fc5026e0a545d28f5d182e19147f582f110c630645ad82571ec22ffc1038fc91f82005c59b811f17c20eb408381c3181e125c3e84f619eba090c03d862b0c5e1bb437486530c863d825adc6450bda17c41018bff048618340818105020e2d6c76c8b3690c7305c09d85ed0be2164412d85a304ba080c60884e7039e2ffc2678863110607a44654feb9f8a3c2609d8f089fd301040d6802100993f1614a8fc49ee3025c02a8fdd01d93c162f685f102b2057c782463f827602f403b81390bde3dc4625863f18860da41bf8c45189e115c26d84c69ee30dbc1c28fe9188a115c627463f80ee2eac04b8055027602f409c808500823fac060863f0dda18843298fed0282132420483af079a3dc459e4fed820a041c5b08b3d006a0f340364feb8bde111c26384db189e11347f38c449fd30dbc1bd8c4518863f9e18d835a9fbb17bc326864b0dd21bbc321865501823f5e0a084470992131a7e2c29318093cc60108f309f0b0074083805e98cb17bc2df85ed0b92015c029805917822ce46118f751d3a3bb4227846909ce3094267879496b3090411b8c2c92cb31fc74e83ad18ea0c741b48c6480ef2594098812f00ee0a4c628468b8bda0f941f48c7519260b9e289859483cf152c63f407780ee049409780410bde17b42f881e71f8a30145df864516b21a2c5ff8eef040e0824009801702c604041d68be10206303c02c82e70dde188c02f8b371f92300417e823b037e3b7a173c62d0caa01ec173813e8d1701dc5ac8645025e30147e280e50c6e01042f68057048201ec31586ed0c2e1a2c607854b1832164402681cd070e30042d18c1096b3007400f8b371f0a2d6a345c0770bde17b474e83ad18160c741b48c088c8b17bc2f68b5883cf17bc2f681e707ce0fbc1f083eb1dae16542898c6b18de0eac1e083578702315a0f3c125025e01041ab868b0dda185c0f380210c8a2f240428f31838e0132347c24918511916149896483cf259409781e705262fa20f3c12f12ca0e647ed83570d1e1b6c322868d0dd218bc34586ed0c2e18840728637024a04c402485f30bda05840ce81a5034e07447ee8fdf00b2152c7f085910a26165c2d683f105262f247eb8c2d010a079c7984fe5873217cc2cb85a90a26307c6198bcf188a09040438fe385fa09527eec5ef0b8e16fc2f68e9d0a2e3f742c84fdf852631227eec5f30b5a3edc09285ef0bda17c41d68eed002a08c40808195015e048a1abc965025e01041ab82931dfd2fb602485ef0bda2fcc74e83ad063a2fb277fc5ef0bda312474e83ad188a005c188844f1dfe06921abc39912ca039431b812f06ae152c7edc29318390d5e4b2812f00823f6c7ee8fdf0a060d5c7f08513052631127f0c29318a53f7e2f681a50b2a05845fe4fdd80b20e644b28125025e17b47ef859500b20e64020850306ae144c6228bcf1fba307a7efcc5317ba30a47eec2411e193f6e02081a7033a068c0b0850306ae3e8c0e38bfc9f47144c0e38bf092cb04b40988b9b025e2e2403b8b7f12ca17b42ca851306ea2e4279acf35184d3bf61f78ed68c0f2f4c74e8bce833317e4614409197823f045de4077812206ec03b4091824a04bc09680410be22ddc5c48085048a02441868f8d03660bf40cc82eb0e950666096812516ee))) (q (q (ReplayFast.packedGroup 6 0x32247798eed072a3202378c5ed0b2201dc02583990b363f32322c13b009617b40cd8f0b061a0e642f886450606278452a81e905d63072322c04b073217b40cd85911e16071c09d830d00ee01041818f130bda17c412989e114aa16147e68c52833717cc0cd85a88aef3ce463b83e519010fae62881351711066e0cd807700960e6478980410be617b42ca85130b5a0fac1048577046e083c378813703962d3c3228eed0c2e31fc376868b0fa718ac03d46f183960fac2bb820f041217cc02585ad0bda1654289864507d615dc10782370be6012c2d685ed0b2a165c09d807707323c4c02086170c361bb4374862b0cf601ec7f28fe307ca2cf47768c488c8b01041c0804d06ea315c00d8f83168515de02585ed0b2a144c1cc8f6287d717cc02585ad0bda1654289819b0b2e01dc1cc8f13008215dc1188eed07d6309c60f8c23026e07341f281c71db90fae2f9804b0b5a0e642bb82311dda17b42ca85130336165c03b8f13008208dc378813707d6191417e8baf17660f9412946f1809617b42ca851300ee0e647898041039631d463f83e51db9191611b85f3009616b41cc857704623bb42f685950a26165c09d80771e2601042f785f1061a0fac17e82b904a6275c4ef839506ea31aa2bbc13b0be23df418683eb05fa0bac47c43eb809617b42ca851306af0dd4622424b85fa0ae447c419b809617bc2f985ed03360fbc1f383eb1dae165428985ad049331ac74383568337165c03b804b07323c4c02081cb1e12066c0e3cb59047630720ddc07b1dba18ac37686771fc630741058be8833701ec31586ed0cee0c0c12a404b80ee01042f6824b0aee04cc093804b0b22165c0e3819b174a2efc6028c170c8a0154042807b0c561bb433b81bb180207347f141bb833617b402585910b460e1c608419b838e17b402585950a0615dc093824b00ee01042f8824903362edc5ed8055010a06ec3e98b3f187a0bf474b815902be1bc259fc5ed0b2216542f785c70b7e168c28e8c851d3a0f7463f47d380f618bc37486690bda17c47718f331e691bc61038c268337071c2f6804b0b2a140c2bb812700ee01042f785f10376066c5d0808504a2181c103801702b20eb477180591765181e7898ba702be3b8a128c5ef0bda0f9c1f58f28833706ec0e385ed0096165428185910aee049c02085ef00aa066c12886651dc60f9c1f586068ccb021c0448bc50b462f5a128c5ed0be205640af8fea833701540dd8249038e17b402585950a06164402085ef0b8e16fc2f880850a3a0d3c74e819b02b2000c0af82071eea0f9c76d419b8b2e3b8c0cd83e107ce199463c86ed0b4619dc7f18c348493071c2f6804b0b2a140c2bb81270266092c3788041110e2f247828c5100aa021412381bb1dc5091e2f785ed07ce0fac6248e9d1889071e2f6804b0b2215dc093813304961bc403b85f1038e091411c823f110e2f246288c1d185a080c7e485a304b2047c59e84e7189606ec12341c78bda012c2c88577024e04cc12580770be22e945df8c05182e090411d8bff1802080c7e48fc10b46096408f8b3717c2139c60881c7048f041c26787d2809715dc099804b0123024412382491809024660c824518a5012e7c38577024e04cc1258077008217b42f8804b18322ee45ee8c5319263b5c02a807b0c561bb430b80911852081c0b18fe917f9024603b8bb900aa010476b807b0c5a1bbc337864b0bde17b415c815f03da08245b880f1092e320474e83ad18ee0c741b48c6880973e1c2bb8133049601dc2f785ed0096305c6288bb70122309c15c825107d20fb42b9cf2d18fd09460488c2702be01dc5db8055008217bc2f6807b0c5a1bbc33781f50a962592048c077176e015402085ef0bda17c4103801702b2058c1d68bfb18fe06b41f48ee30a06142c1ae8c7480973e1c2bb81330122012c2b98b5b167e09440d981ad1f9d2cfe09985f91e0909461f7804100aa01ec31586ed0cee04cc77185f90bda17c460e8c2d040608242bd82508b07125c61a45738aee04cc03b85f91755012e2bb8133024e024418683ef00ee015c0258ba517562e845d4815f03660bf42b9409187de3e1c03b85ef0bda024431b8ba50b063e0474e83ad175e0c741b48bac8b0701dc02085ed0be2081c7e48fc1002e05645978ba300a606b477185030a160d745d7409187de3e1c2bb81270082015403d862b0dda185c0258583177e3fa4048458387de3e1c020805500f6012c31586ed0c4215dc09985f900aa17b42f88c1d04063f241048f851679012e1f78f870082015403d862f0dd219a431586ed0c4215dc09381330bde17b42c18e9d07560eb41d78fed063a0fc47768ff1167e012c5a181071ee52cfe02a8c09166e008c083806080970154020850b1e66012c1b48f47167d3fc65e78fef86d22f327f6c5770bda17bc09985831d3a17e4625836f1889160e2f785ed0be217e42c18c48971b17bc2f685f1171a2f227ecc54b13e53e1e2bb81270266092c03b85ef0bda17c4042808700fa02245d08bc917b62f745e28b3317ae3f247768bc1171b2f4c15c854b092e27ca2bbc24b0de201dc02085ed0be22dcc5bf8b9b00aa3fbc7c385771702081c00b816316f606b45c68b9d048e3fb4771808700fa3f645c24fed8a06142c1ae8b90971b1bc403b8b7304962e6c2f785ed0be215dc5c08207002e) (ReplayFast.packedGroup 6 0x3b2306c60d16cb17e463f460d8572152c16f81f087db2e6c24b8b94871b324c24b8ed481d731dc2fc8c7481cf0dd402585ef0bda183409b813501ce0b9c07583ed07363a741238f8905722d6c305838c96b72e741f48b948c1701047b8439b826a04dc1ba807700960e647898041179e2e441cd80971fb90fb61cc8c1f048e218a173c2e70482090c622824718a50b9e1cc8c1d183e091c17340eb81ce183409a813706ea01dc02583991e2601042f785ed00f618b4377864b0cde0e6c74e8247072e03ac0768005012e07d478a8b9c81d7183407383970c5e1ba4321862b0dda194c09b84ad0bde03ac15c8c0917910e5e31586ed0ca604dc0258399183a0e5c5e0439b9722307c62280971f7d039e306813507363c24073838d87da2f72073c04b07320dd4431807901ce03a4081819b00ee3c4c0208105020e0e341f183e91eb62e545b38b4518d63eac76c8bf3041200840ae81ed0ce21ba43058643001619145a8c311088e0d6a1c6c10700f2039c07485ed0be23b545b88b5107ba0e541c68209044e32244f381f117fa3c043388b538dd2182a431cf7507d230a21cdc60d026a04dc025839916b60e6c347c2e718ad0e6e3068137026a2d6c074810306ea066c03b804b07323c4c02085ef0bda01ec315862d0c5e1bb437786e90ca6192c33786930c863bf43468e9d0d1e2f744318bd30012152c1cd81f1075e0174104807116651a3e07380e9020604d409b819b00ee012c1cc8f130bde0414083868f0c8a111c26384c9028a0ba431f468f96a62cac7d5868e8d1b040c5e78105020e2d945a18fab1db21a345f84efd80960e645b6cfdb17012d6e0818375033601dc02583991e2617b42ca8247179e2e4460f8c45020e09045a18fab1f463c345f8460d86ea066c03b804b07323c4c02085f11dae15fc77e81391e12065c121807b0c561bb43298b5b0c1a2fec5ed460d96b6012c1cc83751dae01dc77e81391e12065c121819b0afe3c4c2f785ed092e2db474e8bd30c1a2e525b6c37500ee012c1cc8f13179e18345c84b5b80ee012c1cc8f1303360dd42bf80411dae3bf409c8f09032e090c03d862d0dde19bc2f785ed020603a45ad8b6d18e92d6e074810300ee012c1cc8f1303360dd42bf80411dae3bf409c8f09032e090c03d862f0dd2190c31686ef0cde17bc2f684971e163a745e98105020e2d9c5a28fab16b63b62785c0e7172212f43224efd8096066c1ba857f07323b5c03b8f13008217bc2f681331dfe0ae4120807b1e3a18b4377864b0cde3c24076800503ea3bf463a8c931d3a079a77ec3751e1515fe2f785ed1e523bf463a868b0afd3ca62f68591048e168c63a83e118dd3c76081804b07320dd476b81331dfe090415c80771e2601042f785ed00f618b4377866f1e123c7463a8c9316db2f6c74e8105020e31fc5b68b4f0a963b6410481f09e3b3bfc785c4970bf23b562f785ed1da93c261ba819b009617b42c882470b460e1c6374eff8bde17b46228c511d3a125c6244ed79eea125c6134e878a963122634c0971701315e60e824318a530261f58fd70c892fee302813e97db070c7864bad80822cac7d58f3116f52d6e1048b5a96bb17bc2f985ed00d601c40088039075a0f4a5adc07700960e6478981ed03e205745fe854b17d90d5e1ab8c2892cb074476946f1978204145ae468f97022cac5bd8ed90d1b05747ae46458082030231bc04b073201dc31b85739f022ee21cfc54b073d0f7e2fc8c80872f01dc0258399174e010409a8b811ee20b8c09f43578bf2309a173c2410d1d09264318fc48337066c1248f0b18590926025819b04923cbc61f824706ea30ca124c04b0732066c60d824100ee2ea415c8f13008217bc2f6807b0c5a1bbc325866f06ea30cc74e8c35048e30fc2a581f503e2001416f80ec848f17b4173400984820ae4003800901e60e5c0fa419b809617cc2f682470b2a164428985970b5a0fc41ab819b024e04ac124837500ee012c1cc8f130476010403d862d0dde192c5d78c75183e2e4415c8097039a03cc76e8497041e3d6c63542498be616b42f7837518ea0f9c124419b8bda091c02585950a26066c1ef4357848e012c2f685950a26066c1ab83df86ea2f3a1abc247009617b42ca851302520d5a123c19b00ee012c1cc8f1300823c2c0e3824710c62f245d58c53183a314409383ed171201ec04b862d07be1bbc24b864b056e03ca123c24700960e64785819b00ee17b42f886450d1a2e845e0830d0572277c2a5857287db0fa41f6468d8256049c0cd8f0b0c8a17e41498b9a8c8b2f740938fe11739091e02080770096066c7858399038e0be412345738bde17b42fc857302562f4c74e83ad179e0c747f745738bde17b44b243ed8bde17b478e83ef07da04ac2b9457f9d3a31fa123c3991e26218c5e48bab18a2049c1238b8900f6025c31686ef0c960f7c24b82d901dd0f7e123807b0c5e1ba43468efe83370c0c0cd804b0bda1644785813b061a19143788399038e01dc78980410bde17cc2f88b5b0afe2ee46148fcd0496275c4ef823103923b7c1ef839519123bb4640457f80ee012c1cc8f13008215fa5adc07700960e64789804118a615fe2bf81c91dbd1bc62f685910de2166c62946f1849a292412682090bda1644025839900ee01042f785f10de2275c2ba8bb918522dc41078b510b3e)) (q (ReplayFast.packedGroup 6 0x17b42f8829b17222e744f3838c957b001c581829b15ed15ce2b985e8956b06e40468ee29537312c0468bc8941b001c57e808d1639237646e8241047e301246ec8dd1839282624b8291182d18ee36d863a940f0f941238c4493cf279c5ce49f3986a306c2a58c3e838f2d640e38c1a93db160c5ce49e78a962e0246ec24517fd218e60282e70bde171c2df85ed0a4231142858ac290a30ba47b046f18be617b47bf46918bde17b4563858115890e7e18b839e8d1b2ad425b8a9a8ccb17bc2f889f1096e27b20f5c3f10276133c27381ea85db2f241208bc083d717bc2f685f113e22ad40f582ed1839190e2f68fa08c7f2ffc7e48b368c6f2cf47e48c1c8c5f01ec78b80c08c27121c275460d8bde17b41d6460b91b2160446e45878b0e15ec50645878be23cfc504458585362dda2c1c29b183115fe17085ed0be230cc0958bcf061a0f8e17e89de87370a6c5ca40098736002460f439b869e0f941cd439d84760914600439b8012308a1cbcbff05362e021c7c505140d0e362858a0686af07d400280ec862b17b42ba857b1e7e03a442842e7832e314a0f3c01d00c503ae5a2823100ef083c125404b8be217b410380170bde0eb2004c5c70b7e17b41cc8f78800f17b403b8007010e01f4044800917522cbc5da8eed1f4218da004c007011201f4043804b0bde17b42f88009025204ac1ba8f5b05ce0c5407581e718a231fc64982b91fb1079e07582e7000e01f404483751eb6002409485ef0bda17c41ab89f303ce17e474341e785ce17c42f783570096001c043808906ea0c540048127173a32240f389ed089612dc64784e113e1079e03b804b07323c4c1738009024e04a40758007010e02241ba831503ce19343748643173a025c020844701810d5e075804b000e021c0448375062a0b9c03e8f5b001204ac09481270bde16fc2f685c905722e246298c490a960d5c2328f57189d0d5e0048129000e022407582b900fa2cf462584e108120f341c08c4281d7012c003808701120dd418a8009025604a41cc80ea862b17b42c882471866168c63742e7800e01f404483751eb600240958129010e012c77f82e7071a2d941ba80090256012c003808700fa0224173838d07323b5c0948eff057217b42f8854b029a3f4a173c5ed0b22091c0cd8c6e84932d94640419b8b462cec61e8eed0b050026003808900fa021402583990b6e17bc2df85ed17822ccc5eb8eed17a600245ee854b03360b8412484970bce2b2429d8abc8337001c042807d166602245eb8eed17a6012c1cc8bc100122f742a585ef0bda17c45e4819b05720c544f98bcd071e0f344f3419b800e021403e8b3301122f5c7768bd300960e645e0800917ba152c0438bc500ea01dc7898bc9171a0ae45ed813516ee025c07389651779039e020802102ba184c0fa4009800e02142f686650b21001e02580770bde17b41ba8007175e3a741238636800f0dd40cd807700960e64789804101ce001c093812902560b9c2bf807b0c5a1bbc325866f0d260d5c123800901de0e5c63440098bda17bc1ab8e9d01d6079c004809705a603ca0f3cb9d03ce314a1abcb91183e31140f3c097057203ca003c0e706ea01dc02583991e2601042f785ed0be2001c09b813505ce3c240f3839b1d3a0d5c1cb864b0dde18b403d8b5b1f120ae44f9860b0b0a2f721cbc0ef01e2025c15c8b8886af012c1ba813705ce01dc1cc8f130082218c1cb807a83cf3c240038135026e039c1ba85ef0bda17c40f38357073a3a745ad8f89057227cc2c28fe0873b31dc5e7857707c6041c7ad43578206079c784804b06ea001c09b82e7026a039c0cd807707323c4c02085ef0bda01ec31686ef0c9619bc3498357073a3a74004809701e60ae431f8bc880132e245ca8009073d0e7662282b90d19079e0038137026a3bf2003c0e706ea01dc02583991e2617c4784800705ce04cc0cb824317822e0479581e701de192c377865517f5079e0258399000e3c241ba82e7032e090c5e0819b1eea15fc07380771e26010408186f1020e2ce47d5803517c601b401081c3075e013430b86ed0d22161c1ce40079e12012c0cd83750afe039c03b83991e2601042f785ed00f618b4377864b0d26079c09981970c1a03bc003809717222e0474e8b508c1b01dc02583991e26010403d862d0dde1a4c073819b0bde17b43068b431d3a18bc003809716a30e7c5ca462f8bda17bc5a18e9d0336183403b804b07323c4c020807b0c5e1ba4321862d0dde1a4c0738b6116ee2f4c1cf8b5101812d862f685ef1d3a040c03b804b07323c4c020807b0c5e1ba4321862d0dde1a4c31586ed0c2e039c0cd8107175a19142238b61073e2d147d58bed17e52d86188835a9687040c1ba819b00ee012c1cc8f13179e2e440838b431f562fb45f8460d820601dc02583991e262f045c0810716723eac5f68be283cf18b437786930cde192c78985ef0bda079c07880ef000e03ac15c8c4518a63a741cf8c4883cf17bc2f6810301d60d5c0f38c4517923a74082810718922d8459e854b006a0e741d7806c83cf17bc2f685f105721a344f98e9d0bf2079a1abcbdd18a62dc415c820901e600140f640eb86ae3072073c375033601dc02583991e2601042f785ed01ce049c094812b1dfe0b9c76b857f057201ec31686ef0c9619bc78480eb1d3a0e341f6860d012e) (ReplayFast.packedGroup 6 0x30b45e48c05060606c4782808b008a3a5a03bc1a9025601da124c5ed0be20ae44f6407780ee2eb41244203800e2e320d4c07716ca020c18680770bda17c45d6813507d6080c1cb82210aee0824428839d00aa0ecc17e808b14920e540d4858516fe010c2c14585949201142c1c57504a506a660c8bfd008a06a476f43eb861a06d41f585778b0a2efa1f5c2fd1492279c2c1854b0aed0f8e2f785ed0be2275c4ef849707bb152c649439b8992051215ac107056a20221cbc5f30bda17c477a820283db001c2f685f1164e2c1457e854b05720f8a0dac5ed0be227cc7e18fd280ef17b403b85f1040e06d400b85c70b7e1724093812b0b2a07b44f2851c83db049c55e41b5810617b403b85f1040e058c0ac800f0b2a06d409a83b303da076c02841ed800e2c0c57e8f591eda011417e8e96836b005c2e385bf02721474061835a80ef020c03b8c0f036a049c1cd41b59846057c0228c3517a60bf404581b51d2d01de03b812702562e7203bc5ed0b22165c2ca850301060e7402a85f1061a2eb409a885100ee07b415c8abd005a01440d383b3072e2efc7a98b7f05fa3f8c02189df0cfe0e54770439785720154022815f1e6619ac33486bd0dd218cc33881f5072a01ec045858483db04d41cb407781060c342f68595175a04d44288503073a01542f985f104620e5c15c83b303da2efc03b8b3683db01140f681b51e6507b60af80450cd619a435e86e90c6619c40fa81ed072a083c7bb807a87673e3460042458be608c40038b05048a2c22047c08f07c201ea171c5ef0be2275c63f84bd0966275433389d881d7308c61a85f30be203aa122c0070be22bf403b8af0835f18c403d40918be617c4118811f01220ae40d78245092e2f6c03b8b4e848b17bc2f889d711f60bf41078b32835f17bc2f88bc5167630f40838497101902462f78c1b16722f04613810705fa125c40c40838bda17c40488bab17662e9402c8045048a020c2b98bb91f823f24101820707d22e8c5978209001e00940d78b7100fe17e477341af800e2be41d783b3176a014412c840a81072e941228045176601642f685f10c8616545da850307ba020c7e08fc9040e2e8c5978159035e2372041cbb30c862ed41ee85ed0b2a140c5d2800715f20b8c041808d165e218c5d042e3848a01140dc86068123171c2df85ed0be2024417183eb0f9e18fc60e48dd81063b8a3e7c2e307d60b9c6028c490122152c3e78f989043312c62485f30bda2cf41eb811f0766041c41047cf85ce30141a785ef0b8e16fc2f681351dfe14642838ac287d70b8c0038b0d0bda17c42c883eb0406081c12c8637801e01421f5c2e31892190c62583dd0bda16542818c051e0a011402a88dd07d604ac54d863687d7237417183eb0bda16542818643189630146248007161a04e43e78b3d10c7051c01685ed0b22190c50447cf87ba3c140228055010618de0dc8ee287d70b8c624864318960f742f685910b2a140c60280550be617c40938bc915360fac0f18fc11f92080c31b8be907ae047c12c83b3020e06bc3e743eb980a3c140228007161a23747718379034e3b4462142e385c6303c1f5839a8c7f081c00b863e85c717c42f68863040e005c2df82e30122171c31f4863975a04ac1f582e310c527b62a58fd290c717b42f88397057227b42a582e90616277a31fc51906b90fae17180910b8e16fc061851906bd0b8e048864305c6303c1cd8c7906f20e0c62d8c7b071f0c6c22e835a85c717b42c886430be617c41f5838f1f823f2410183d704b609644288b590256047c5a1829b16ee2cac5bd8863020e06bc17187cc871f0fac2f685910c86015400388dd0c7e04ac1c7839705720a445bf8b0318222efc0218097005a0f74046807b0c5a1bbc32580ed020628265ae825900a10e3e2f985f107ae047c1cb82b910c60a6c6088bbf071e2cda431c5f116ee2e5c1c78b2a8c7f0fac32181390c7e218c5ac885093cb035c232835a90c717b42c886430292096c5ae463f852627922bbc29b17fd0fae2f685910c8617c4093813507d63f047e48203040e0964007805100aa001c5818af116462c7457e8a0d1602011412283e707662e6a1f5c1350c86049c048834f00aa23741f5863f182e057c2bb463f824e125c18588508aef011409a81270bda16542818643167e2f6c55a8c8487d7139c2f785f1184a2f0476b8c27099e0bac4f8438f820e0ecc405431789ce001c2f785f11d162c8c58e8afd099e27c2048c09118920c5c5a8438d852a301218bcc051ef60b9c622850b0b7e171c29085ef017a049c1f58bc9092e218c2a58c1d0c6e3f24083811f107502467bd8b651ef602442bb8f3700aa17b42f88a09175a04ac4f6838d03c63f047e48203040e08240ac838f18162dfc5df863f17c20c5c04b8107004a01fc0058b5300bd0e3e14d8b9116ee2dec595850b00fe06bc771438d8b7e171c29085ed0be20e346058bff0572152c1c74bad941204e45cecb59029a2142504c127026a0c2c504885096cb303c640839b026a2d921c6c29b071a0ae45c04b9b804a3d1a5c6c5f916452d4e5a9862493cb17cc1eb85ef0be20fb45cb8b2b07660bac4f24b719e8a018a5b3c007161a0d3c2f785ed1dfe0144017802d1e7a2ca441e4b61834e01425adc29116852d6624b83ed0536305a5a8cf9918092d0e1498b7e871b)))) (q (q (ReplayFast.packedGroup 6 0x91e2f685f10b0d091634881c78af62b0a0ddc519032e06d62ba8690833f17bc5ff8b39020e06e43e84199800e2bf42f485ef0bda047c5788107107903ae37686488013002409681b50012049402c800901ca17a40758247033e069c0cc8887179230b40218f9d180a0e640e981c7183a2fa42a5820b05ce281c78d4199833e069c00480eb048e03942f4830910a20e540cc839903a6071c1498059025a2ddc5c2824505fa06ea0cfc009048e00240cf8050848f04b40038b0d05262bda122c12d16ee2e145bd808b05fa3b7c104820b1dde2e020ddc3990bda011c3b78b91048e279a075c00901ca06ec12281a711fe075407542458376002407285e9033a18dc075c1bb0732001c58c8b0501d6152c593420387ba309a006c015001a0d220f6c5ed0be2081a0ddc009033203941c68886833f00bc2f785f11f2d0666004812d16b503ce0188e8c80ef010c0228b7e801301dc1cc8009176615cc1238baf07ca03cc0cc800715f22eac065829316e506665d48247175e011c5d58399174e09040038af91e262e8404582fd0332069c0e98f8b1dbd06665d58ba117520bf41868ed317520e645d385f3174608bc10581c110b903ce0048077073215cc1238baf0c860db45da400980ee0e6400385b70bde172c2df85f3001203cc5868c49183a0664616819f03a6179c1848be9045e0a2410581bb092e04ac62841bb91d624fc1558908833f03cc03b80090332001c58680cb185a0e6460e85f3033a05845f4822f0256082c0de885f18a1066600381eb161903ce004819901e6032c0cf41b59fbe2e520cfc8510256067a079c0f3061106660da82b901e6002400385ef0be22c24184819905f2275a0ccc0071d1d03ce03b800903320e640dd81d501e617cc0f68ee9046507b60ea814d04bd06ee0038b270256080a0dac00900ee0e640038b0501962db20cfc29307d904e600b834a81e7075476940eb848e001c58a864306da2c72048c0af1f4d002603b83991e26001c2f985ed01e600245868c49185a307404882e70a9603ac028802f006200b479e822f166a2ca43f640eb85ce0e6460e8c2d000e2c342f985ed03a616a45f4822f0b36082c4ab4091985a2f240458007161a0e640e385ed048e281c62280470b22165c1b38c43006601440d381d303750026079830d00ee0e6400385f30bda17c40048b19186a2f4c61180eb05fa0ae44ef82e3012232042ba85a913c1024601683990be617b412386f10b22091402881d3045d0026079830d00ee0e642f985f1033e002404882b9027201440e9822f036a09245ee8bfd0416092a0cdc161032102461868399038e3c4c2f98c1b18522f041f4808b05fa02440168051034e074c2d4859b0ee606ea048cbc10be2047c15a8b38801301dc079830d033e0e640e38f130be617b412381ed0b22165c0488009057204e402881a703a62144117825305da09140cd8317178a02045994317811601fc59d42ed87ca0e542bf42538be2011c3a48f19186509162f785bf0b923d04037811d1de2101406a8396833701ec31586ed0c42066c5e28be51676041c012821300bd066e59a8edc827317bc2f985ed0be200bc0168f3d00662ca41ec880d10220e4c405400998362f040048c1f0116011c03d862b0dda19dc7f181a703823c9c5f140918bda16442cb8247061a0e640e38f130122016c09c8851092e066c5ed8c750d160bf4045804704a608247a741ed81e61bc20cfc399000e17bc2f685f1160a2c2457e8245057207b417e824713be275c3788b150726274c1e68367162103ce03b80070b8e16fc079819905da2c340ea819f05da312403b8399183a0664173854b000e2c340ea8bc91dd22082176c19901e601dc00385c70b7e0bb458c81d5062e067e1ce819e862f0bb40038b1900ee066418b439788ce131a176c07701e6066417681d5072e0e740ea839a873b17cc0288011005a00cc1ad83d9098a10221cdc5c70b7e067e28b8637033d0e5e03b819905da0c5e2f985a703aa0c2c13242ed800e2c9c0038399160a0c2c124419980ee091c321819903d7075431b819c8333001c58e836d162903ce03b83991e26001c2f785ed01e62c346248c1d179231440ea83e7092e0664173868f0a961e945b38c45073e1a4c377862d00f601fc7748b3c833331441f38007161a2f241cc8643048e312c54d8c4503d6133c023807b0c621b6c35d84bf089e11245c480cf189d03ce03b839901e631fc61182b907be001c58c8c7f17a617bc2df85f10b92190c12384e718f2133c4f884bd13de118c067846881e701dc1cc80f3061606645ed8c2705720bec1f1419983320ae42fc83e305f62f72079c07707323c4c2db85ef0b7e17c43218317048e0e5c1cd82ed03aa0c2c12f82090bce0e74079808d17822f6c15c849713ea275c1578880873b17bc2f88bd7190a309424b82b905f6275a079c07b0c5a1bbc337864b01e60db463a40f3892e03cc1b68c1e81e70ae47dd800501e50bb612082ed184e309424b81ea87370f94794439789ce17c40238c1f18ea31bc5e782b9099e1d5218bc007160a0ae418b41a98196119203bc0771f1e2eaa041c5030c0d01de03b8083180a001c586829501962e22041c077180a020c6168239008a01545e4808b03520b9c7c4807b0c561bb43298677060606c412a85970b3a312c1cd840e8353) (q (ReplayFast.packedGroup 6 0x57418a41c983923342115c22b0bed0c86190831f0ba508ae01b822b07a201ba332c22b0bed198e04382370042082c0ae866183de19c432fcf670099196621484a48ca7057414181ef02f618a4338465182161922327c01d0499192e30784d28c9302540e34315846e0c52171c24105c5091600882448c87014c79240e780ae039a0c1c0b30305071e12081c68c7f12b4632463984763f8a0f3c05303cd18de0038e8a809b010402640ed80aa03b2031c05300c507ce02b81f283df015c0f740ef80aa03ba02fc05300bd03c602a80f08183010c060406180a601820fac05703e907c602b81f08c671bac37146318dd61ab2316c6eb0d9918ae37486808c531ba433046238dd218e230dc6ed0fa51576376855c8c1f1b2436346078d921ae2301c6c90d5d17a636486a88bcf1b2434e43198dba0c622e3c6dd0dad16de36e869a8abf1bd42af45b38dea1b422c3c6870d7d161635e86628b071b6c341457f8db619622bbc6ef0cbd15ce37385b28ac31b942d9455f8dbe16ca18cc6890631002e307800a8abb180c005424d810a0104126416b8bba05aa146c5d90519156e2f6855c858f17c416344418bae1102253c5ef094d12ae2f6855e895317bc25444a58bde12aa224c5ef094911162eb8444887f175c21f44438bae110a201c5ed0ac10fd62f6855a85171764145428f8bb20a3a164c5f105910b162f882c480ef0e2c03b43ed800e3d921f5c5db1d690fa62ec8e9287cf0c8c1ad43e3800e2c721efc00716310f760038b14873f001c5884317800e2c22180c007160509460038b00836b001c5864199825201ea047c29d014901ee0da807b1c2238dc6e38e2b047201540af81991bbe022c0478d4d041e06c41818314811f38dc0cc8ddf0116371c715815f00aa08e4022825119c206cc1808d81006a0c0c18a8209011e01ac30d81030dd2195c09f431596aa07ba180c3010731094671b81991bbe022c6e38e2b02be015411c80c71b020c0c082813f0cb21b6c33981ef0493082408e8f408333371c0628d811c56057c02a8e370472032c67080871df2185c376866d041a07ba03dc1b504920c5c18a823b00f606646dc8cb11a3a36f46d981b300a6083c0af81ef04a2094a0ccc291033109367b4804c8333015411d8e0919a2375c69a82b9010e041c00e820f049901ee1cf8dbd1a7e03146bf810b1c1233640d98087008a015400f823b1df2185c30c861b0dda1bbc374862b0c4619ec03d806107ba066412a43dd875e165c1fa840b1c650e7e062823b00ae0e7c6b78db9196234740af820f03de19c4374861b07190e7e062823b05720a441cf43b39946042c64e439f80ae34d46be820f012a042c0f881bb01d90c5e18b8314872f015404a810501d90c5e18b8396873b13ec00c439b879a102a1ccc087020a3da477c4397852238221cac5650bed0c5e12481b5062e0a4411d8cd11b72375c04382b905fa0e546be80c9071238821cac10505690c5e1488316871b021c77c4357879e17da18bc057047609240da8cd11b72010404382b9018a35f40e4801f012a013430b86ed0c9219b4076810303d9092612483158522382a124c1b505220922176c56d045d0b9e1738107020a341a173cd2b021635d2171c057057207d433a86bd0c52071c000805e84a708ec04582fd049d071e02b82b9038e03b2124c23b1c1236e402b82b90196375c04582531a6a083c08381f10cea1af431486510491094e17e808b057208ec12982091e82040c15ac13f0513015c32c86550db61bbc339864b06ad094e11d82b901160bf402b81f10cde1bbc32a80c7027e04146be42519e4219ba126cfb103e1092602f800101d9091e02b86570ce204fc0f78203820608247a041b5810606d2047c087009a008c721820900de0ebc1e68e51011e0dbc1c28e551c96394c22b8202848b005c0ca4203809a008c7f38e42811f023c1f084cf0c561bb4329869f028a093420141ed80ae07d40f8815d04123d446fa41c783ea06ee7d9864e836b38440cfc2951b3d066617c8e2681070a441498d9480ef00240978009025217b42f882f100ee3f24777811f04b616440cb8ecd010609142f44083801217c42f682f100ee3bbc12d85911d9a065c0da80090be20bc403b8eef03da003c12b8137000e01447454077801217c417885ef0b8e16fc2f68077010606640cf825d0b222b1c28c81c7032d067e00481331dd2091a0ccc077049217a2041c0770bd2002409b813302520b842f785bf0bda172408f8083049220f4594828901aa1194272868c8107001c745819880ef00242f8813702660bc417085ed048e020c016819f00ee15cc2c8825d00a1067e00485f105e2171c2df85ed0376002409982471dd2020a03bc07700b217b41ca84971f8a305c6138203047e057c3218595190a140c55a4083801204cc03b8137025217b40cf8ba517422edc5d38573165e08fc128859500fe06e4041419f801217c417885c70b7e17b4124819f037709742c881ba833f0024094811f049217c40998247026e0bc417085ef0bda067c2a58ef70c861644273825b04a620340f487e684a716fc2e48b290512094c06a8464833f067c5e042899f8a041c5a742538bde19940f48935049712dc4944249801204dc09983ed092e0a5460b4247800e2bdc14a8b02848b17bc2f68245048e17b4074831510ad) (ReplayFast.packedGroup 6 0x375c00e804100aa07cc30b86190c3a186c7aa857f00c205041d784c907e6102470f41f383da03b403e801d008201540268159034e389412f820900be188430d83ef0cd107b6076801d05e6073c126418d825200120acc04d034e09942d183871c3d03b608381291bad001603c8cd11c12384412080e71a6a01f407684bb1bea00746dc80050006069c310806100be08240ac8d7d031a387c1d78c0f181a01ec20581e58b4a17da0c6c03b06f610f470c4159800a18d404a8651014a029c0ac827b066e063401f8e1881db039c6dc8d35020e375c0858d7d1c22031404140e780f233446078c0d00f6039c0d381c31bea00dc15b40e780f601e46688db9181e382460680e71bae02140f280031c2203b401080231bea08ac70c40ed810a013430b861d1e1e03ac2bf81410266365404b864501de12bc3344003800a185c02680010006071a002c2b9048203ac7b580ed000a07d20f2c103020a35f401a806b0452303c60685f681cf01ec03c8e091b7207b40f28cd101ce04646be8095003e071c076815d0c9a37d47b38037044e013403780891c3e0f341c08e1881db0ae407641ed80f601e47048db90206039c0f2c1291c21039e6688fab1bea303c60682410572039c6be8f11045217da073c1ed0ce218a4010815d012a0a0c32980e702fa0824198806b0072386203cc07b00f2071432f419984820ae417d82b480f336e4704857d1bae01e469a807b0cbe01fc083815d004a084c02f86250c4e18a42bf817b053a04fa03cc07b1b7238242be8dd7033238446078c0d005a12fc6fa815d00f201d40468e1f026e388c0f280c701aa36547108097089603043208f4d0d1607ba0f2cc0d181e12fc6fa8d7d005206ee124865280f3303460784bf1bea01e40dd81f302ba02540148283064218d431e80eb0b0a0e5c0f2817a897f00b40eb82b7844e098431d806e837701e40dd81f39afa031c06a8d951c42025c34d86688377057404a82b7037501e608181051e823eac6be82091bea031c06a815d1b2a388404b866700f219a404b844b099a030432086471e9a161c0f980e9097d199e0f786711e3e030422586688407164c2c884f50955066612082b905f6066469a810700fe0ad20ccc68f0cce00b415c8095072e080c0e3864d1bea0564001862303ae0662347c1050ccf35f4331c0c7010515f6094857c8cbf03cc6fa465b83ae3eb232ac2630c7715a42fb457d9c22032c041420382ba090404a8029038e080c3294199814a089c13d818c80f7066403d8e0b052a04cc6ce4561828201841fbcf550ca90c860148283014906f61908348833306f40cc831900f50e3600e810704990c6614a81331b350c5618c8560841f13d428e41b38ac612aa0d8c2950196366a0ccc1bd02be08e40d9820f03de19c47b3808100b6015c0cc81b1062a0c0c14a8db31b1203141c680cb196106660de815f047206cc10781ef0ce615fc0408199020e0c0c09f41b3837a06cc03d8399852a04cc6c4424788c20d7a105c295019636220d9c1bd00f606cc099867a836706640de807b04160f7c12381b30116057c02b839906060c541048303006a06cc0458239008a01ac03781031de604fc12686570cb6008c7b786151e9209541a8850307ee15f41e683cf18b217da2bece631d1239b21ccc1b30cc6022c0af8057008a0c0c1cc83151af6082401b830300d601bc0818ef3049a18ec01183cd1b05091e04581b10606199c663803702be015c18a82090cbe0c0c0d8808b04720114779813f0cae196c7b786151e920954281857d0b2e164c67f420b833206f4357868f0d7206c4016808b02be08e40228693018e08241058d931e8201bc1818ef3015e091c09f8f6f0cb63d2430a850304aa165c2be8daf0d22163a35cc29503791abe0cc81bd02063d0410481b10d251a3e0de81b10d1d12ee10984ba837b36e40de8e088d5b0c6c22b835a8d530c6c1a2469f802e0d1a348c5650d211a762ea85f68d37133422581411f6a0302347c199037a057c09d802d0d36082434746938116057c349469b81161a4e02b8303062912d625a84b101823f54077463b9b0a0f8409b8d86801718ec0054691895613f40ca438d810e0e34026801d1a0d06ee07681bb03e91a3e08e806a8d1b032c33d4199837a01ec0cc86748d1708241ab806e8d130f3c037424f852a093a343c06d0d070a5411b4681852a36aa33fc567045d19ee14a8d0c8cf3031414a8ca68ceb04cc321c2951b150e6e1ae8da8849f2e4c5ca85f6846f2e545c983571b5507c614a8d6c8393032c6b641bd83e207240d381bd1e4e37d20f8c1991bae022c0f88cd10c86022c18186671bea00dc3378d7d049e082433a80231c32197c181808b046e04fc32d861504aa165c01b843d073519d6126865f820601aa127c23700ae093c18a867b0006197a337c105003e093221ec38506de388470e843d0cdb0c6c1a4439b8736387a330c15d004219820f8c1991bae022c03d81f10c8734d40838303041e08dc02b864300060c52335c567046112ee012815d00be3ebc0f741f19bae022c181866b018e365404b81f104123d04081813f0caa3bec25d80ee83e3022c1818237049e19e47a682b703e119ae6eb8303011608dc6be8105027e196c30a8249049d12ee0458303027e195c78f804301823bcc25d8669826e388a333c0570416))) (q (q (ReplayFast.packedGroup 6 0xc9c19285d2800700140018007003633640428dd90252016a00dc007000601ec00d8dd9011a38cc03f8d3f184200b40538c230bed006e00281b1000f000c002801b010a001c6d98129010500a61bf8dcc800f000c00d807d010a00140038d2b052204a46a640078006006c0448085000e001403d8029006a01845e880eb1bd9018601a8119018a1a1a014c003003600140148085025219d2014c01b000a06dc001801b011201cc03a800500f600a403080950522007c0af8045012e00dc01c8dfb1c860a0c329820900e2040c073832080e3311c003835700e1039e31a863d0aba1614198817c812f029c62380070bed01861488d8080530a44728401b8006001403d801b196200a468e807f041636ca014cbb1176600b401480d11b6602340758dd080530a446e3802d02522d845d98bb1097e36dc6b7802900ea06ea00dc003000a01ec030801b01ce025c64e807f0cf232f204bc0d1018e025a073c01b01ce2c5c1ef8035052a329c0628cbd011a33ec075c0a70bed039e0638129006a190c0468681049e029e11486888037006c0948133012f19ec03f86428037006c0e4408f8c6601e635a8498803700b45b081290266057c0398075008a03cc0f68079052a35b400d8095005218d4308855d1e920c442818509073501e614a80a680c3001403080790cc60562030c00502be000c039807500f60184047809701ce0a446c08ddf012a023472880f31bf606ac016815f008a00a43298321041218d403786110aba0f347a483111c86140c1ae83131c95039e0738095038e353403f8dde81cf35d403f8d06812f00140af807b000601d4030818d011f33843248ca280c3040c030808f05ce3eac04b8105035d025e0d58d7a811f01840818199011e025c0658c9c812f3eac06581ab198d023e0478fab033e0a6c076408f9a9a0a6c6864061820601e4047819900c23eac346408f8522025a030c0790206066403080cb03da023c33d80291e82082432940a79b1604146b640979b0204146ef408f99c20a6c653406181e2328a02dc2911c55000e00180050632000c71582910009006e04a83208007001403d805b00060e640db801b0252057c11f80e703de04cc11f8209011e185c3088f490c3a15fc30c8f55008a015c30d867b0c8600741c6810705e60504030826307e61a042d182950a0e36ba047c04d004600746a9867b06ea0e246ad838f1ac9006e09481b7047e011402b801b0c2e186c099815f1ed607bc104861d0afe001c3218097011e07c204bc133006a01ac081813f05e6098c09b80351db201bc08185690bee2f445c98c7d0282025c25a401b836e3fa4026801b014e089c037838702661a0a053c13303d9000e00180830009000e02d8005036e01ec002805b040608fc0af8057008a000c07381f505720aec6a6801d009a185c30c861d0c22186c7aa87210afe3d240538d81018a377c083806102820ebc26483f31ca210342d185071cad029e07580a681cf08fc02b80450ce23d347b38f6f1f8e01347a48023003a0d442818d531d12356a001c07b000a016c10180e7000e08fc0018c4703e6049c6ef808f1b0200d432a806e811f0254337801f020a013430c8721011d03be2b284aa81cf0bcc09380e7052235341c68dde81cf0bcc11f80031bbe19bc6c081f301cd000e11f815f00ae011415c800303ea040c3388f4d1f563d9c7b78fc71fd201347a4802306a2140c6ff8e891c05029e04a810b0aba03bc03080a709e60d5420c83330629080e11f815f052a367c15c800303ea040c3388f671fd201346c9801d1f5634320f9c209044e19846fd40e7988e001c01a806b00de040c12685f700460f44721405b800a01ec02d839901ce072614a8133194d039e0738133025208fc0e484bb01e607b614a8d928393041c32140e7825204cc073867a835f06ac6ea40ed8356364a073c23f02be015c02280e7052a362c0768943035e3f442bf81f5027e0acc30240ed826e36b41f783e11b5e1a042d182370815039e0738229049d016e002805b01070a446e3405b800a057c03d808301da016c0e48ce1042a0b8a0e4c23f097607240798dfa8393057c328829b03e5016e02d810705ce32f46ef829b018e362a076c15f01da3384328829b03d903b60e4815f0ca203b20ccc05b021603c467083b30536031465340f181da03446c040ed8536032c0688d6c8107001411f815f00ae011407680830332338465e82b905360a240fa8ca7028219cc7a68f071f8e03c4258813519f906661018d4d033234aa101c00500f608ac06382031bbe08fc0af8d81012a090412481ee848319c433986230afe0c8409f8dfb05e6196a115c19f0407057c0e3829b012a07ce0f980c7033235d20f9c1991b15020e076800502be020c67081c7053602540f6cca7018a328a0c6c18d0393032c0cf418d82be071c14d8095039103b603d8005047e057c02b804501da06346708c9d0572039c0fa82291e9a3f1c14d8ca7026a33f41f083ef19f633fc2d18202831b0a446ef81051b020566063819e81db00140418ce10536049c6534083800a032c041819e81cf040c7a0806b197a00d40828ca280f30a44670400580f636e4704807919a2039c69a800501da06346eb81ed03e6090c712807d003a056430c8f55042a017a0f9c07b1b7201e466880e71a6a0014076807d031a) (ReplayFast.packedGroup 6 0xd1e20f83468a0312cc28085af0b1b153477285fa832f17b42c681968a0312cc21e865e885f16bc21785008cc7047c08e803500dd19862f386ce8cbf12cc24c465b8ada01a4118465981a20c3a32ac2931be1194e0ba8d91052a37ca328cda3052a3852326c3fb09a519262488eb4890b12141aa464782ae0372322c25d0901190e0ab830a8c7b15e42fe4635867a18be2b986298bd210ca313c3931cf5189619d84328c4700740264621895a126a302c0f3061d161e259849a820f372c6f081071a9d15f60a8830a8abb18cc37c4551807201ba0b7c8ad0672227a0b6c16d02de174a23ac5d302de0b2a0d6ce7b08ea12bc35986c309a9056e0d6815b02f51436059828e89a300d428444cb8a1a132c2688dea8a1b39ac2678de88a13087403743c5878a17da283c21b02c607fa279c423040512fe2778500897700fc0de44b58a26069202fcfbd00bd12c61e7806f0ad61032021c0430c5d128622b835e893f153c245c2e103c60b1221ec6070dfa10662ba85fa87ef01a409143f38a7227121f0cf930dfa183c23984d487b30bfc1a243b985c23e921d9c48f0bd50e760ab835087330a4c6cb438f882611b421a4357892217aa15dc41305750d162368333896e3e4c26a83158c1e1bf215dc46d1f2610d435286f883eb1244272418d815e0a2a0afc0b5051503b62e2828a81d715d42fe40a781d61b64053860f0c0617a40fa87c308d6057c3d7848f091203b43c6415f83ea12443e140ed8f3212dc2098ea901da134a075c15f01d61c1c16c82d30eda1d64177818c81d703ac05340ed88d603b2075c0eb0f4607d43e182bb09221eba15dc46b03ea1f0c02a8059096607cc35a86b30d4a18c436184d3091e12243c68799082a3aa4076c36308a103ae0fa87c30baa17bc2fb80eb0f82016402b80ed0ace15b43df8781048606c636c85e7036103b6076872905b60b4439f8759015602dc07e827107d20b2c0b18ea30aae196400c40eb81da17bc07540ed8bde07d43e185d501da1f042fb856b057503b62f781f50f8617542fb831501da1ebc0ac838f0f0103b618a81f50f86016402983330f1a0e3c07687808667122c190431580b2015c34b85b304861efc2b382ba81d707d43e185d500b2014c2fb856b01d615a439487b70db21e042f3833306290c662b185f685130c8c1ae40a7814e07d43e1835706321ebc1448729014e07d43e185d5068a11e43d185ef0bee15b42b58781080e1edc3e0833907fa399a18cc3190e520b7c16b87070eda0e360aa835189ca04dc18543198f6e07d43e185d500b2014c1a885f70ada15ac2b387810f821efc19c831886af1e3421f85c31d690d460fa8ecf0f85029e05382890e5215b40fa87c30baa3b3c2fb434580aa01641ab809485130a2416d873e85130a2416f80af0e0d0c661fe8344814f0a243c08319065e07d43e185d500b2014c1de86970b661edc0a087bf0bda0ccc053434d807a0d1a199c2df05b61c1c05c873e86333a94144c33306320d44144856d06870d0c008834c85130d44199878d071a1ebc23c81f50f8617540298289072e0e62144c3330f1a0e343d7847905110d46199878d06a20ccc3c6838d0f5e0c6423c81f50f861754029805718c2355c71882250bed0e6e1e1840686330ccc3c6838d0f5e11e40fa87c30baa016402980570f6e0cec18c8c611cca355c71885f700b2014c1e485570f021efc1fd8345877208ac0a0431986661e341c687af08f201640298319068a00fc1a683c507a2359218cc7b706661e341c687af0e5211e41cd817906310e6e02c80531a660e5c702434586661e341c687af08f207d43e185d500a600fc1a28289078e0e665a585f6851307d43e185d500b20a221a2c3330f1a0e343d7847900b2014c1a2831d00de35921cbc039078e0c741a2438d86661e340fa87c30baa015402c838d012a1e8c2f785f706661e3402c8055071a02543d18053071e1e0419b83bd0d321a5c35285b31d5203ac3cc84c10816138a1c7c56d05770aec394438d86661e341abc3510d6a1a940fa87c31d521e641aac5dd1d690d4619d87b6866711042e181f51d6a1f0a198c5b707790c8620e844086330a3c39f43158f1a0cf41de4313897a1282188c6a308650b9e20e844285c717bc2fb42bd8bda17da146c27105190aee16d82d10e7e1d6415cc27105150ade2b885fa856b09742d442b38b8e154a144cc7b0bed09b62ec85f6849f09c4124c1fb0595090e2ba8550848316f42fb423782aa0c2a115c5b30d2d082e35184b70d86134a101c0fd094d07d629d87b683e712cc24e41f18d6a1a9421a41ef84ba0c3a0f6c47b086a10cc04f832f02460f6c09d83f109b103b607683bc839316d42fb41c781720a320ddc0b1088106c602c8053035f0ff41dd41ab84b60c3a0cfc25b061906660fd855a831b0b7c16e87290e7e07ec0bec2710589057e3df81410f6d056602c80530231050602c805701cd04fe12b830882330ffc1dd40f1895e3ee435986c31f4a1352076c33d0f6d03ae02c80570ac61edc3df80e789de154a053c7290ace17da04bc26d05d60af204ac415093d023609f83f700bd022601c806c81070eac7af83ac80f717640c9407589ea0fd2039c073197a01f46954073810a01fc64e4071805a01b2030c56d07b1016e02f83f70281006e27e839c800f143428885d2800b)) (q (ReplayFast.packedGroup 6 0x1f3c4b7897b035a25b2391c38b01f23a7437883ad063a005400880bb0e5a17c434e823507862044392873f05aa09ac391473f9f361d0c3d7873e8f6f15e437747af8f6e0a9442c472583c6042439247238e921cac16e8819103a10542778eaf0cbd0426391896f0fe625c43d784b3021204346bc47c3935e200c4bb87c3137120462f884e70f3717dc094879a90170b7440c881f035a205a3fec7fd05b225c23e7c2d90ff6201c0d687f88f6f028409e8d731ae20d8c6bb472d81f21bc42f881e301ca1edc12c869d0f9e0b5416e872c8f9f0e2c3e787348f730a9c3e547b781f21bc42f887b70f720b5434e87d385ba207c29d881c8f73039437885f103c60e2c3dc869d0f9f1c8c3d747c58a761ffa3e1c4b3027a0ba46f147c18676317a3dfc2af10e51ebe3d7896a8f731eec1d6831d071626544d7880312ee26e404a86b30d861ee23ddc40501051ee609e83db07e23a423dbc3c30b591ebe4b78973012a0ace27782b30d6d1bc612d86f10f451e9617782c68f4717c42fb82ef0f3716f416346f185863e4207cc6f100d203e43ccc147023d1e5e20786828f1f02841c7478d86763aa2378c6f10efd1e061ad85208eff129c2dd82e28ee70a74526476f8b8e1bec2fe472385b21c8a088c9710fe625b415d811106891c1e4b982a513891bc637880ff0bde1c1c2fb476d90b6028454b47078baa0b3c16e87068eb309ac31986d48eab055c27346f181fe3e54378474985ba0b5440d474395b60aac521474185422b6a39fc2ab15291cd64e0853b139d1cb640f82ad0f991c0619d84be8de31bc4380472b8e560b7416a88148e571fdc16c896a8e4b200c16c89768e470a94403472192e614ec4bd471f84b60c2238ec13d14b11c5e4bc82a513a11c264e689c71346100473947078542204a380c7f305a6257237ac47b08da269a378c2d9059a1fc202dc07f00b519e611d867880c70094031451f86ea147a346c3750d1914062ba850083eb054c0fa415b8042056a189c417062518fe05e863e8c73022c31c46ef85d217fa0f3c07d03cd012e02a80591766015c0258ba68ddb17bc2f88101002a17b41d68557825e0022114c5570792089421741b18452158c0d886ed0ace1c1a362c037032912c61d583a9002e0ca41018204887703f4254442f80de00441d443bb81fa0d5625385d1059508a60d886ed05b608a4378805900a60d54377872686ab1bc402c80530ad61bbc3dd42298f8a15ac39541b18dda1bc402a805900ae06c438484ad0e420d54217849d0f4e0eec34b85b70af21b1416d87010e6a1cac07e82290dea0ffc26b813b023e089403284b11b7d08a62568155023e08a42ff82e11f3d0eee0d880590e421bc402983ba885f06c4378805900a61adc2db83bb82b20eec37a83f10e4a13ac0aa870086ab1c2437685670e4212b40d8805500b20b3c16d87010e2e1cb434b85b70af21ac4362849d0e4603f41aa871d083a12942ab82c905c217fa1aac1b108761bc41d7842f0e7e1bd41ff84d308da11ec38f83550e5d1cfe0aa86628e5b06c421d85670de2016402983bd0e5a0cf438e472d80b2014c37883bb07e206c40ac86f5091a04ac27547098dda1c24390472583621bc4246872d0f1d1c86390856705aa0b6c38c472183620b543b847098dda06c437887250dea056434c86970d4a15e435887090e6a1d04390873f01fa13cc25384a90ba20b1c16582e10aae3e4c3cd472180aa01642b387210f1e0cf404a87a701fa13cc253879b082211b4219474183621bc40ac87350e121a5c358805500b213e439f856703e61e9a39fc2db00aa01640f987228e6b0b3c39a85670eb51cd616782db0e2d1c260d8870185ba0b6c38485670e011c9637687250e53055c272472583621bc42468725085e1ca2396c05900a60ff419b83bb0d321a9475484870f351ca602c805307fa0cdc1dd86990d4a3aa4243879688771c84393442f88d61bc402c8053067a0ef434c862d0d4a10ec2198285085d1c963c7856705b61c72390c5670f711bd63d8856705b61c920d7c05900a606bc37a41b18dea06c437841af8db2179c0d7471b82aa139a27cc0fd09f11bc6378877f0ada0b6c39346f580b2015c12146f18a6e1bc437a85690e0f0b6c39646f58de20b6c38d46f18ad615b43c246ed80b2014c37687430ac615a43a087350e7a1bbe0a086d90bce0ce41de46ed8e7a148c29a80a71d661d1a0d0c16103411bae2e7851c8dd309c4163458f8ab2163a373c33d097d1b9616e82df11ed1b8e29b86da8dbf14dc296854115c51a1e74c83750d0d1b7605082ba8db715142a088d6809b007402646d782c6064227cc41d094d017e27c8018809b01f402f804c8da3021402646cd8aca13ec1d183f48d9305840d246c78b7616d423446bf86c6340a35ec11500d91aee20a8432811b01fc04646b987020e1c72e46af8702315234dc51f19ce0de4679451f86da147a031c21700c51a4e17485fc8d2317442e284688d1f0dc41be8ce68d1b0e041c48e5e847f08fc7a4468b8ad617da344c07707bd1a1e1c383891cdd147e1b38cea8a37147c2e0851a8d0715b403483da8c9717fc32586fc8d03086c12f467b863a0e9a0b4c169033919e617c81cb04a919d608a806a8ce70cac2e9467182ce0802337c5d91d0119a624384e28ccf052c27345af8b8e1ada20fc5f10bed) (ReplayFast.packedGroup 6 0x1ad43168700855328f415488c4855b0fdc08680f90cb6096415582ac8f7f09a416243f7842a0e2c08680f900d2196c0f6825911010abe10a838b0756043415789b307ee26f2157c2150716043407c80690cb6096415781ed0f7e218a157c96f055e21c2401c40507551f0e16e87c2900324fc39f89468ff308541d5479b8f3629323e1c103042a17c43e183ab021a28323fbc5b50b72145a3e1c53b0f851fb613482ca8f87040c10a83ab021a1dfe16f88ee842b1f0c3bf856b0ad22b1c10a87ed0ad61fce16d87e28fdb0b743e1c77f0ad615a456382150cc3239c16f87f68bcf078c07342158efe15a42b58ac7042a179c40182db0fd9179e2b582dd1411085610a82db042a1dfc2b58569158e179c330877f0ad60a8475987ee8cc30b7410a45e78ad6179c16e85270fd5179e2b582dd0fd108563bf856b0ad22b1c1c58af115ee1f0c19e821901ce0854108866084330cf436a86d90c5a179c373821907791f0e1c587c30ad214ec75989888f8715a457b87f305be200452486d50db2171c35285e70df61fe476385dd0bd611ac3e14af785be1ffa3f9c2d705be1fca578c77f0ad62bc457b877f0ad614ec4774af79d6623da578c56b11de149c4784acb896e17ea563c4b107751fe629487f9067a0ef4292805d100d1fe62b4886b04ba1fe2561c26b0abd2b064e2852713952af612e8308956b170c7634a9b8526114a54cc25d05de0c22546c581136d29562e28ec68ce70ca43394a4f9d662522524c4f10b021532482c2d505b62412506c69d0dc9282616f88f2940f129c19483a8906f0a8441b49f393e627d64fa829d145527d6155853b144927ce4cc853b13210ab6156889493e314ec4b949ed8ae23aea330c6e70cc20ef24f3c2a710d127860f0807104691fe62c087f890f3096c0d587fd82520c223fcc5fd05c20c223fac2590b591f0e3fa87f90e930cf4753472b938214f443c470786460ea21aac2a9119d0446151887c821b03e408684050e0e139a086c0f913be1cac07c83550be21a744ef838b02220432383c12502520b22088c2d513c21d22086c355075a0ca42f8869d01f2277c74e810d05c204bc09982cb0b8a11a408882a503e104362f8869d13be0e2c16282c904d204943e187fd0e0e13bc08684151d5e1cfa4f2c5bd083d278616e881f050220624efc5f104b608bc11886650b7a275e165812f05890d5607c80ff06a91dfe07f877e93ab151c29788d08a43177c29049d38bae107a4aec4bd093123fe25b8a9891bb0b5416789d6913f0b5416789e2910f0abc43640f981f204243ac488185560ab4449486383da25c242fc5c701cd2176008819290af0a9452548519582211e29b8aca904b109400c43f7882a12cc39f86b50d661a94361847907ed0426412810887ef135421a813b013e0fda41ec2a512e920de152896a905f0a944b94829854a25c2159c9c5056626f2412c5f100d217dc07b85bd0f771eec08f41ed882a1cfc35a86b30d4a1b0c0f6481b8c0e1bf42fd472386761c8a405c2d30ff5042607c81090eb120162f486ce8eb3081c00b83ac8503105423d873f05021ad2086c81b0ff5042640b810901f23a741c5859102191d0e16e82d5103d07c640382d912f504360f181f10be23a0c2fb85bd0b6a04343a18759100a0b7441785351051201640282dd08fa217420a885f048520162da82dd108215d464884bd106a121c23147598eb20b74416475983c60b74426883f09de10543ac85528e87202c3a147bb82520b1a3a1c2a115d90436428810d132e266429a8990821b3a0c3dd810d100e14d43ff410d9d0604343a182430aea1b642e386070df6025441e85fc8e8714d44d5410d9366105412186d50db21a9430380950932043425e84350e86269a3ddc9b1100a270c20a84ef0aa61b5436c86a50c0e025424c810d097a10d44d2874388d6118a0f8c82503e21eec3a182dd1086211c41b824309de10543ac427d84fa18ca3a1c74305ba215c280885c90bf1b54140c6a5050210d242ec5351071215e28088408e870b743a1884c83e307c45498a950a6a2a320f8c1f115b62b3c29a8ad883e307c4405c2dd10b214d442541f1958e202c576873f082a11ec0f8482590a2209442b89b5137a14d44dd485790ae217429a85011355217628089b290af26c44e182b385661cfa428c9cf138214d44e6483d85c2039416348278af617ea412c98d132e14044c74821936e149c4da47bb85ba1eec413474389de154c16e86d90e8620fa40dc2d912dd205e2ea841e902b176c28b481194aa15ec527480b90ae028454947d3853a0a7c44d47cf829a0c2a3ddc8250a0220b23d7c5750b0227223cdc2a911ad1d0e303873f882a197a396c36309a5109e21385d28e4b105426c80948e4726bc4dc89cf082a11ec32f84d99d6210ca0d6c03f0691042607c872d035a0422188c6070dfa1bba0d6c3ad063a087412c8015002202ec2f883db03ca16f402882c7025204f609980d8821303e439681ad021217c43cd4109844217c434e86f102120b543e941098f7617c434e86f1027a0e2c0f186f1075a1eec00a80110176042209ec995135e200c4bb89b91382273c20a813d08f616b41f884d90d860cec18841ad8be203e41d6869d0e5a0ca43788e9d071608d41e188110e4604ec0948127058e171423481ad05aa202c3a441ad8ffa))))) (q (q (q (ReplayFast.packedGroup 6 0x105c73d86b50d6e181c31985c70dfa09a42a9848b1f251c2648182db12d1020e762808312120b5c384490992de0b6c484419b8076066a42cc4b30831173675b885901ca17c415480831d8a244c2e649ed88221dba489cec505ae092c384891305aa23a2384c2d511d517362e6870912f117362e689ed120e2424545891093db17344f682db15ca2b1c545c43d1f7127b616d896e92270c447dc4905896612dc54e485990b211d6762847512e60b5c4774859810624142f882a910b20b84163826905d2173416d8907122624244f6891090b3020c42c424b8966092a42cc9050be20aa414e870910b2173427785750c021bdc37c86d30962078c165826905b6241c48484170c6524167628acf0be20aa448282e1058e09a4174896f12ee25e44b689ed89de106420b855c920b3b1456785f105522b1c4f682d709de23ac47a88e9120a1bba4f6c4ef12de25e44b685ff120b15d420b86f70da61b843f684b08edf02c424784408e130b6c48945cd896627b22c7c76f096313bc2a7447585aa0b6c48644238b023cea041c08304f10fde062846684f303f459d85d101d70b2c4ef84b0810703f42ea80830bba108c25283a101d6085659f827881d717c423a87be810703f44ef80fd1676174420e8ec5058e0b8416581e3082212a41c580830b9a163c2078129023a027c1fb870901d611e410a470981fa12a404f838b01ce1b54352870908f210d2384c905167903ae10a84350d4215e40754215842a2a2a1fbc3e707ee1c22258c0fd096212a259fc0ad00ce048259ec995042a264a59bc0fd028e277c59b4b3b81fa277c1014b3789522cce1e4811e965311e419d86ba963b03f459946318c62114a392c0950b5e1532353cb1d1621179e1c9833d0d761c9435380e50b8e179c1654af185aa2bc2216c5f10f7e0b2c0098017085a05b2367c33d0dce1b3c2f4843308262ca2198c3310d6d225614e8894964f09c40c6447b89661054138847b164e1ad437c85870bfe039417086e8964f1a945938434966b09c4599cea307d12cbe25e86b109352cae23c820b84163aa2594ca2d05ae24a2593c09f05152c8e19b83fb08f23b0c35d4b1d8d6a1a9435d4663858e04a4331426f85ae25ea052c09f0239002e137800b01492c6614e8a348fdb078c3f64b1582a207ba588c41509352c3603781209613105473f4587882a161a582c803160725ec16b88f693cf0a944f3447f88fe288a580cb01137a11e44cc4b0188fe11f44c74afd853a0a7c44e4a7d94fa11e423f8afc94fb29f423e8b0094fb29f423b8a88960311bc5524afd88e629fa57cc0b1110f123c44384408aa302c42a8812095e3239416b896895cf23ac16b896e95cb23a416b896c95b7164428b4ad581720a2a567c4b70966266a088c11112f52b1e47982d712ed271e1c989c6949304a408e4a0d825a0362504c93f1f7224ca13cc27704f2006239fc2d50e7d27d618e83a88bfb0e4c280449f89e2160424f85fc93db12dc51649e585421fe24efc1371d5503ae10a8f9301d62aaa4e3c417097a10f424c495d85d203aa49dc41712b9242e04f813b02390fde190890b0a6e0fda3c0c5231d662b522e6c5db01fa13cc1dd83a1094e19c42c885cd0f01242e16d895691ff034c18548e795da14dc57348878b863b2a318c6310d6922062a0853b15c9218e7348e7106d2340a42cc2d505b62442425c56b083d0c8604183210e460eaa39fc2db12150e7625988fe8643020c1ce873f091e0c82403c2e91f250e761ce873f0755200e16a82db12291fe614e8a448fd312f42598aa48f870a7451e428185021efe10082ca8f370b7416d87e88eff05e4430473f81061c8e2eb87018ad2107a1b8c38306fa0dc472e4683897a2a8227cc5cf05890e7604185d709f2107c2b5839d0d061bc637288068d070e7404185d7083e15ac27c82dd087f0b6c3f7439d810613e415087c50542020c2eb841f0ad614ec3bf4321883a0c821a6c48d07390c8621f8321063a0d32333c2a513e10aa62b4869c8107020c3fc8569102d08562c0876f1491020e04187f9042a15a415483ad002e279410082ef05890aa62b486f113bd020e04189f5010626644b587f9055218d616b88e68553020c2b582a904b2221a314ca491dca07b2312c26b0c69169e31486ce81070854041856907550fde16d894a8503171428b4083902e020a07cc527138d020e3e1808301f2085440182811006199c29d884a8503199c42c40f98106085407c838b055e0fdc2d3828115b5169e2d3853b159d169e39f84b308f6181c35986fd0d8617ec4f684d287ef1c8c4e042af92760b6c4d742818502043616d895881f308541d580f9021a107c2de80f70595042623c86248107205c10a810910060abc27383ad010600440a5806a855f042410a83ab080a03e4086868300d20c740d6823283db16042fd41098f8608541c5810903da0a8415682af082a0d5416d880086ab13bc15bc60704d615ca157c2db127d0ab616d894e83db0e2c0f689c5136626f415984ef082a1cfc25981e30d6a181c37e85ff05c21efc31941ed875614ec1c587ff135626d439f84b303da181c1e186fd056e169a084c2150212096c1d582a9821a03e432d41098f86085415783ab055a0aa44248a450212196c12c8354855308541c5810d01f201a432d823304b205c43cd82a90e7e) (q (ReplayFast.packedGroup 6 0x3c405f82710c0226f2005c32100160a8400584ef01e202fc13885bd04d2263c0dd89a9082a14d431783b1067a1c044c041bb801603c405f827109de09dc2e785bd0ba203f410184a5095a0e2c29a858d137615c41408a8c81e302fc2e8841d01e211ac0dd40f181e20a84078855d00f20432078c41d0aba02fc13888f30b0e0b5c4bb841b04e226bc4d180b102a2047407282c101e1161e2d380be883b1074150800a883b02fc138855d00160a9420e89768abb14ec005841b001613bc05f82690ba201e42ae8b3b0c1e24cc49f84170c661ad42c38a088c1f01e405f826904e213bc005855d0ba22cec16d89a71366105c31986b51f72161e07280b11f51157603c8803017e09c42ae40bf8a76161c05f80790c030b6c4a344998bbe174c02fc4f700bd0c862f2800a841b106c29e8873135226742638417097a14d44dd872304ba0c844c08393093238ec35b820d10bd161e29d858686830d042214587817e01e425889bc8aa7005c0c844538fae114a258cad5001510760a885350e5607bc4e643b983c61b4c25843a18772135205fc53b0016106c20e800b00f206342c380e5074202fc16d8932874312cc4d383a11f720b8435b82c50b8e078c2a9458789660b1c16582e103c617fc37b86f90da6154c16d8959126613bc20b827c8aa7273c2778553095e0e4c2c389d0817f125420b80be8b0f1c8c4c4455d80f22c0a290c53713a110760058079031a107449f82db1365107620e8b3a89e328d416b8932893f28f416b893e856f06040c4801885670a94449400b80f2002c4a782b304e209ba140c7010e0e0a02159c0790016253c0c6826f85b62712005c0790016251c59382db1379002e593807909e209bc00588f712b213bc15985d10b7a2cec49f841504fa1ad437c880110b20e4c4ad870112410ace03c85cd127e105425982b301ca0adc2c342b3858e0b8413582998aba17fa005c4f1164e002c2de82690ba20b6c03c89cf09de2cec4d98415096618cc35a86f9093221641c989d10e022622005c26f09e22c9c03c85cd00160a5e16d89ce80170b6c2778079020626cc20a84b30c0203942c3800b0a521ad435b860705c218cc2e386fd058a0a5c14c849f083217ec0f18671139627442b882b30726262438085b916fa305423085208c0312cc16382e10bfe1bdc3518b288b9b03f43d2426f964e01e417b8079164e09ba10cc2191439169e2e88b3a87ef034c1fb426f900609ba2c7c56907b514a62598587140217fa278c079124e2c9c26bc2db133112be2ba84191dca153a245c92708eb0b5c51543b1854226ea19fc7f913790cd615282a112dd0bde48a829d11ed09e614e89ce84330a744c442118f8626ca05fc0bf09de043205fc2db056e2822005c9a713661d1c3a289cf0dea104c2578fb909de1a9c10886b5066a0cfc05f86a50c66002c1c74215842a1292108c6310935044e40284be8107169c37340798422173403c80831282044c16d89b4822701e40418ab3042209c475b8b3515420a2c072811313f60e82108c079010628fc762829d136901e604180791d8a26e4108878115b20a7c0a881ef11950846041807914863b1414e89b880f33adc13c808305ee3b141d8807912560b6c4ce407989de105c25e807915f2084203cc41705b624641c9827d00f108464768981131e0e4c19e849904321ad4073862d042212fa17bc08304f217c41548ec509de0ec423a82db12560bdc4a2447593763acc29189b6876326a416d89348743105c25e8e950bfd0bde20b84bd03d909fe0338122842b03f41d0821484f303f4245827901061cfa13cc0fd010617c459d82790ba20aa416382cb05c2078c76289bb0aea163a125c1770efd020e75b808283db09ac1254083810607b4762827f073a0bdc0a8830b05c217fc37b86a30d660ec416d894b125a105c13586e109e2293a1d8c99f1f72039408e809f01620e3c4c842f793560b6c49b427f956a2cea0f6c08303da3b1426b84b304fe054418582e10bfe1bdc35186b308ea0b6c48f892f082e09ac37084ed12a2176c7658eb5124a11ac19e86ba84ff0bdc13f83b085ef054418582e1096617fc37b86b30da60ec417b81ef0a5223a431388e48a5305d4108886b0726039a26bc1ed1d8a020c26b84b302a20c2c17085ff0dee1acc23a82db125e105c13586e109da3acc4a8447593463ee40728ebd08e9135e2f882a903da3b1404184b302a20c2c17083b104fe0bde29b88f504223acc17b43b182a20c2c17084b30bfe1bdc37e86cb0c1e12fc2f5846b06f2134a125c55d083107b630080830be23b1412582af09de14dc32682a90e120ec416d826b1d6624e40f686f713da1b821d8c8eb12fe3acc4d681ed0c52160437b86fd0d961b4c3078529096221c410881ef097e04ec1d884d68e13092c0a8830b03de0b842ff86f70d961a8c38482db122e248c43081770dcd1c264cd898d12fe11b43a4464d93620b6c49e424b84960b6c56746018106173607e848b967617443d24475934626541a2890b05750bde17b85750b021ebc16d895285ef12c47728600810711d42e68ec501063adc245864d09660b5416b8ac715ca0e4c3148e7b11e2181c35983eb0dfa1b0c2358f9305ee1352326caf1091712cc384848b120e24441c986291cf6243c35983eb0d8611ac326448b85b62b1c57284ef0726) (ReplayFast.packedGroup 6 0x12cc2ff449b8d1a126c67645cd81ae048a2aec55d14550ede1db8e39060637822d7c9e51051169e506811a8b1b05540914439882a10e22c3c449026212922c0c1290ae704bc08f443b8fd210ec55c456f8252046a2afc207046515762378a3483db11f40f643179efa0c5a294c5890ab5109e2ef84268a1304dc1634297862e3df400440fb81f60a5a279c163040913c6097830a89b31ac40f940c1863a0062049c0930181135e12d82348983005c097860d001112c62e8828a893f1014037449b86ce33d2245c8b308f2233a239c2e908e5121618d847a88ff07fc25540ab8156006223dc27304ea006223bc0391f0511d617482eb10fd11ce17589e2887712dc54f4437941e1604505443388f211cc4c5442d828e048a211c06907ad1076057828e88232c0414e8411145611e4522441188fa11fa1dbc2f905f6376a1d8c1cf039606e46664121823e034c090436187f60d821d4c4b316450a5e21584a682230a5c0884361866e11e473342bd85d214a2088cafd02210a5e15089e68503159c15e414b88520ea205fc083017e002c23581550846139205fc083017e002c235814a817f2c9c05f808308fa20da0f6c477143d02fe5938b050baa03dc05f40db825a036a0a5c0b102a6052c052c12d0239020e04181ed014a3af4096814b8162037205fc00b0be2277c0a580be82ef05e40bb886684ef054c27542158b8a3ad20f6c00b091a020a0ddc31b06c1044e277854c821b149c57540838a76020a073c2b71d3502fe0dd811e8107002c04185d104d216f413880e7017e1c0413b815503da08540868113053e07bc46f411382aa13bc0898415067618ba089c29f03de2312086c989139e26cc19e84ef082a18ba05fc08301ce16f42f883b904e202fc0f68521021a002c14b811283db135c49341bb8bee0f3c27340bf84e216f413485d1001617c413b81550bee14840dd81ed021a002c0aa84ef108e02fc2af85730d42181c21a809f024604741e780e50c421c6a0f6c0fd166612920ddc27114fe2a540dd8a81017e12f40f641bb8ba206ea13bc271160908562618202837703f410a40e7801617143244083810609dc073828112b20ec40dd4281876e09dc04180e705020ec607b83b08503002c14b849f0bce0a021dcc56f0bed0ede041827701ce002c14b8927152a297c540839308220fc419c83b70d3218b41dc84be8823104423a4297898213ca13bc08301ce2c9c13b827d852e256213bcb2704fa17340058277083a1014089c847067614dc089895b02f2274220ec00b082305543094277801609dc00584230e3509f6208827c8227044c35d427d84fa0abe29b895a84fb0b5c29b8a5884ef1014075c537152d039e242800a814b054c005408381ce09dc075827d055e020c5578a771592104c19e84bd08661a84358849b01ca0ec2041c00b02aa13bc0c680a50bce0cf449f8a9f010626ca052ca6d14c6262405f84bd01490abe00580e704ee03ac0aa80fd055d09f6073827701d62a5452f84ef0762039407e8a81017e39fc35a827d031a26621d8c00b02aa0abe3df82cb023e003c284830e81d7122c075849f0502179c0dd89588503248416b8a1c81d703f4075427784ee03dc3d242778cc6039407e82771d8a0abc20e828114660b5c4974281882a12f424d86b50d4a1aec19e8af1143509de33180fd1d8a0a0413b83210bce2bc450a4321943e0a744c542778cc6039420b84bd076212f420b82770622126a13bc27712d50a061408a7b125229844cd81790d9d0a06277828108260c8416a8ae68643285c312896e8503288414e898c8107104c0bc808281cf002c14080e702aa0c8420284e7084703dc4ef43218642256416d84228643039c21683210a6e2ac2052c27d04d61ad42b9849b0bd20394052843486430634190857512b60b6c4e841ed89de2a5c0f68998885b173442340e781ce295c14e8423831a273a073c0e7082317c42b4826d1609039e073849f0822296416b895a882315d419084f081cf122c00580fd0596078c261814b040610ec08e84110716027c07386d50d4a0cec21b43b982e205e474d899886ab149c7598ac485030a0407b800b02aa17c434e811f079e1244275428185020d542f882a9083a0ee42ed84230a6e255a211c41508460cec0728433058e0b5c35082e1102218f21dcc41d082a12542ea842d01ca108c1dc892e8847105419d843305ae1a845978a32883b28a416b8924877312f41d8c33b09b2126a1aac5f105520a0429b8ec70bb60d54498842306410d5616b852714a10c8625e82c10bf6039437b83b905950b0625e84171d2a17ea140c5f105520a042e682c10bb614dc2938ac48583192400542818be20aa434e8b3705020a742f882a905020b5c76288ea850314dc51d4277942628a41aa8e7e83770b5c52b40bf882a105c53f40798b5e39fa005c00b017e01e4569827704e206ea13bc00b017e01e4569818d03770a844da40bf83760a0413880bf001609da140c1bb017e002c0c6827782a20a84153887503de09be2a089c2841b0a844d541bb817e002c0dd80bf001603c456a800b017e03c400580bf163a0a94512847b147106ee13880f1854220ba05fc00b00f2253c13782710961002e03c80bf04e203c400587411371002e00582a10375002e0dd800b01e202fc13888ed0b0e083441441bb80f2))) (q (q (ReplayFast.packedGroup 6 0xc741a446bb8b121aea328c1c5039e330a318c6310ca113a60a784e88dd7053c27246c5852a334a35cc3791cdd199e2488489098d003e0078613802e0d2228fc5c50b9e145a23ec3750d7111662e286ea884717ac06a80ed81da3b1a1cbcccb0a96335a155c185083907f62b5869c83af01b41194105830a08ba075c3e9057200ec0fe40a3820a0a8408282830556027c2ea85d70bea176433380a3061e28d45268a2b0c260284522881f02460cec075803703ae31741cb8349002e1b14211834283af175418785f5080216b452c40eb8baa175c5158a4d0676048c5fa8beb00721efc1b68bee8147199c15585d50bae028c515874903de03aa051c1050556027c05084590146075c06c851f014a11f228fc09f03ae036407181d10b7216d42eb85d908ba14743d78123044e00dc36280170692175428f87a503de1b7c574451f8676200428f8ce68f5f17543d7852710a9028e082828308622fdc22c80a10146199c155809f1776069c3e280cf049a2bfa3e2c0d916f2075414a8bde88b304140508283055610c404f85d50f8a0a7c30985d50fb6233c091882917762fdc5fa84cf17f23ba422c48298bb220a23e2c29f11791ee677480d88ccf0a74082c2ab086217542ec8105134e1ee417982ff0ccd1ee62ea85d9020a0aac4bd85d50bb2271429b89d103de1f12333c6670baa17644e28bd917aa121c4de840113a21ee412c87c58a7e21f23dcc5d50bb22c12333c5d50bb217d4187897b0f72199c24389bd080216b44e8466798720c0c5ec41058556041418785d90ccd1ee65ea8303186d041615282ab105e04142ec89f0820b0c2c0828257013e1764097811d1e821f12082c30b013e1764097811d1dd204143dc482f855620bc273809f0baa175c07180d9106f030c249482f855620ba22cc45901b120be2ec8137061627c23fec2571dd11f1608287c485f70bec17c8bc28f832bec1818b0683cf3ef40f342ab855617542ec87c1106e269a3e0c82f055610c42fa85ad0ffa0a0c2da85d50b7603ac42180d70196320c61c846717ee167c0188ae90f7e1f02421c2830bea16b4421838717ea20061c0838706ea31744008c6c908703ac2ea8b1b160e2bfc2cf8ae906760db4587880116251ff62ea85d910910aae2a082ab105e17d42ec85ad0a76270a155c54105561ff441785f50b5a14ec52547fd905e1ff241ac157092520be218882f10860a0c0668129106a25945bc829317cd210e1418c8317ee03cc1c38b1e905f211c42185d90a7615044e1825d105d216629789be908f17542ec8847109327442ea85d90a6e2712423c5d50bb2210c12c825d1609210e2ea85d9108621f4422c53f1389210e2ec82a70a7621d241bcb1902a211f241ac83518060a545c3483585260a445be4829844e063a408c5d90062064c0b1818f0bea3ba40798230900b0f0c2054801807e1efa3e1c3cd068502261e680888f5f17542ec89c50142213a3d2c5d50bb21dce3b989c488fb17542ec847c8bcb053c3d2447d934e17542eb8a7f014220d2218c4310bca11f41c4837d08d61ebc3e147f9806619b23e1c7f903de1f0a3fcc46b0f011f0e2ea85d70bb210423dfc5d70cd91ebe3d784c509c51ebe2da85d70b7610141a18b0f0f4a032c26f846488fb11f4075846b013e17542ec84790f5e271456980a1109e054c275812308160f0c1e6806105591ebe07585d50bb214dc4e88add0142216c0a987a5898a1392075c5d50bae03aa23ec5d708fa14ec2a08a8e81d703ac54847818b6a16ec095812708c9179604f85d50bae17642f289a714fe028441a85d508d6175c53e877f82a61394371c131023910c637184310e911b8e3a4847d0dc6175423587490bb221f405087db013e11e446781530efd1b8e29f86e28eff048c77480e28dc711ac3a4809f0baa175c2ec847d08f20e2437189c515a62ba4050884f02a6048c2758ee9080a0d0c58747498baa175c3a4853f0a8e2a423a4c5d50bae22b429d88b28df313d42ad41fd83f607f40c8469f88ae0f9a2a7c1310891150e007869e8a1309cc74d446d82621422229c4131f2612dc2368452805b00b4037453d806e01ba29acea708263ab2298c5750a9d14a627a8528876b162403a410f85d62772085c213076a1be2082c105173e043c596410582160414598420f8b22083c2c945258a4a19f2295c8d710fa05e4433417382e605d44e245258a62149446a852b11a11496292853511b114c6298853d0a862b8233ec67d11ae14dc470467d8a8a14fc5744143828615fc33e474582da07fa3a1c05700aa34523a0c84d0a76216a39fc2911b191cae2b3869c8e530a8c14f897082cf059c0ce4723854a0a844b44139807e04e40ca46f98df2248448d8ec70bb6149c48e471b94aa3a6a384c47b003202a4145470189ee0d6428e46f98a76246a37ac5ef0d391b3e2f685650d391b2e05a828e8d7713d428c46798cf2210a353c3a5089119e6293853b108a3acc42441db9cfa076a331c5ef04d9193601f80c08c93294c14e89ca8c7b0b1c2de841f0aca15b475546338ab216420ccc4f50331114620984508c630a4c1488d988c5315ac12d85a88c4f06640fd84f88333159c0cc41f18e8607c2294c5630a51018603480608c4b15643ac40638102018a310c23b1286185433c460f830a3a6a300c18507d117a624687288bcf) (ReplayFast.packedGroup 6 0x2a6443282df0fa90cbe29d854711de0cbc168886491df24ac55e48e78a7603c42a3853b11ce2a6447c48e78a760a8447388ee91a3225c2ec81850c0204144688e9a92571d1417849299d7e14ec15282d113b5239e16888e680bf017c28c48fd8a8e14ec47cc2a110e91aee01b803b0245130e12b8f4a88c30aec45d44538986139a041c5f101050d1615d8453068a027c23045af8b5e23f416982df11f11a0e3418ab281bb03740708629805e0142294c5290b121aec3148e84921b092c43844218bea16b2117c22f084208c247ec2d90b5d239e29d8962919714ec4da4101903a0b7c486409b81360402442c2d905ba25ca24cc2b904e23a6c0c081890bb217c404ec09d01521262212c42509310ad62c482b48a7b054c091868b0c7614f2412c0af01b91116034811e83db0a940f64421806e064a005c8f50015062e01f84208017175c005405d816a01740c543478172071c2228441007e0d1a409c12f14912026058848d0efd020e3458319010502fe46c8809017d203e2b6869c84ef124413b413f85c204fa119c56d00d208ca353c18504ae0a3c32c81e089f307ec27c856e877710ac3538018840702a407341f78776080c0fb842a815702dc055473f8042093232ac6550e7e363a25fc56504d912ae069830e838f02e425581c680170c6400544b18ad209b224ac495074d120e03488ca88870ba41a24341817212c422142b7852a3682120c5f10ace0904124415f8f362bdc477405d82be0a3c13a82b700ba0a3c0af85d1122a06241a088250e8a120c2a082d3120d120e25f815f0ba20d041478189122a2094241805c8e8b05340f74483891e0b4416987ee86ef164c2ad418b831612fc05a815f0b8a3b2c494828f0bae064400884830c12083e1bb820f0a660cd629f8ae2841f235c29388da8317057c13a8929016a0a3c0c58019066a083a34cc0f302520362107c15f016a24542e28ecb041e18a433e420f816a0a3c48a815f1e4e083c099864d829a0362107c5d70c1206842e2871f041d18262e785c50b9617440b4851c897f02d40af84ab8ba211021dfc60906110d363a284aa80bb0d340af85d1016a110c75c80b502be1714765805d122a0efc502853f11150efe75c80b500ba2454153832f8a76221202ec0b5051e00fc0af82751252017400c80b5051e00fc0af85d11d720d0441288fd05be203a02ec0b5051e00fc197892b1d72057c2e28ecb02e209d42e889290a7624043268019068220944f4881307f601741df852711ce1a64505862d076a12fc5074825816a2c340a88123025a2092495ceb902be171476589fd0a7627da494c27302bd24962fa85a89247035c27345218a42270a490c5990b3e38fa488c3791ce9239e29b8a109103220447348d593220cdc4c146db959e24444d4467d8cfa14ec36d854711a9074e01881d300a11ae61b386b88abb07b42ae491f80a6016468e491d854a238248dca35097a28f248cc05700a6016469f4891923228d4153889092330a9415188bc885710ac2148018912f225c46b82a31499225e15382a5112d070e0e186d0922f159c27e81f90ab519ae0fd866a922b0614147491394ba0cec5384911897a267232ac2950ca91f7e16787de90b739dc2cd8e3c84bf04cc093830b04bd1c8e02b80531a7903a62e285cf0a3101e620b80e900f1188e0318f231e85061e01f866c82ff05fc0c3801880fb01f431145218a76148210cc72304311c7656e871d10b5242e4e182a115d117fe2e285bd0bfd242615089c2920f14ec42648d18b8a17fe2e585d102d90bae17585fe8907120c1ad48618a8214ec568473590121cd2423c5df11a11cae2f6872a8e03177c38044d78ad6135a1dac56307691d0e029874288ff158c23f43858ad6157a1aac53706a90dde29d89d4866b0c6c192844284230cd4108436b86ee211c1b9836b06ca33aa1bbc861070a0dfc1bb8cf2870b39741c28ce690c3218472f4903896e192a47ac56b1d911cd646c800a81f3270407c873491e70cec29a40f99d6603e2476c35311d312dc29a47e18ad6096c3f084d691cb16b41f8864a91b315b420f486190c239ba309c03f0c26065238bc717053a0a8452c48a38b260fd22a6c4e10811085610a8e9a80f30e4c03c854c904b00b406c48098aca107a3f0c18f032615ac7e545a18b4217da2d7c5af0fc20b343ef45af85ae0b44404454f8a9e04020b7c5af02de228a013c01d004a009c662416f866e05ba36fc03d037916be19d816e813b0274412433f8b5e0cfa297c1b90ca1043636f810d0a7614bc570410d8dbe2ba436f810c91a7005c0ff43198bda0c62468c4f706b2145a465c56d046921fe4828ab690c3211c1bd8cf490bf15ac2b6840a893b0e4c21e849c8ba7095c18740a5814a03622b7c56703f612aa217c12f0add0f0e1e1842e87b715b41ed45858b0a187a2acc559040d0eb624a83ac8a2b143c28a85d290ab058c10d82009093168c207416d82da081a230c13b017a03621aec01706b908ee11d861a85fb00141ad425388c20f9a0a1c25305fa050a423c84719da0dbc733484786c60da468041058ad60964082484385d20bac4ed410f85d2043a417c45b08aa174a414ca2b103e02844bd48018a260d7a3e2c01106b91efe2eb87c2817700f405d47af91a614ec46f47a584b217542ec825b022100e601c87be8e93)) (q (ReplayFast.packedGroup 6 0x42c71a41a181d601e4147800701a2174a03cc079000d02161d18012800f03ac00383e911de03ac00381e101d614340038e9b08f609cc13a85cf07d20a3c035825703fe006c0ee871b034a02143ee81a106d60f9c2898402810b034c24984bf0c86102c09b84e680370d0c06080ee800f01ac2ec831901d60604003801b029a021200dceb31211001e0a6839701d60bb40e8850d00d617642498835097e190c0dd834301520a1c086801b0bda0bf42e1840b08fa0f9c00384a508050bb603588f901d6143400981a11d8e1704759890506861d242b288a28343101c42486cc81d7068407541b39cf229e454b836115b903ae075806b03663a6c1f4871b0b8a14a410741b3829a03ac17680a9016601ac2b181ab061e0c2c1e585a30b120d7c25284a1036512961778506836706cc27e819089431d2423e43cb8dae0dda075c67d01d61c6a0adc58502b50d6e2b386330746075a075c35b00d603ac471439999de1afc67b435b86b619f21bbc01b0ab50d6e03585eb1d8e3acc2e285c10516034c18787e50a0e159c1bb431f81a20a3a158ce67070e33b2039c03d069101ae035807303370ac403cc0f3077d01ce03585d903363a6c1f485c504e63b1c03981290f9d01ce2e585d1035607bc1878073033a124c297835b0c760d0c23e83e70b0e083c07485710202235c45e87db11be222c45388c509de01e20cdc06b05da1d140cd42ed829a06ee09e830a8337053403581ab00e61764035830f05da06ac0cd835b063e00ec27384a103750d6e20285a50bee17bc1d58688863f01ac0d5830f03360a1c01d85d907320c7c1f3835b0a221a24002431f80d60c3c0d5803b0336176418f81ba8733146c0c8801706b50c7e2d285a30bee146c1f3868885db124c035830f1d663b1c2df81ab00760d7c17681bb837611f2176c5d903c90aee14a8da485630a3c01780d103de0142148c2b1052a0a446d042b18732384a0d0cf2705d901ae0d085eb00d622020ddc55306910686035888100d612447598ec70b8a0a2c04f88ff05c2239c15d408589020c1c249868280e71a0c0dd830680d7040418f8e9b051e02cc03580d100a2068418781d5021a1644074406b829a0bcc18f81a1051e02cc74d827304f619f40d381e103ba0ac412b86710c56160c0d2806b0cae18741e581a70b9e171417984c90b222b6c1f3848500e61a9c6608cb70a9632f2039c145010a01fc0398ca10a96326218fc4a5031206142cc848101e607443ee81a1021a0bcc0ab8643027a032403584c904f6069c15885830c3a18ac32b860b0c0a0c6c18f80850d4f01f41c08d268c170d6c302c5910a3516660a686050b310bf617e851c8b3306841e544a5834219f21e5c493072f1a0c18542ed8c520a3a0ddc25f01c1068617982ed07963b1c2e28e9b051600ec75981a10b1617ac47c80d3061e3eac20786a7120a06ec3a48855072e12941b68cf90b32182a1cbc1b9072d24161af847c8d4f09ec35381bb123e073c00e89048d4f073c353892087973c9c1e5492986f60dbc70b4397872e3342484c1a503bd0bb647c82ec810b02140a249058562160c30e86d100fa242218fc905063e01fc0a246a78c3a160c158469b807a00fc14742ed85da3acc0d382f304f6143415885830c3a17ac76386a70b8617142e0806b00260a2c06a840f124224a41f3869a92530d7c196492180fa0e1c1c08d548797085406a828e863f325414a8c9685db3acc0dd8343034e0bcc13d850d05da0ac403583490b060c7c18e861d079512966828cfb0a96336a1e5c2ed1d66069c2f58ec70b7e171414580d511fe0f2c252807d123f0e1c1ba8d5c894b247c09784a4923f131c177891f10fe33dc1b68d02923f14b429b894905a227fa484cd2d06de34a2482cca5052a32d21f1c3e3073e0d8c1ee487f920a21fa483c5cf065907a60f4892685a7213c1698a0491f31204248821501e61f721e5c3cb0d3921fe55184bd10fd239e29b852d15bd2066068860485772b6455682bb15251f96130830e870b01b41c247e392de0b7440c46c985e20022238c2d905ae1b2423887e481b7054c0578123023a00b406d46c985b20b5c3f14669891a0e32101c2710405002e2f8800a865f0b4419744bf8bda12fa2c7c4050b1d13162628668838700840e1423b80aa247a020c0411db5022e045823a8287022c0a146498d921922176c60f0c02061412b85ff05d9234619685c30a39004e23d8012911321ec167888890b704bc11b483d9242216a073c575159502960a880a480271c2400980e68fe3089c037420384060ae23eec1570c861a0e09980e08a1b0624286460991a21f7416887f0873b0e7434140ff81fe129210dc21b02f916f62de86088d930a8441e40b784ba078436481de815702dc0c481810155151e12f830b026e11a205bce9b051e02dc23d40ab88f602ac14542c584e20fa42a3827107d23a8416248e385de05f2468c2df05a6238a0edc105030a09640ed447d88fa1a6a432c3170619215e0be8547825e3a8a197c2df05b61fc2080c5e3020219f429d8541065e215c3538908865f04042a0853b1212150429d894d0a7615041688a03164e0b7c4834101820214ec43c85e311a203c2080c53b065e239c2a38b270201151e29d832f1251040615281008a7b17640c680af083a172c29e432f91ce151c29d832f164e) (ReplayFast.packedGroup 6 0x121c24885e080e311c416b82d90fdd01ae035800707d2080c00b860104e2176418c820110ad01b623684e880d7001c75c8343057201ac205802a80d70354205847c8027001c30085d900260c64162405b881200aa012c3b50589004e003820305723ae413885f10bb2004c012805b000a17741af405b880e0dac06a8407068600ae1b886b91cce0db472f4025821a004e0038eb90572080c13885f10bb2004c2ed83eb0686101c002801b81aa11f2009c0070406126430083e91d720d0c203849314fa004c0d081d300360f9c21480fe803713dc13888d10a360e9431988568027001c75c849914fa124c20383430006080c27b83e90c0209c42f885d90772131c13185f70026074c17e80790a2220f443f89111cd5004e05481290d05001e0c48185000e08540c48185122a183c0038eb30321001e0c4860f0b9619bc0c48185000e09642b589e0800f06240c286cb00060bc41a180b3000e04040cd810d0c1e09cc2e285cb0ba2061428685d904f6140c00d80131bf1006e038801a802708240d3806d040e3524714802502ba05ec32e85770c22186411f807d1c1e07ac66e4007800606240c286cb122a03bc30782730a1a159c009820f021a278404d805b0ace02cc1a185cf0ba20bc40158075064601ac2058006805701b42b381d7013602cc1a184c904120bc41ad832d0816053c26286f303ba0354015855d05a6071c17f8ddc80e301c40f0405b8ace173c2e8805b00ea0756191851e80b701b42b381d701660d0c264820905e20d6c196840b029e131437981dd01aa07b4015ce471a9e37f40838de10056016a077c1890c1e172c33780ee8303124c53e84c70876396a077c189030a1b2c3078273122a000c178850d01de04041c284730686101c0c0819b838e075454841819c8a06cc73c80d30e3a3772077c1890c1e159c2e5826c8167066c23940858a1a021427a80b3030203ba12dc1010379083e1078012845b3b1c2b485bf0d39064606a8426816717b41478e9b016617442e285cf0321083e1d2842b0b0d03be0ff80ee83ab0cdc19d8a72838f0ce419d8a5e837b2814168894e82d305a4493419b8a76210a0c8c5d9010a15941a64189800616ba0c1c36d06ce39120b6c165058905a616889ea82cb17b41ca410f9cb233941b78e4e81d7043c29388428187102400340a984e20b1c096812501c102761d180ee80bf13ec201403192b60b44508401b845a08d42b3816c8007000c0cd801a8007006c04e81d30062000c75b80a90516017c23d40a98036206404ec0031d6e006c14780d1061e3a6c00d828f005e11ec00181eb00bf1c04086401b81d6006c240801b0006017c18284870186038203bc2af129d017e321801b8036172c74d828b000601dc05485ef0b7e17b42e4805f1d3a0fdc04e88648153097418b8abc80ef000c75b867d0036172c1458e9b007617bc2f6801300be0c7474e840f07c5017e00483df062e259403b401b80063adc02f84b1003601740b48165081e060c054867c8307062401d866d0305062674d8361081e060e25581d482cb006c001816505160d84207837d03a90596001801b02d201740de803b0cda103c143803b03120d642ec81830322059441781d4837b000c1ac83ca831317640f0803b050e06040e3850f03bd05a600d840f02d20a2c1b0838303a905a602f805d003605a433e828904ae3b6422081890cda103c1ea41698036017402f80030bb2177c1ac840f02d20f2c7d5803b050e09840de83da82d3006c00185df00ba17640b48e9b0dbe06040c4845b03a905a6001801b06b2143423d409d84b60d4200dc09d00361d14107409d821a006e00185df00361d142de828b1d3600ec769809d02ca147200dc0030bbe006c12f8169051600ec04e816502c214720b4c5bd0037000c02e801b0302062404e828b08b225941df409d8bb20a1c04e401b800612642ef828f1d3617442e7827504e60fdc0598169081e0ac412b81ff08fa147c00d8590856304dc183425f8b7a3a6a02fc05f1d6e000a02fc05f080e000c12f8425072e0174220818103121154158845b8bb220bc193870888ab000c143837d056105a60b4846888833a6c213c1dd04e60692212c25f00060e5c1ac8425030206243844425851e0f2e74d80b308f50e5e02f840700ba0daa1c1c00306fb117432640a981520a3a12fc05f0cf905a6064846281530604484405f80063adc1df825b04ba097c02f828f0d321f3a02fc37d077e0174204825d000617642d0834303aa116c22a80b3015205a402f820e86fb0174204836b868611f21b0c69b09090d4612f8547025611a2176c367073d0ac634386a903ab06841c4837d070633aa0e8c49b0d1a1a3a003c1d1000e0da41bd8e4c83a3391466e836f1c81071e21384250031042e1fe88a08007071c0858003051e03cc78141c7815e000a0c5c3430a8602e40e3818b088106ee19d8b2a83430ac41bc83811a01042e00180eb82a202bc0dd407991a2155428d400799be0d8c671400380ba03ac0038079051e03440f78423021a001c0758079051e3a6c068800307ce0c3c035c1d508b1000e00381a11e8203ac03c828f0bb23a6c2e7806b0bda171406a842307d203440f7827304ea17442a4834d0aca0c3c2c3854f068607540ff8351098e103c0018a7d021606cc1bc84cb10c1042e7038e671ad6)))) (q (q (q (ReplayFast.packedGroup 6 0x185c30e861f0c3615fc30a814504aa12e41fc864a8047012436881c3004637f47238089030e043a0adc26d033a0a1c0db827f08ea09b413d819d1c2637840ad829108ea09b46a7812d020e0e44026415b9f563b646fe820902b6070a144c0c5056d09d6136819d04e906de13f826d033a18a41318e13036e3392143c0c5052109fe13686e9025a09b40ce829084eb031c148426d826609b417883e902523c9c070405b8d02016a139c877053a2262118c065046109b62f58110833b17ac76981110a120672131c4750a7e210a11fc273131e09d41318a87047e148c541426384c6288c1368005131e09d405bceb3016d09d61508a8884db22ac136827384c6000c511426d853e263a131c29d0546263c00288aa84bf27441678a10840f0b0c103425b879e217c037408b8c72022c33b424b842e01c2120c5d50e6908fe7598a84842b03f4120420f853a21b207dc567046a19fc03280fa840b120c34a865a84071db44e842018be21d620ffc1ff0c920cd400288da83ff0804575887903fd080629b8ae283ff255416d8003139507e60aa84d70d761f820f7c0051e4e0c7a059c0b31632269a0c8c5370a5a26fa0bbc1370af905ce53a882714f1030629580c102e605dc47b40c191ae05cc4a7401583221bc2008c011002e01440ce80150d120a5a00ac011002a005c1c580c105da0fb20f6c491071907ae20b84bd011d02de2f581ef01ae02da0f4c1b9039e333a0f3c29d10dd076e21d853b073906560ed8367070232ea0b1c163032a001436b41e58492173c2b741df82a6048a0eec23503ca103a0edcde506ea32e20ebc38706da337a0eac673074d057619b815c8393218c1cc836f06f6398206fc88501be20720e3c1ab0e3e04ec17084b707c106160c2889f12cd06ce25b8401036506f625b81b389a60c5441341a187fa2b4207fc89d05b21f6a003c56b1012054c034840501fe001c2c741918dca10fa0c5c0a11165062617a83d882eb2434125817511d5061616682cf12f5060e19d897c830305ec47b82d112cd05ee16d82cf120105b60a880fe82d3104c317416588f223b20aec3fb165503ee0fc80fa80ff01fc2b040fb81f60eea0a7c2571e05046e011824c820b16fc0e440ff815a09fa077c06902aa216c08f40ed802e2172075c4ed1585021604282dd010a0b6c3f3402584e20092074c38b0cbd037e44282d50ffd030e002889681670a84152896c8157158c15a40a98672244a04ec609065e0b743ef409b859e23ea03ec2a700f9021647582df0ff501f6150887a80f3198416e87f280e3079c03e406d81c601ae09380de80bf13cc147405b84e2275a01bca1d14ae0e4c51e4031806e1fc2015ca89067a29ba012c1fb13ad004e0978137094d001e3a483d6800b0014003853d0026001c00280af09221dfa009c10d000a2c9c002818d000e001415580af083a054c091811d025a03640e9802d01d202142c84007800a2c9c00280ab000e004c02d80250c1e17fc0824025800a001c012801300b60404018831b005606f4293806b141500c600b8205000604041788341004a11cc0de805f0062211c21b852700d500c653e84931c8e00c4716405b8ac613ec02d83f50c1e07540ed406b85a2255202fce491c5e00c619d803080b7004400a80170ac607fc1bb4007800a001c012810c80632a540f489ea800f004c00380050d9a0404759802b00b60c6c03080310a6e06f2015c51f0319001e015800706be3adc086402b800e0c9c18d80050682016c009800305e20d64203805f02023acc53e849308e606cc72c4007800a00ac00182f1000e002403585d900d901ae003800500d60632036c343017224541dc406b8ba2241a003c0130656001a015c01309f600ac02fc3f50ace234c02f402b802613ec003c007102a0c74203800305e203ac0c18e4106f23932003c31d065200141a0840706d600ac24980d5031a0aac2e280068027000c17880050026016c004806b01560c6c1a0806d0962000c080832505e2162c1ac8eb308e601c2035c00501560014009805b002e0c6c193834100d601e404d8ec70bb6165204dc003020211cc19282f100e20d642ca4079855611fa035c01300d63acc75b835e80e3161c0c0406b800a02bc00882ab00262c3418d8341021a0d64249812d028e209202dc3230155004e00182f10026016c00484b100d501b603080ab09f6234c04e406b800a004c2ec81650b1606342e285cf15b5016e009805b045a001405580170ab2004c02d810500060e8c080831d06820bc423980af085a05a412d83c30676060c720405b800a02ac1d185908027004c002818d0ba2173c035818b00b501ae00280af05560634009806b06861544096806d005a1732036c14701b101ae2e785d100b70cb40554013800a004c012c0af01d9004e00280ab063a016c00280ab063a0d042498003000a06342e280af055602ac18e832905e202cc0618007805a035c067811b026211a2002c007000a18042ec816c800b004c003860104063ae413885f1000617640358323064a001401285eb00da01e42f08515076a04040cd827107d23a8c0968343013601c42ae409b9b4e0a5470d407988be1baa03ac527144d01b60038013004a09c4205806c804b004c035800704e217c42ec8203000a0c9419182b90c02000c06a80750a2a077c012826280eb) (ReplayFast.packedGroup 6 0x14c0e886970232019c3b040fb80be004c057806900aa016402b80fb0ed21e7c0a587b1030e090c25e817d0db1052e124827102530a740a240fb80aa015c07d81e503f60e6c6df82c9025204dc6d884cf1b8503ee02c819f0ef614043c140af80aa01643d987750f5201960f984b30621004e02f806903ea103400987750f0a0fec1748069081a019402a80571b7e3724110821d015e04dc0fb40af815e04dc07d401380ca01a402a805900ae081c04b8159080237446df8dc90442087409b801301f6052a0acc06902b20ffc10ac2e50e99056602a80571b7e087417c8dc4812f015402b87610e96056434b8685012d081e10a81f7095a081c3b0822b0ee1081e02c8057040e04543c1420782b21edc34b41f580b2015c3b487b303de085408a87b083df1da40efc2cd016907460e881d58ece0b343a941d18d62015402c81f2833f015402c8053023208ac34b84d90f4d061e02a877d0f621ecc24e879e82fb181c3ca809502d608fa053c0fd014d050e0968e9f0baa177434881d4822f01543c582bd0f41045612185c70df62572053c0a7015f02bc3ba82cd0eb902be115875b059a1dc2053c0590ec21e143c185010ef603f4033c2cd0e99017e08b85d50502017c2fb8665051e06c2014c5d500aa016402b80290e56017c34e80670cca08940578dbd022e1cac02f80a6815f1cac02f81fd100a09da033c5d50e56017c74080af0e86246403383ab123102be0298059015e08ec395805f0d3a088c698821f1a8e08242648103025e35340e0814302a634aa057c72b00be1754740805500a61c1c057811f1a36045426e89f51a420d9468c41158e56175402f8e81140e0eaa057c72b00be175474080af01fa0eaa053c28f014d02be395875900cf128c0fa405f80b2014c02b805f1672061c5a2405f809613042f78069024a017c10383ab0011017e025812d00ae2e0431f8131184d00a602c805300ae00a40258eef1672308c0928eed0262139a014c5d50016029c002869d015e04542b2817d017e124402f819f07920f3c77483d100ce00a433a84ea833f048c0f78919078a067a08ac491014e1a7402a8057068e0d0c0ef802d022a00a41148dc11b760dfc6554115805a08dc08a83eb03a213ac3e2849e83bf02bc0ef4237822a102c275419f80a6015c64c8d4106fe34ea014c05500b2374c0148cb0815f02bc053417d8e4e0b5c3b5405d8e960a8c387400b80160d5c02e41098dda012a053c1b10d3901763de827500ba1f1c0a086d9014e04243af89d30f21017602e870d02fa0b7c397417d80ba029c3af870d05ba00943a3410980ba1c3402a80590c0e0b7404a87470cc61eaa02ec05d00061d1c177823880bb08dc005c26d04f2042412a875f00ba016402a87ab00161e4404a86070dfa179c170819f0e8e0014138817d0dd2059c096846d0c61067e02c805504da09e408487ab00161e4404a86070dfa017412a875f0bf615c42f382e105ba1c340a882870c4e067c3e3843d0f910a1e16d872e84ab09b413c8109014f0b3c12a405d84da09e408484b30f55002e1368279021201743a3800b05ba1c32005c26d04f2042402e87470f56015402c81f3059e1d7c30386fd0d6e171c25980570836002c3ce87c905820b6c41382430ae21cbc05381990f8d042600181b102121cec2ea82cf083e1d4a084c5eb091e06c475b85d502120b3c20f828882130a1c35a86a50e721cdc20b81090e790a2614386b50d4a1d3c20a81090ead0a1e02a8059012a39ec3c3427984da1ed43cf82791d6e1e5213cc5eb00aa016418986b50d4a123c11f878d0f5909b613c826c84ff06c440b42798baa0b8c13ac003036109b6001826d0e1a09d40d880fd0f4509d600182390e8d08ae02c805300ae0464115824284db0b7412ac0030e8d08e6167875e8403264c00288ae83e32da45af859d16dd075e2f886c8838703c43b941b79f9608d206fc1f10a76037a0c9c7a508410376688844d1abd02e60028890816315ac3fa407d804621ec03e82dd0fb101f603e809f004621ec06e88cd0fa60a8447080b10afa3adc45882e108c101f6011807d110e008c05c807c82bb008c3e9887a81733adc45d88b101ba2334011887b02ba1f64050838f0d461b0c05c889b08f212dc1d086dc82bb22c475b88bb0baa037401188cd02ba229439a88888173008c43d82f30fa5008e001889b00460b643ec40238326238401180b9051617443b740238006226c0c988e1015e037446688b108f2067409d80230912110c45d419d823a048c09687b883270a94001889a830f17bc100415b89823edc0c940dd81ba226c1ab891c81bb055c0ad849109ca04d406e415b800601f603e88e08123024415441459042232c75989bc821f1ca444a8872820f296438b80050546238205ac10712c202d40878882820f041c05ac00512c202d415089fc816b051405a85ea828b00144b0829d13b1043e00182a313b102d675b89ef091e08fc00189611d6627e408786a10169043e4f7823f08262b0c27689f6820f0a7c44140b58f1a27da045c29f136500de0808037042208641c9827881130bbc186406b80b20f94045404583ae39341ba8ce2804707bc03580af04da09fc0db8475004609d4672402384da067413f81b708ea384c022815b1c7208e40438289076e378438887cd052202d409681070046)) (q (ReplayFast.packedGroup 6 0xc6c0d681d88183175433e403f8baa00fc292807703c2058401f8077121100fe0968077007e2c1c1c38c36807f04b40a1803f0b36167c643851301b900fe0a1812d039a175c0608375070e31b462e866d0a260d0c01c803f190e0ebc5a3814717e9050e09685d71636167c0a181a701820db45878b13068600e43368513075e2bbc01f8b2515fe051e11e8622828704b458d859f00ee17d42ec807d03822bfc0b0818f02ce08ba0a0c51306ba12d2096c5d50bb204ac05340ed8baa043203dc03f00ee175c2fa85d9031e03b403d834b079a06da095c0770902103a08cc5d50bae176400c411780ee0efa08ac5d50bae17640e189f3067a0862084c295171503ee0608c5c8093012407ac0f50d5e2c4a07ac36706ea2c3a06ec37518d903061c080b586f22c6a057c0c117ed025e2ea85d9067e17542ec84b7016502562ea81da80ef025404b825d0baa176403b853b0a82242a03bc077012a025c12b85d50bb20ab44e24077812a025c12b85d504ba176403b853705b6148204bc5d5005e176447e887d0cfa1e9416d8866812b025c3d285d50bb2025458240a98baa176417b40a78386026e29b8716812f17642ea87170baa176429b81c2812b17542ec853b038500f601e866c8117075c008860c811300bc46b407580ea02245188005053a2682044caa7011220c40a8830f0a7e14dc45c825d1555022604482dd134102260028075805e22e2020ca2500ea0104002802f111d010675989f28017002c020406780161882021c00b008500be033802e80b71be40ff402f834e016c0d1829f005e1514759852080b706e401782a7053e016c04480970112000c153802f0546151452c4089805e0a8c14f8089012a02240e2808b07d20bc432a80c7051d022e0d38f2680b70ec4045805a812b15144bc405b80b607a40d383b10ca200bc15382a3053e0254133897b043611ca04ac003005e0a9c14f809680b700bc153829f012a016c04bc3f30a41016e1d881a7053e0a8c1538651012a000c02d897a812b0ec4045c02f034e0994044c02f053e3acc00185330a8a2722017c02f00cf000c15382a300ce14fc52640678a7e019a02dc05b05e1019e1518eb30a66291a030c339030500be14f82a7005e3acc422402f834e068c0d380670ad6063c2978051005e3b442b4829f054e0184173853303fe26fc2f588f10152033c3294067853e0a9c03086f51581019600188fc80c30a9c03085eb00c901860d388fd00c2019614f884480c33adc2488eb30cce01940d381a300c1019614f86da80c306e40e281cf039637dc66a80f31c19017e29f8527118501764d5829f1181016616a87e280af0b6c04d40558446058a029c18b10f900a604588c48033070c19d89f280270bbc07b8089023a047c31e84d10591002e00582a50026000c005853b05421cf2009c00b00261ccc15380050e21004e150800b8052002c009801905be1c62014c2d90027002c00987050052004c005829d0e09012e2ea884a80531c0c00282a30dfd006601485670032004c084869c8053006400981090052012c029869d03620014151871280a7016402b8114809700a400c8013021207f416c870a805300a400c80130212002c3b88761035e07f43ba40298032004c084880e8033002c3bc801305b21c32009c00b00261de400c8747000a0a8c38a40198016004c14e87788027002c014801904fe004a00ccec50027004c00c871905a21d2a00cc019000a0b3402e4019853a0b3439840138096025400980190476029c02c80531ace04942048d2b1ac6133c0f7404b80b200640298013012a08ec0968d0d014e359c5a2856d05520f5c03085811a9a01546b4859300be012c7f3844f1ab5017e2ed805900a634345a285d502d60a6c69a85130d2212ec0ee40558026016402980190b02353405380648033029c04a805f0026006402a874300a6015c59c812f1a72025c15482330cb6164407a8066812f015c0298743025a34246a18b391d3e050c391844f0095019e15483a302fe099202ac09505e2004c05380968033025402f86250eb217b402a8019028e111200cc5ed05521b3448b8013024a03d40918019007a1e5a02ac0a7012a017c00980531d3e19ec02a812d025e050c057804b016a357c6ac80dd01f6019c3b440fb83a21b0439640b58096014c2fc8d61089e344a057c0531aa2352c685844f0f2a12cc3c94055814e0254009805500a6348c69285f905e2345a053c013026204ac08f40958482025402f80a703f60eaa053c01301ee1d0a04bc05300ae35146a185f91a71025600980f7047501962fc8d6680bf004c02f80fd0f31017e2f7880f0bde07f4009805500a6017c0ef80650b02345c04a821500aa014c1ff840d1a3d01962f781fd00be01940ef409585ca1d72033c2e5016901962f781fd0e56029a02fc775012e1da2025c76505ca1d42009c05f009601a402a8059002615ac47a86f500ce02543be876100ca1dea04ac0af00aa016402980fb0f3e08fc04a833d066103ee02c805301f61d9c3c4833d077a1a5c2d9814105aa1e9c127873a81f7015402c805303e612cc35b86070b6e1bf41de833d0dde1d8a057c7ad022e1daa033c0130ad61bd402f804b11ea01a40f781d500aa01640f984b30c0e1bf403382eb0e95019e166874d07521d3a009c069002602bc07d81ef00b2) (ReplayFast.packedGroup 6 0x343fb80770bea16a40764019803e0064356869f09ba136c03b84810bea0f4c00685b907ea17542eb85d90202066c62c8453006d007e00680770bea16a400f80010baa176401c80d7191a30e42cd812b0e2d00e600680770bea16a42ea85d9061e029a00fc00d000201dc2ea85f50bb216ac01c801f088e035c06a830f014607c438b40398072003403b85f50b5616d42dd8c8d187211942718c8b190631c42ce887f07ce112201cc00d069e1b1c3fb8039191a2e64645844f0a0a01d201cc34f0d8e007e00085d50bae248c249400d80ee17542ec801f0902070c29d800100ee007c2408119001a054c01c80d5018e13ac2728137007e1efc098811e8073007c006815300ee12040008119024600e4067804309ce1efc409803e8087007c00681530dc500e600f877f001b007c2ea85d90bae01dc24089f30002044402785b50b7600e4336800d01ae032c23380b308de31c45cc844f0526322c09b8c4c801b175c2ec85d500ee007c240800d10520bec02184e5026e012461540438baa17642eb8077003e12044f981190ae211ac24380b31d4e1a842bc8692801b175c2ec85d500ee007c2408039001a02ec5af8b57060625ec16e881e8073007c2ea85d90bae01dc24089f300020464617803917960c0c4148b6301aa031c2728137007d00e600080d701a2010a00fc5d70baa007c2498001019e00e436384ad0bb201dc06b830f03860cfc29b87170a760444027811908d604dc01f8349063a018c0238b8280c717642ea8717005e01243bb8047171e2e1c5c9806b16e9012617c8303178d011e03b85f50526239201fcb8b0526310201cc0770002007c06b830f0232033c00581410212301a00fc00100ee16d42ea85d70bb216ec00f8a7d08220c2418781370351007e2ea85d9003e14ec08b81c2803f007c08b8119007e317c23b803919060db4638403f8baa175c2ec81190386317c29b83430e2e0f340c9401f80ee000400f804f0b7216d42ea85d70bea17645a4803f046a074c08b81190386317c293866d0a3a07fa01fc077187200042ea85d9007e2fdc10b88f701520a0c18780d116d500fe2eb85d9048a0d2462f803d822e046200fc02f000201dc2ea85d70bea1764774881111fa08d424580ae801700042eb87f88003002c1c4800b007e17542eb85d901ba007c57a8001080a030457980b50821000600f8af50016000401f85d50bae0d0c587836503362c4c1238253076a040200fc0dd017a002c23580e1000217542eb84df0f0229f2005c00b163e007c07a800b0bae17d41a18b1f003e2c4c0238077160e000401f85970b5a0f041e68b1715de04dc1f2808100ce2c2a005c0770bae002c1c0801f1872317c1a1803906360ebc5a481ad039a092c5fb401f800200fc03b801909b6108200cc5d50bae115c249400b8bae002c1a18048801701241d780770bae17641ba8c3101ba0f345a0800b00e2082410b861317dd002e03b8c31034e06fc03d8bee8003045c2ea85d90bae27cc00c8001001600f41a1801f019a0314021cc5f16c611bc218401f80ee30bc2ea85d70bb22f2c181801f16c60324272841118bd007e2ec85d5038600bc2eb801f049a040c096403d807e037400080770baa175c2ec8405082200f441b8c38807b175c2ea85d901ba00fc202841100320004005802f024e00f404c80c918be2f641e680bb06062d24081864e807b0374000803f080a175c2ea8127106e038a005c11900ee049c187400180ee00041df81188003037400c85b50b76018c23286c7007a111c03b806d185e021c0178b8b052a301c0a08c67047a0fbc0218001001501b603186c700ee17542eb85d9063606b403981e101b20534088403d80ee175c61d802f007a0ebc1c08c6300720c6c0d68b4d04962fe201ec0770bae0d0c2a6803d18c5018e00c80dd007e018c0368c8b012631cc2ea85d709260da4202834318c5024e2ea85d71fce0d7c24983e718c60ed42028101033501b6031801906e631cc7f3837f18c5018e00c806300da024c1b98b8e81273f9c1bf8b8a80db018c00c80dd007e17542eb8b9900da124c1b4840506862e2a031c0dd007e01dc2fa80630896113c0368c71052a304c40085a880db17542eb849300ee17542eb85d90b76101424084e1068604540e18c55185e2f2c1f383030a76112448d406380c601dc2ea85d90b7602cc1878095024a129a031c077090217542ec80b2803316d42ea85d70bb216ec590806d15ea006458f8465089629f427281570165006606e8019007e01dc2ea85d7092610142708343161e00f61878114803301b406e86c7090e111c57a85d50bae176401e8afb01a6102457983af012619047aa8063161e053400c406380ee2c1c2eb8039063606b4577806315fd00f603b8b070baa175c2ec813b06060c3c06c804103860cec01e8b0e80db2c8406e85d50bb203ec58f806d088e10c457980b5018a2bec27284cd067d01b606e80fb164201b457980b50dd6025a036c0fb013e01b207dc0770192033418780fa825b14ec41440fb8bb217540e185d713e601dc3e08af30a760cec4148b0f0f86048a06ec03f00ee1082060c5d50bae10c42238a7c816b01dc062830e807f030401f807703b2175c06e80b5161e04b458d81ad06360db458940b5825a02d406ec12d070e03ec096838701ba175c01f80c100ee))) (q (q (ReplayFast.packedGroup 6 0x12cc2fe803900ee106c03d84150092078c257404989660b2416582e104d20a6201cc5fd0b2e105c04a86f70da61b843f68530804b00042b381fb03ca0924164803904e20bbc0538495026e2794191813300ce1a4416a80568003017407280330002018c012802f00ca095c021806d009200342b381fb0cd608c417786bd060d0126277849d0aea0e4c0438725012d0096019800100c6017401280a7000a14e4032402593ca000601980e500ba00940538001001a13bc021800d096609ac01b85fd0aea106416086f700ee1acc20d8b1100f500de0388393011e07ac20a808508360122000c4b301ca02cc0198043004a029c16a82ef000201ca012c03301ca009401b84b3001a020437b86b316223ee40518052810312cc377841900060202000c717000217f400640b389f2189c1c58571103607ca051c39303e624ec5848083012f106c11f406b826e0b22029c077083601ea00dc35700a6001400d80b30c8a028c04b4053803602cc0018357005e014c03540b3813e16340aa80b309ce047405a8eed0aad02d604f858d02aa02cc2738019003e0f3c01680a48167027c0aa86e28037027c00d40af80ea149c554400b894e002a055c4a9001502a607e800a813717bc00540138292004a034c0690135029e051852110f200cc04940a38a6e017204ac071096e2b2c07380950ae206640064069812621e4048403f85d2240a006c03f00d200bc14e87af000a03e2003c00d000d0176006805c8073003401c4053801a014a04dc00d04bd02660068106812f00341014095801a05ca049c00d030902460068180802b003400a408b801a03fa015c00d005502260068b04810f00343f44085801a2ac2041c00d154902060068a5880f7003452f4077801a298a039c00d143901c60068a7880db0034537406b801a1f6a034c00d14ad019600688ce80c7003456e405f801a222a027c00d10cd012e006889c8093003454b403f801a00fc024887915d901262cb8880807f000c006827c80133c0c01f85ef001617b40a8804900d2012c0278009075618da027c151007e1ff4024404b82a213c2024c5f30bda17c42af84c1023d00fe2e58151029e0634781822702b6047a004c5ef075604dc00440198cd2053c0778019005e05ba00cc66901de0d0c001814f03da19f402381f91dd20e7a003c1530032001c0d584c30cf9001e13d801900ba026c023803f009e001c1d581d6803305ec02e805f08d60124401805d005e006429b807c8033012c00c405f871a200a02ec06300be017452689c500ca053c1564067882e2b2c16086f701ca1acc07481e480bf017c427406591ae0a7c4e24063800a022202fc2dd138901761798897000a070a027c56b009d016e656849719d1015e02b8eb3145e0166293807480af02e4059400180020a02027c00105c5012e00080be80930004041404780021a2a021c0010e6900fe0008318807b000474040338002212a014c001083d007e00085f6801b14ec00685e3018603c200dc5e9026a12343234019962a05dc2058754801b0a8429d800304de0194001853b020202ac42c400b8002006400d800d0016007c1f88277146e100451d83fb142e15a420f809111ba25ba00fc01b001a28e400c801b001a0d5c75b83b3146e28b40dd80408037006400d801f1d662afc2968aba803f006c0178019016e230200dc029005e007c00d8019007a02dc45f83fb006500f61aa80188067006401788a91d6e06ec45a401f803207b4005401b8032002c0f6801f0032002c7638eb30bd6177408281510afa05b42b9835f04b60f4400d8812803f007c535853714cd007e0018019003e17ac0058b1502a206ac0c7805d02ea00cc0ce82a901aa0942019c05712fd007e00080290032002c39a8a6514b6299c19d803d14c205947598a68801b003400f800d053a26aa006c03f000a0a74019800c807f00bc01982f30a6e0572019c019006607f401982f3001617c42f681d7007e096410283aa807f0bcc00c8033011607f2019c019053a002c019803d005e2be445a803f031222a201fc019001621c445f80910922036a01eceb7003100ce00c829d000a0d5c1d98eb7028a26340c4899a80530ecc00cc019006600a4002853b041900a601782a1000621c200cc8510032002c1088b15005100e62b8857b00b500ce0198210806f000446c4019800a0062019c033000a0064002801f1d66017a00fc005003d008e00280228067000c002802f0565008e0178022803f00bc4604019805e2312005c019005e002c002889305b21f4200cc0030017006416e89ab00320b74005800d8a6e26c2005c01905ba14ec4d9800d0016012c0424019810a1fec02c8019108220e400f8eb31075007e43c8523107d006615087fa801b0b3c405400b901a0b744af4001801a000403b85d50bae17d400585ab007a0064019866d0fee043200cc00d00ee17d400585ab0baa176462e8c67185e00642ce84810e2d002e005846b0baa175c2ec801f082227cc23785e50165007e00680770bea16a409540198016000403b85d50bae176406084110cb22d8a005c00d00ee17d42d480190002033c006800100ee16e42da85d50bb232340058c388033003400080770b7216d42ea85d90032323461c801f001704342cd85170a32002c0e98c5f17ee13fc485401f801a01dc49240198032) (ReplayFast.packedGroup 6 0x1060028474807b001442140018912000201dc005148100e60028056806f00140204035800a2232019c005143100c600287cc805b0014525402b800a28fa013c00512e900960028868804300144b9401f800a291a00ec00514a1006e002890e8033123c0004017931610cc4814011805e079a006c02f041d002e14e820080130a744cb40078642001600a80230022001411f82dd00310016000800b1d6e012400380af0002001c00b813b0016001400885eb08d6104c00484b709aa1b0c3518ea70f1e0cec42640098002008c02480110bd611ac0068ad115ae10d407586a0800f002429b80068013000475b80490035001e00080170276002401180490bd611ac0038acd003e04fc1994007800217ac23581b3000d005e00b801d067600242e9801f800a1e6c0084017802e007600485d3002a000c0028078803300040058eb7002a012400285eb08d620b441581b31045005e00080070012174c0058eb7009200142f5846b002e006442988ed1065006e29680748033012400280110a5a0b6c3f5401785ba0042003c011000a008c003400b800202dc004c001005e3adc00580490011002e01780150092002c45785271159002e00b802f000a002c00086a10826005c2f5846b0d5615e425b8038802f0004017801506ae012400885eb08d62324006823f082610d435080eb118d002e00080110bd611ac005400d803600140088015047e028433c400b9d4e1e3c19d87d48013016445b400582a200ec0048023080e002c18780090062008c079803b005e003403e80050b4e00042f580030192063c4b2802f02060824012804d1a6e0a54687400d80020c3c00580f3001200c475b8003005e040c00a82f31d66095c1af8139032a00cc006803d19d500361ba864f1ab9002e00580170076002400c830f04ae040c01780150686101c179800c802f0004187800b04ae17ac06a800f9dd2048a005c00100120c2c2f5800b005a00da005c03b061e002c130400d80fa05bc002800c801700ec0048023080e0c2c0058015068600040bb8eb700463acc0d381030bd60bcc05280c9001e0de41c08c9f199232a465f8027011a084c66d8e7d0d89003e00882f3001a003c64d8cc519de32e401384cf011a01fc0bc81a0801f003c010801d1a5d003e1b7824d06be3792006cceb1bce1cfc700400b80de00d409e4009800205dc185812f023e002c2f5881301aa0d5c01d840f1d661b3c00a8009034a005c00783ad0019002e04d801f079202aa004c0010bd60c2c40980d5025e047c7598eb706be0d5c01d840f02ee00241e383c90392007c01581970602142c1ee4009800217ac185881301aa04bc08f80091d663adc1af803b02660d5c2078177034e0c3c08182f30d121a741e881c9008e0094005811b0089011e023805b12520dbc15d404786f60d8c6788497195d0026004830f04c200ee000822d0afa04cc000857d02a221e401d85eb01b202b4037812f024100ee000857d016e17ac774803781aa10ba008c0010076000c0258eb30e8a004403a852d1349004600080030022012c3a28eb3006e261c2968984806f00040018357028a011c75980150bd611ac01b899711da272201bc00106ae000c0a283fb0002000c1ab8145008e3acc00a85eb08d612dc0de84d3006e264a025c02f0002000c43a8eb30a4e21da023c0110006005403088d48023000400180111d660642008c0110006013c58a804680230004027816d0afa000c00882a9008f012c4e140118be600440288046809f0004759800100aa014c01d85eb08d6000c4cf89bf0366013a02ac00100aa014c01d8003133e270c1ab8003038e051202ac0530006057a029c04b0ad200a443c80030139013e1ab81448097000400185270a6e3acc4e4404780021a7409b812f0136183431b403d86ce33ca019c38706f20db4673400d806600f40228381001a32ca022ce63092e373a01ec38706f2016a019c033070e0de467740339a060e04734401587660002002c4010215000e0008eb7002a000c0118005007a00cc022840f09621022022c03d008e01241af804480933acc0004015800600541784047802a000c0028262807b108c000403b9d6e0002012ccd3052a32a2011c3570001005600082711d360ae401d85f113ae015434e40138bd6000602e85370001001e16e86788003004c0008879000e0092009c0010046148403482dd00261d02004c0090079001e0018001808e0004053808880030a740238093008e1c8400080070029011e002802f0096011c16b804e808f0014017804b00020b3402f403995363e4a01bcec11d4d00ce2f8802f1dd611d40da402b897a01d2000c0330132017400080df000a14e4045401584f60052012c091000e0052006ccfb092e340a005cdef1bda125c6da400780022c9c0098088800303dc0008153023e00040058271000d002e00082cb04423a6c003c007014d000600080a90052002c16482250f31002e00080a90016089415f87ba801702a416585d100d6002a000c001004a00340fd8249059209c401982ef0e2d00362f88047001a010c012800100c601c41c984b300ba13bc01b85b104d2197c163860705c21bf42f340258086000402e8025001a15d401c806d0726271c08980830daa106c31686a5005608fc373843902e2027c142828d014d00e6006805d09de)) (q (ReplayFast.packedGroup 4 0x2b84200803e801b004c23580030676082c14e80468017004c235800b001a007400f833b0415003625b81b306a623cc016400b8076149c0154005800e0124009800100460054002846b001600e4006800f007600ac276833b04d605a2007c4b7001e0cec019801f0ad20d4c22886030dfa3e4c014803c801f12dc105853507e20b6c1a980b100350036009846b000605140138021096e0d4c479400b800a001c02480130002008c001800b06760b540a28059002611ac00184b7041614d41f882d706a602c4478400b800e01240098001004611ac001829d028a26fc4cf8353096e002640387d708a1001e009800100460054002823f000e00dc00182e9001a005c1f880b10c69001e00a8023006e08fc02480130002000c00281a708d6001c00581b30011003614e8036800b012400780250046004c0018005000200441a980350006004c000801100320034022802f008601041a240358006004c000801100320034022846b006a0cdc474400f804a004c06a80d7001d0096001802f004900d60178034800b00bc0024035806a00bc14e886a801b003401b400b801600da00ec01d080200ea023c14508022722018c039053a267a008c01100710096018802505b21f2a018c2d505ba00c2019c03706760cdc0194005800a09ca022c005021d) (ReplayFast.packedGroup 1 0x1300920004002800300b200c2002c023000a001c0248003001604a4005801308d612dc006835300110036009846b001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27781 : (runProg 6 (evenMask 217) (s27781,get4 s27781 0) p27781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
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
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h46 h52 h54 h63 h64 h76 h79 h94 h100 h103 h110 h114 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u12 := (R u76 Z546 76)
  have u15 := (R u79 Z705 79)
  have u91 := (R u27 Z1341 27)
  have u92 := (R u28 Z1394 28)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have good : Claims4 f s27781 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4947,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z5573 u114 114),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u36 Z2047 36),Z6408,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7541,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z5107,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u30 (R u28 Z1300 28) 30),Z5766,(R u30 (R u28 Z1300 28) 30),(R u30 (R u28 Z1300 28) 30)⟩,⟨Z2271,Z6672,Z2271,Z2271⟩,Z3583⟩,⟨⟨(R Z650 u69 69),Z5233,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u30 Z1620 30),Z5976,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6874,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z4055⟩,⟨⟨Z892,Z5366,Z892,Z892⟩,⟨(R u52 (R u36 Z1834 36) 52),Z6188,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨(R u63 Z2836 63),Z7139,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4535⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5008,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,Z5609,Z1108,Z1108⟩,⟨(R u121 Z2119 121),Z6470,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3372,Z7619,Z3372,Z3372⟩⟩,⟨⟨Z459,Z5141,Z459,Z459⟩,⟨(R u28 (R u27 Z1398 27) 28),(R Z5796 u114 114),(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨(R Z2321 u61 61),Z6730,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3707⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5266,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1695 65),Z6018,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2665,Z6928,Z2665,Z2665⟩,Z4221⟩,⟨⟨(R (R Z967 u67 67) u91 91),Z5385,(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,⟨Z1902,Z6236,Z1902,Z1902⟩,⟨Z2908,Z7261,Z2908,Z2908⟩,(R Z4627 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5034,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),Z5633,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2185 u110 110),Z6570,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3424,Z7769,Z3424,Z3424⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R Z5166 u114 114),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨Z1485,(R Z5826 u114 114),Z1485,Z1485⟩,⟨Z2428,Z6792,Z2428,Z2428⟩,Z3758⟩,⟨⟨(R (R Z780 u12 12) u15 15),(R Z5292 u114 114),(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨Z1743,Z6074,Z1743,Z1743⟩,⟨(R u52 (R u36 Z2683 36) 52),Z6978,(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩,Z4299⟩,⟨⟨(R u52 Z983 52),(R Z5404 u114 114),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1951,Z6304,Z1951,Z1951⟩,⟨(R u121 Z2955 121),Z7339,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4699⟩⟩,⟨⟨⟨Z269,Z5065,Z269,Z269⟩,⟨(R (R Z1231 u72 72) u87 87),Z5717,(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨Z2233,Z6616,Z2233,Z2233⟩,⟨Z3491,Z7800,Z3491,Z3491⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5190,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1553,(R Z5854 u114 114),Z1553,Z1553⟩,⟨Z2498,Z6850,Z2498,Z2498⟩,Z3835⟩,⟨⟨(R u65 Z840 65),Z5333,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6136,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2771,Z7021,Z2771,Z2771⟩,Z4427⟩,⟨⟨(R (R Z1022 u92 92) u116 116),Z5518,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u7 Z1986 7),Z6352,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3069 u91 91) u127 127),Z7457,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩,Z4924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4966,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1076,Z5578,Z1076,Z1076⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z6420,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨Z3320,Z7572,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z341 7),Z5112,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5772,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u76 Z2278 76),Z6688,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3627⟩,⟨⟨(R u30 Z655 30),Z5239,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5988,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u52 Z2623 52),Z6905,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z4107⟩,⟨⟨Z904,Z5371,Z904,Z904⟩,⟨(R u52 (R u36 Z1838 36) 52),Z6200,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨Z2852,Z7182,Z2852,Z2852⟩,Z4559⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5015 u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1118,Z5613,Z1118,Z1118⟩,⟨(R u121 Z2126 121),Z6492,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3378,Z7652,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z469 76),Z5149,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u28 Z1405 28),(R Z5804 u114 114),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R Z2345 u110 110),Z6759,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3713⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5277,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u65 Z1703 65),Z6032,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2670 52),Z6939,(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z4235⟩,⟨⟨Z971,Z5390,Z971,Z971⟩,⟨(R (R Z1920 u69 69) u103 103),Z6252,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7272,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,Z4639⟩⟩,⟨⟨⟨Z141,Z5040,Z141,Z141⟩,⟨(R u7 Z1149 7),(R Z5639 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2194,Z6580,Z2194,Z2194⟩,⟨Z3441,Z7775,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z576 76),Z5173,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1497 u94 94),Z5833,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2454,Z6801,Z2454,Z2454⟩,Z3763⟩,⟨⟨(R u79 Z787 79),(R Z5298 u114 114),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6086,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2719,Z7001,Z2719,Z2719⟩,Z4369⟩,⟨⟨(R u28 Z987 28),Z5409,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1960,Z6316,Z1960,Z1960⟩,⟨(R u121 Z2959 121),Z7365,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4723⟩⟩,⟨⟨⟨Z293,Z5075,Z293,Z293⟩,⟨Z1235,Z5727,Z1235,Z1235⟩,⟨Z2241,Z6628,Z2241,Z2241⟩,⟨Z3501,Z7809,Z3501,Z3501⟩⟩,⟨⟨Z609,Z5199,Z609,Z609⟩,⟨(R u63 (R u27 Z1560 27) 63),(R Z5860 u114 114),(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨(R Z2505 u128 128),Z6857,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3854⟩,⟨⟨(R u65 Z851 65),Z5341,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1822 36),Z6150,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u126 Z2812 126),Z7026,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4443⟩,⟨⟨Z1032,Z5540,Z1032,Z1032⟩,⟨(R u7 Z1993 7),Z6368,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3120 u92 92) u128 128),Z7464,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩,(R Z4931 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4975,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u30 Z1081 30),Z5584,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2083,Z6432,Z2083,Z2083⟩,⟨Z3324,Z7599,Z3324,Z3324⟩⟩,⟨⟨Z387,Z5118,Z387,Z387⟩,⟨(R u28 (R u27 Z1346 27) 28),(R Z5777 u114 114),(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨(R u76 Z2287 76),Z6706,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3661⟩,⟨⟨(R u30 Z664 30),Z5243,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1659,Z6000,Z1659,Z1659⟩,⟨Z2656,Z6914,Z2656,Z2656⟩,Z4139⟩,⟨⟨(R Z913 u114 114),(R Z5376 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1877,Z6208,Z1877,Z1877⟩,⟨(R (R (R Z2875 u87 87) u103 103) u127 127),Z7207,(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R (R Z2875 u87 87) u103 103) u127 127)⟩,Z4583⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5024,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1126 u94 94),Z5620,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2151,Z6506,Z2151,Z2151⟩,⟨Z3386,Z7663,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z479 76),Z5154,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5814,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2403,Z6773,Z2403,Z2403⟩,Z3733⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5282,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u36 Z1715 36),Z6042,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u52 Z2675 52),Z6953,(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z4259⟩,⟨⟨(R u28 Z975 28),Z5394,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1925,Z6270,Z1925,Z1925⟩,⟨(R u57 Z2947 57),Z7295,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4659⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z5047,(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨Z1205,Z5644,Z1205,Z1205⟩,⟨(R Z2210 u59 59),Z6592,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3447,Z7782,Z3447,Z3447⟩⟩,⟨⟨(R u76 Z583 76),(R Z5178 u114 114),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5840 u114 114),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2472,Z6812,Z2472,Z2472⟩,Z3801⟩,⟨⟨(R u76 Z796 76),Z5303,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u36 Z1771 36),Z6100,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7006,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4387⟩,⟨⟨Z997,Z5415,Z997,Z997⟩,⟨Z1969,Z6326,Z1969,Z1969⟩,⟨(R u121 Z2963 121),Z7383,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4913⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5080,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u121 Z1268 121),(R Z5738 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2245,Z6638,Z2245,Z2245⟩,⟨Z3521,Z7824,Z3521,Z3521⟩⟩,⟨⟨(R Z623 u15 15),Z5203,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u127 127),Z5956,(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127)⟩,⟨(R u57 Z2518 57),Z6863,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3875⟩,⟨⟨Z864,Z5345,Z864,Z864⟩,⟨(R u52 (R u36 Z1826 36) 52),Z6168,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨Z2825,Z7074,Z2825,Z2825⟩,Z4455⟩,⟨⟨Z1047,Z5559,Z1047,Z1047⟩,⟨Z2030,Z6376,Z2030,Z2030⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7492,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4938⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4983,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u30 Z1093 30),(R Z5602 u114 114),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u57 Z2100 57),Z6448,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3352,Z7606,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z415 65),Z5122,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u27 Z1353 27),(R Z5790 u114 114),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6719,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3674⟩,⟨⟨Z689,Z5261,Z689,Z689⟩,⟨Z1680,Z6008,Z1680,Z1680⟩,⟨(R Z2661 u116 116),Z6924,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4203⟩,⟨⟨(R u27 Z919 27),Z5380,(R u27 Z919 27),(R u27 Z919 27)⟩,⟨Z1893,Z6218,Z1893,Z1893⟩,⟨(R u52 Z2884 52),Z7224,(R u52 Z2884 52),(R u52 Z2884 52)⟩,Z4603⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5030 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),(R Z5626 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6518,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3415,Z7701,Z3415,Z3415⟩⟩,⟨⟨Z485,Z5160,Z485,Z485⟩,⟨Z1461,Z5821,Z1461,Z1461⟩,⟨(R u63 Z2409 63),Z6785,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3739⟩,⟨⟨(R u79 Z754 79),Z5287,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1724 36),Z6056,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u52 Z2679 52),Z6973,(R u52 Z2679 52),(R u52 Z2679 52)⟩,Z4279⟩,⟨⟨(R u52 (R u28 Z979 28) 52),Z5399,(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨(R Z1946 u46 46),Z6292,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2951 121),Z7326,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4679 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5052,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1221,Z5650,Z1221,Z1221⟩,⟨Z2222,Z6606,Z2222,Z2222⟩,⟨Z3472,Z7787,Z3472,Z3472⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5184,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5847,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6823,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3808⟩,⟨⟨Z811,Z5308,Z811,Z811⟩,⟨Z1805,Z6112,Z1805,Z1805⟩,⟨Z2761,Z7013,Z2761,Z2761⟩,Z4403⟩,⟨⟨(R Z1017 u92 92),Z5514,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z1975 u110 110),Z6334,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7428,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4918⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5084,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1280 121),Z5750,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u36 Z2253 36),Z6656,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3546⟩,⟨⟨(R u79 Z629 79),Z5222,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u28 Z1611 28),Z5968,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u121 Z2548 121),Z6868,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3883⟩,⟨⟨Z882,Z5349,Z882,Z882⟩,⟨(R u52 (R u36 Z1830 36) 52),Z6178,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨Z2829,Z7079,Z2829,Z2829⟩,Z4463⟩,⟨⟨Z1056,Z5567,Z1056,Z1056⟩,⟨Z2038,Z6390,Z2038,Z2038⟩,⟨(R u63 Z3231 63),Z7531,(R u63 Z3231 63),(R u63 Z3231 63)⟩,Z4943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4948,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1073 u69 69) u87 87),(R Z5574 u114 114),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2054,Z6414,Z2054,Z2054⟩,⟨Z3317,Z7546,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z338 7),Z5108,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1302 28),(R Z5768 u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u76 Z2272 76),Z6674,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3585⟩,⟨⟨Z652,Z5236,Z652,Z652⟩,⟨(R u28 Z1623 28),Z5980,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2613,Z6875,Z2613,Z2613⟩,Z4059⟩,⟨⟨Z895,(R Z5367 u114 114),Z895,Z895⟩,⟨(R u52 (R u36 Z1835 36) 52),Z6190,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨Z2837,Z7146,Z2837,Z2837⟩,Z4539⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5012,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1109,Z5610,Z1109,Z1109⟩,⟨(R u121 Z2121 121),Z6472,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3373,Z7620,Z3373,Z3373⟩⟩,⟨⟨Z460,(R Z5142 u114 114),Z460,Z460⟩,⟨(R u28 (R u27 Z1399 27) 28),Z5799,(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨Z2336,Z6742,Z2336,Z2336⟩,Z3708⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5269,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u65 Z1698 65),Z6020,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2667 52),Z6929,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z4223⟩,⟨⟨(R (R (R Z968 u67 67) u87 87) u91 91),Z5386,(R (R (R Z968 u67 67) u87 87) u91 91),(R (R (R Z968 u67 67) u87 87) u91 91)⟩,⟨Z1903,Z6240,Z1903,Z1903⟩,⟨Z2914,Z7262,Z2914,Z2914⟩,Z4631⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5036 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),Z5634,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2187 u110 110),Z6572,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3425,Z7770,Z3425,Z3425⟩⟩,⟨⟨(R u79 (R u76 Z526 76) 79),Z5167,(R u79 (R u76 Z526 76) 79),(R u79 (R u76 Z526 76) 79)⟩,⟨Z1487,Z5828,Z1487,Z1487⟩,⟨(R u79 Z2431 79),Z6793,(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3759⟩,⟨⟨(R Z782 u15 15),Z5294,(R Z782 u15 15),(R Z782 u15 15)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6076,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u52 Z2684 52),Z6979,(R u52 Z2684 52),(R u52 Z2684 52)⟩,Z4303⟩,⟨⟨(R u28 Z984 28),(R Z5405 u114 114),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1954,Z6306,Z1954,Z1954⟩,⟨(R u121 Z2956 121),Z7340,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4703⟩⟩,⟨⟨⟨Z270,Z5066,Z270,Z270⟩,⟨(R (R Z1232 u72 72) u87 87),Z5723,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2236,Z6618,Z2236,Z2236⟩,⟨Z3495,Z7803,Z3495,Z3495⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5194,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u27 Z1554 27),(R Z5855 u114 114),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6851,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3837⟩,⟨⟨(R u65 Z843 65),(R Z5334 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1819 36),Z6138,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u126 Z2800 126),Z7022,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4431⟩,⟨⟨Z1023,Z5519,Z1023,Z1023⟩,⟨(R u7 Z1987 7),Z6356,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3071,Z7458,Z3071,Z3071⟩,Z4927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4968,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1077,Z5579,Z1077,Z1077⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z6424,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨Z3321,Z7582,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z342 7),Z5113,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5774 u114 114),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2280,Z6690,Z2280,Z2280⟩,Z3642⟩,⟨⟨Z657,Z5240,Z657,Z657⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5994,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2632,Z6908,Z2632,Z2632⟩,Z4111⟩,⟨⟨Z907,Z5373,Z907,Z907⟩,⟨Z1871,Z6202,Z1871,Z1871⟩,⟨(R (R Z2872 u103 103) u127 127),Z7196,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,(R Z4567 u114 114)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5016,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1121,Z5615,Z1121,Z1121⟩,⟨(R u121 Z2128 121),Z6498,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3382,Z7654,Z3382,Z3382⟩⟩,⟨⟨Z472,Z5150,Z472,Z472⟩,⟨(R u28 Z1407 28),Z5808,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R Z2346 u110 110),Z6767,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3716⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5278,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u65 Z1704 65),Z6036,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2671 52),Z6940,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z4239⟩,⟨⟨(R u28 Z972 28),(R Z5391 u114 114),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1921 u69 69) u103 103),Z6260,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R Z2928 u128 128),Z7278,(R Z2928 u128 128),(R Z2928 u128 128)⟩,Z4643⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z5043 u114 114),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨Z1182,(R Z5640 u114 114),Z1182,Z1182⟩,⟨Z2196,Z6584,Z2196,Z2196⟩,⟨Z3443,Z7776,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z577 76),Z5174,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1498 u94 94),Z5835,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2459,Z6806,Z2459,Z2459⟩,Z3776⟩,⟨⟨(R u79 Z788 79),(R Z5299 u114 114),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1763 u114 114),Z6088,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2735,Z7002,Z2735,Z2735⟩,Z4371⟩,⟨⟨(R u52 (R u28 Z988 28) 52),Z5410,(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨Z1962,Z6318,Z1962,Z1962⟩,⟨(R u121 Z2960 121),Z7366,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4905⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5077,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5729,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2242,Z6632,Z2242,Z2242⟩,⟨Z3505,Z7812,Z3505,Z3505⟩⟩,⟨⟨Z618,Z5200,Z618,Z618⟩,⟨(R u63 (R u27 Z1566 27) 63),Z5866,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6858,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3861⟩,⟨⟨(R u65 Z853 65),Z5342,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1823 36),Z6154,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u126 Z2813 126),Z7027,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4447 u114 114)⟩,⟨⟨Z1038,Z5549,Z1038,Z1038⟩,⟨(R u7 Z1995 7),Z6370,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3123 u92 92) u116 116) u128 128),Z7465,(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R (R Z3123 u92 92) u116 116) u128 128)⟩,Z4932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4977,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1082,Z5598,Z1082,Z1082⟩,⟨(R u57 Z2086 57),Z6434,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3325,Z7601,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z389 1),Z5119,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 (R u27 Z1347 27) 28),Z5783,(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨(R Z2289 u100 100),Z6708,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3663⟩,⟨⟨Z679,Z5244,Z679,Z679⟩,⟨(R u1 Z1663 1),Z6002,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,Z6916,Z2658,Z2658⟩,Z4175⟩,⟨⟨(R Z914 u114 114),Z5377,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1879,Z6210,Z1879,Z1879⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z7209,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,Z4591⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5026,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1127 u94 94),Z5621,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6508,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3388,Z7673,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z480 76),Z5155,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1447,(R Z5817 u114 114),Z1447,Z1447⟩,⟨(R u63 Z2404 63),Z6774,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3735⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5283,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1717,Z6044,Z1717,Z1717⟩,⟨(R u52 (R u36 Z2676 36) 52),Z6955,(R u52 (R u36 Z2676 36) 52),(R u52 (R u36 Z2676 36) 52)⟩,Z4263⟩,⟨⟨Z976,Z5395,Z976,Z976⟩,⟨Z1928,Z6272,Z1928,Z1928⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),Z7301,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61)⟩,Z4663⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5048,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1206,Z5645,Z1206,Z1206⟩,⟨(R Z2212 u59 59),Z6600,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3469,Z7783,Z3469,Z3469⟩⟩,⟨⟨(R u76 Z585 76),(R Z5179 u114 114),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5841 u114 114),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6813,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3803⟩,⟨⟨(R u76 Z797 76),Z5304,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u36 Z1773 36),Z6104,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7010,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4391⟩,⟨⟨Z999,Z5510,Z999,Z999⟩,⟨(R Z1971 u110 110),Z6328,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2964 121),Z7384,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4914⟩⟩,⟨⟨⟨(R u7 Z302 7),Z5081,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1270 121),(R Z5741 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u36 Z2247 36),Z6642,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3522,Z7826,Z3522,Z3522⟩⟩,⟨⟨(R Z625 u15 15),Z5204,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1606,Z5958,Z1606,Z1606⟩,⟨(R u57 Z2521 57),Z6864,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3880⟩,⟨⟨Z875,(R Z5346 u114 114),Z875,Z875⟩,⟨(R u36 Z1827 36),Z6172,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2826,Z7075,Z2826,Z2826⟩,Z4457⟩,⟨⟨Z1048,Z5562,Z1048,Z1048⟩,⟨Z2032,Z6380,Z2032,Z2032⟩,⟨(R u126 Z3197 126),Z7493,(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4939⟩⟩⟩,⟨⟨⟨⟨Z35,Z4984,Z35,Z35⟩,⟨Z1103,Z5604,Z1103,Z1103⟩,⟨(R u121 Z2112 121),Z6452,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3353,Z7608,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z418 65),Z5124,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u27 Z1358 27),Z5792,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6723,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3675⟩,⟨⟨(R Z699 u94 94),(R Z5262 u114 114),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1689 65),Z6010,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2662 u116 116),Z6925,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4211⟩,⟨⟨Z940,Z5382,Z940,Z940⟩,⟨Z1894,Z6224,Z1894,Z1894⟩,⟨(R u52 Z2885 52),Z7232,(R u52 Z2885 52),(R u52 Z2885 52)⟩,Z4607⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5031,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1137 7),Z5629,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6522,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3417,Z7720,Z3417,Z3417⟩⟩,⟨⟨Z491,Z5162,Z491,Z491⟩,⟨Z1464,(R Z5823 u114 114),Z1464,Z1464⟩,⟨Z2412,Z6786,Z2412,Z2412⟩,Z3754⟩,⟨⟨Z758,Z5288,Z758,Z758⟩,⟨(R u36 Z1726 36),Z6060,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u52 (R u36 Z2680 36) 52),Z6974,(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩,Z4283⟩,⟨⟨(R u52 Z980 52),Z5400,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6294,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2952 121),Z7335,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4683 u114 114)⟩⟩,⟨⟨⟨Z247,Z5054,Z247,Z247⟩,⟨Z1223,Z5709,Z1223,Z1223⟩,⟨Z2223,Z6608,Z2223,Z2223⟩,⟨Z3473,Z7791,Z3473,Z3473⟩⟩,⟨⟨(R u76 Z594 76),Z5185,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5848,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2485,Z6824,Z2485,Z2485⟩,Z3823⟩,⟨⟨(R u1 Z814 1),Z5310,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z6120,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨Z2766,Z7016,Z2766,Z2766⟩,Z4407⟩,⟨⟨(R (R Z1018 u92 92) u116 116),(R Z5515 u114 114),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R Z1976 u110 110),Z6340,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z3046 121),Z7440,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4919⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),Z5085,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1288,Z5753,Z1288,Z1288⟩,⟨Z2254,Z6660,Z2254,Z2254⟩,Z3547⟩,⟨⟨Z632,Z5227,Z632,Z632⟩,⟨(R u28 Z1612 28),Z5970,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u121 Z2550 121),Z6869,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3884⟩,⟨⟨Z885,Z5350,Z885,Z885⟩,⟨(R u36 Z1831 36),Z6180,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u63 Z2830 63),Z7089,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4523⟩,⟨⟨Z1058,Z5568,Z1058,Z1058⟩,⟨(R u36 Z2041 36),Z6392,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z7533,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,Z4944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4949,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1074 u69 69),(R Z5575 u114 114),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2070,Z6416,Z2070,Z2070⟩,⟨Z3318,Z7553,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z339 7),(R Z5109 u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u30 Z1305 30),Z5769,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2274,Z6680,Z2274,Z2274⟩,Z3589⟩,⟨⟨Z653,Z5237,Z653,Z653⟩,⟨Z1640,Z5984,Z1640,Z1640⟩,⟨(R u52 Z2619 52),Z6877,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z4071⟩,⟨⟨Z901,Z5368,Z901,Z901⟩,⟨(R u36 Z1836 36),Z6192,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u63 Z2839 63),Z7158,(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4543⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5013,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1112,(R Z5611 u114 114),Z1112,Z1112⟩,⟨(R u121 Z2123 121),Z6476,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3375,Z7622,Z3375,Z3375⟩⟩,⟨⟨(R Z461 u12 12),Z5145,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 (R u27 Z1401 27) 28),Z5800,(R u28 (R u27 Z1401 27) 28),(R u28 (R u27 Z1401 27) 28)⟩,⟨(R Z2342 u110 110),Z6749,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3710⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5273,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u65 Z1700 65),Z6026,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2668 52),Z6931,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z4227⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),Z5387,(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨Z1914,Z6244,Z1914,Z1914⟩,⟨Z2920,Z7265,Z2920,Z2920⟩,Z4633⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5037,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),Z5636,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2188 u110 110),Z6576,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3427,Z7771,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z573 76),Z5170,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1495 u94 94),Z5829,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u79 Z2434 79),Z6798,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3761⟩,⟨⟨(R (R Z783 u12 12) u15 15),Z5295,(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,⟨(R Z1760 u100 100),Z6080,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u52 (R u36 Z2685 36) 52),Z6981,(R u52 (R u36 Z2685 36) 52),(R u52 (R u36 Z2685 36) 52)⟩,Z4305⟩,⟨⟨(R u52 (R u28 Z985 28) 52),(R Z5406 u114 114),(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨Z1956,Z6308,Z1956,Z1956⟩,⟨(R u121 Z2957 121),Z7348,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4711⟩⟩,⟨⟨⟨Z290,(R Z5067 u114 114),Z290,Z290⟩,⟨(R (R Z1233 u72 72) u87 87),Z5725,(R (R Z1233 u72 72) u87 87),(R (R Z1233 u72 72) u87 87)⟩,⟨Z2238,Z6620,Z2238,Z2238⟩,⟨Z3498,Z7804,Z3498,Z3498⟩⟩,⟨⟨Z599,Z5197,Z599,Z599⟩,⟨(R u63 Z1557 63),(R Z5857 u114 114),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6852,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3839⟩,⟨⟨(R u65 Z847 65),Z5336,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1820 36),Z6144,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u126 Z2806 126),Z7023,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4435⟩,⟨⟨Z1025,Z5534,Z1025,Z1025⟩,⟨(R u7 Z1990 7),Z6360,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u52 (R u28 Z3091 28) 52),Z7461,(R u52 (R u28 Z3091 28) 52),(R u52 (R u28 Z3091 28) 52)⟩,Z4928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4971,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u30 Z1078 30),Z5581,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6426,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z3322,Z7585,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z343 7),Z5116,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1339 u94 94),(R Z5775 u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u76 Z2281 76),Z6698,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3645⟩,⟨⟨(R u30 Z658 30),(R Z5241 u114 114),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5996,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2651,Z6911,Z2651,Z2651⟩,Z4115⟩,⟨⟨Z911,Z5374,Z911,Z911⟩,⟨Z1873,Z6204,Z1873,Z1873⟩,⟨(R (R Z2873 u87 87) u127 127),Z7202,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,Z4571⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5018,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1123 u94 94),Z5617,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2131,Z6500,Z2131,Z2131⟩,⟨Z3384,Z7656,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z477 76),(R Z5151 u114 114),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u28 Z1409 28),Z5811,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2401,Z6771,Z2401,Z2401⟩,Z3719⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5279 u114 114),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1706,Z6038,Z1706,Z1706⟩,⟨(R u52 (R u36 Z2672 36) 52),Z6941,(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩,Z4243⟩,⟨⟨Z973,Z5392,Z973,Z973⟩,⟨(R (R Z1923 u69 69) u103 103),Z6264,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R (R Z2930 u116 116) u128 128),Z7280,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩,(R Z4651 u114 114)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5044 u114 114),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1197,(R Z5641 u114 114),Z1197,Z1197⟩,⟨Z2198,Z6586,Z2198,Z2198⟩,⟨Z3445,Z7777,Z3445,Z3445⟩⟩,⟨⟨(R u76 Z579 76),Z5175,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5838 u114 114),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2461,Z6807,Z2461,Z2461⟩,Z3778⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5300 u114 114),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6090,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7003,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4379⟩,⟨⟨(R u52 Z989 52),Z5412,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1963,Z6320,Z1963,Z1963⟩,⟨(R u121 Z2961 121),Z7371,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4908⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5078,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5730,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2243,Z6634,Z2243,Z2243⟩,⟨Z3517,Z7818,Z3517,Z3517⟩⟩,⟨⟨(R Z620 u15 15),Z5201,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u63 Z1568 63),Z5869,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u57 Z2509 57),Z6859,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3866⟩,⟨⟨(R u65 Z854 65),Z5343,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u52 (R u36 Z1824 36) 52),Z6160,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R u126 Z2818 126),Z7047,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4451⟩,⟨⟨Z1044,Z5551,Z1044,Z1044⟩,⟨(R u7 Z1996 7),Z6372,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7474,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,Z4933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4981,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u30 Z1084 30),Z5599,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u57 Z2089 57),Z6438,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3326,Z7602,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z392 1),Z5120,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 (R u27 Z1349 27) 28),Z5784,(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨Z2295,Z6714,Z2295,Z2295⟩,Z3666⟩,⟨⟨Z680,Z5245,Z680,Z680⟩,⟨(R u1 Z1666 1),Z6004,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2659,Z6920,Z2659,Z2659⟩,Z4183⟩,⟨⟨(R Z915 u114 114),Z5378,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1885,Z6212,Z1885,Z1885⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),Z7221,(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩,Z4595⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5027,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1128 u94 94),Z5623,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6512,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3412,Z7678,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z482 76),Z5157,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u30 Z1450 30),Z5819,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2406,Z6780,Z2406,Z2406⟩,Z3737⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5285,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1720,Z6048,Z1720,Z1720⟩,⟨(R u52 Z2677 52),Z6965,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z4271⟩,⟨⟨(R u52 Z977 52),(R Z5397 u114 114),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1931,Z6276,Z1931,Z1931⟩,⟨(R u121 Z2949 121),Z7302,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4667⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5049,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1207,Z5647,Z1207,Z1207⟩,⟨Z2217,Z6602,Z2217,Z2217⟩,⟨Z3470,Z7784,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z587 76),(R Z5180 u114 114),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5843,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6815,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3805⟩,⟨⟨Z800,Z5305,Z800,Z800⟩,⟨Z1777,Z6108,Z1777,Z1777⟩,⟨Z2748,Z7011,Z2748,Z2748⟩,Z4393⟩,⟨⟨Z1002,Z5512,Z1002,Z1002⟩,⟨(R Z1972 u110 110),Z6330,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7405,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4915 u114 114)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z5082 u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1271 121),Z5745,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2248,Z6644,Z2248,Z2248⟩,⟨Z3524,Z7843,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z626 79),Z5205,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R u30 (R u28 Z1607 28) 30),Z5962,(R u30 (R u28 Z1607 28) 30),(R u30 (R u28 Z1607 28) 30)⟩,⟨(R u121 Z2544 121),Z6865,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3881⟩,⟨⟨Z877,Z5347,Z877,Z877⟩,⟨(R u52 (R u36 Z1828 36) 52),Z6174,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R u63 Z2827 63),Z7076,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4459⟩,⟨⟨Z1049,Z5564,Z1049,Z1049⟩,⟨Z2033,Z6382,Z2033,Z2033⟩,⟨(R u126 Z3204 126),Z7495,(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4985 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1105,Z5606,Z1105,Z1105⟩,⟨(R u121 Z2115 121),Z6460,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3355,Z7612,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z422 65),Z5125,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 (R u27 Z1395 27) 28),Z5793,(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6725,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3677⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5263,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z1692 65),Z6012,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2663 u116 116),Z6926,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4215⟩,⟨⟨(R (R (R Z964 u67 67) u87 87) u91 91),Z5383,(R (R (R Z964 u67 67) u87 87) u91 91),(R (R (R Z964 u67 67) u87 87) u91 91)⟩,⟨Z1895,Z6232,Z1895,Z1895⟩,⟨Z2888,Z7242,Z2888,Z2888⟩,Z4615⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5032,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1139 7),Z5630,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2177,Z6524,Z2177,Z2177⟩,⟨Z3418,Z7723,Z3418,Z3418⟩⟩,⟨⟨Z493,Z5163,Z493,Z493⟩,⟨(R Z1473 u61 61),(R Z5824 u114 114),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u63 Z2413 63),Z6787,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3756⟩,⟨⟨Z774,Z5289,Z774,Z774⟩,⟨Z1729,Z6068,Z1729,Z1729⟩,⟨(R u52 Z2681 52),Z6975,(R u52 Z2681 52),(R u52 Z2681 52)⟩,(R Z4291 u114 114)⟩,⟨⟨(R u28 Z981 28),Z5401,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6296,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2953 121),Z7337,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4687 u114 114)⟩⟩,⟨⟨⟨Z267,Z5060,Z267,Z267⟩,⟨Z1226,Z5712,Z1226,Z1226⟩,⟨Z2224,Z6610,Z2224,Z2224⟩,⟨Z3488,Z7798,Z3488,Z3488⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5187,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5850,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2487,Z6848,Z2487,Z2487⟩,Z3830⟩,⟨⟨(R u1 Z817 1),Z5327,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z6124,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨Z2767,Z7017,Z2767,Z2767⟩,Z4411⟩,⟨⟨(R (R Z1020 u92 92) u116 116),Z5516,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u7 Z1981 7),Z6348,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3047 121),Z7453,(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4921⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5086,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u30 (R u28 Z1289 28) 30),Z5754,(R u30 (R u28 Z1289 28) 30),(R u30 (R u28 Z1289 28) 30)⟩,⟨(R u36 Z2256 36),Z6662,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3548⟩,⟨⟨Z635,(R Z5229 u114 114),Z635,Z635⟩,⟨Z1614,Z5972,Z1614,Z1614⟩,⟨(R u121 Z2551 121),Z6871,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3885⟩,⟨⟨Z888,Z5363,Z888,Z888⟩,⟨(R u52 (R u36 Z1832 36) 52),Z6182,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨Z2831,Z7101,Z2831,Z2831⟩,Z4527⟩,⟨⟨Z1067,Z5570,Z1067,Z1067⟩,⟨(R u36 Z2042 36),Z6400,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z7535,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,Z4945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4950,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1075 u69 69) u87 87),Z5577,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R (R Z2077 u100 100) u103 103),Z6418,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z3319,Z7557,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z340 7),Z5111,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1322,Z5771,Z1322,Z1322⟩,⟨(R u76 Z2275 76),Z6686,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3613⟩,⟨⟨Z654,Z5238,Z654,Z654⟩,⟨(R (R Z1653 u92 92) u94 94),Z5986,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u52 Z2620 52),Z6895,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z4103⟩,⟨⟨Z902,Z5370,Z902,Z902⟩,⟨(R u52 (R u36 Z1837 36) 52),Z6198,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R u63 Z2840 63),Z7160,(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z4555⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5014,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,Z5612,Z1114,Z1114⟩,⟨(R u121 Z2125 121),Z6484,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3376,Z7637,Z3376,Z3376⟩⟩,⟨⟨(R Z462 u12 12),Z5146,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u28 (R u27 Z1403 27) 28),(R Z5802 u114 114),(R u28 (R u27 Z1403 27) 28),(R u28 (R u27 Z1403 27) 28)⟩,⟨(R Z2344 u110 110),Z6758,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3712⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5275,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u65 Z1701 65),Z6028,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u52 (R u36 Z2669 36) 52),Z6938,(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩,(R Z4231 u114 114)⟩,⟨⟨Z970,Z5388,Z970,Z970⟩,⟨(R (R Z1919 u69 69) u103 103),Z6248,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R (R Z2925 u116 116) u128 128),Z7268,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩,Z4635⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5039,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5638 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2189,Z6578,Z2189,Z2189⟩,⟨Z3430,Z7772,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z574 76),(R Z5172 u114 114),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1496 u94 94),Z5832,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2448 u103 103) u127 127),Z6800,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,Z3762⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5296,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6082,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u52 (R u36 Z2686 36) 52),Z6986,(R u52 (R u36 Z2686 36) 52),(R u52 (R u36 Z2686 36) 52)⟩,Z4307⟩,⟨⟨(R u52 Z986 52),Z5408,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1957,Z6314,Z1957,Z1957⟩,⟨(R u121 Z2958 121),Z7364,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4715⟩⟩,⟨⟨⟨Z291,Z5071,Z291,Z291⟩,⟨(R Z1234 u72 72),(R Z5726 u114 114),(R Z1234 u72 72),(R Z1234 u72 72)⟩,⟨Z2239,Z6626,Z2239,Z2239⟩,⟨Z3500,Z7808,Z3500,Z3500⟩⟩,⟨⟨Z606,Z5198,Z606,Z606⟩,⟨(R u27 Z1558 27),(R Z5858 u114 114),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6856,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3840⟩,⟨⟨(R u65 Z849 65),Z5338,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u52 (R u36 Z1821 36) 52),Z6148,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R u126 Z2807 126),Z7024,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4439⟩,⟨⟨Z1027,Z5538,Z1027,Z1027⟩,⟨(R u7 Z1992 7),Z6366,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),Z7463,(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩,Z4929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4973 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,Z5582,Z1079,Z1079⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z6428,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨Z3323,Z7597,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z344 7),Z5117,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5776 u114 114),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u76 Z2284 76),Z6700,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3647⟩,⟨⟨Z663,Z5242,Z663,Z663⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5998,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2655,Z6912,Z2655,Z2655⟩,Z4135⟩,⟨⟨(R Z912 u114 114),Z5375,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1876,Z6206,Z1876,Z1876⟩,⟨(R (R Z2874 u87 87) u103 103),Z7206,(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,Z4575⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5019,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1124 u94 94),(R Z5619 u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2145,Z6502,Z2145,Z2145⟩,⟨Z3385,Z7659,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z478 76),Z5152,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1412 28),Z5812,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2402,Z6772,Z2402,Z2402⟩,Z3722⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5281,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1712,Z6040,Z1712,Z1712⟩,⟨(R u52 (R u36 Z2674 36) 52),Z6951,(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩,Z4247⟩,⟨⟨(R u52 Z974 52),Z5393,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1924,Z6268,Z1924,Z1924⟩,⟨(R u57 Z2945 57),Z7282,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4655⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z5045 u114 114),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1203,Z5643,Z1203,Z1203⟩,⟨Z2207,Z6588,Z2207,Z2207⟩,⟨Z3446,Z7778,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z581 76),Z5176,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5839 u114 114),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2463,Z6809,Z2463,Z2463⟩,Z3782⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5301 u114 114),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1765,Z6092,Z1765,Z1765⟩,⟨(R (R Z2741 u54 54) u61 61),Z7005,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4383⟩,⟨⟨(R u52 (R u28 Z990 28) 52),Z5413,(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨Z1966,Z6324,Z1966,Z1966⟩,⟨(R u121 Z2962 121),Z7372,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4910⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5079,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z5736,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R u36 Z2244 36),Z6636,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3519,Z7823,Z3519,Z3519⟩⟩,⟨⟨(R Z621 u15 15),(R Z5202 u114 114),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u79 Z1582 79),Z5954,(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨(R u57 Z2512 57),Z6860,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3868⟩,⟨⟨(R u65 Z856 65),Z5344,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1825 36),Z6166,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2821 u114 114),Z7062,(R Z2821 u114 114),(R Z2821 u114 114)⟩,Z4453⟩,⟨⟨Z1046,Z5552,Z1046,Z1046⟩,⟨(R u7 Z1997 7),Z6374,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7480,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4982,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,Z5600,Z1088,Z1088⟩,⟨(R u57 Z2095 57),Z6440,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3351,Z7605,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z398 1),(R Z5121 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u27 Z1352 27),Z5786,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2310,Z6718,Z2310,Z2310⟩,Z3671⟩,⟨⟨Z683,Z5260,Z683,Z683⟩,⟨(R u1 Z1672 1),Z6006,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2660 u116 116),Z6923,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4199⟩,⟨⟨(R Z916 u114 114),Z5379,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1888,Z6216,Z1888,Z1888⟩,⟨Z2878,Z7223,Z2878,Z2878⟩,(R Z4599 u114 114)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5029,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1132 7),Z5625,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2160 u58 58),Z6514,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3413,Z7699,Z3413,Z3413⟩⟩,⟨⟨Z483,(R Z5159 u114 114),Z483,Z483⟩,⟨(R u30 Z1455 30),Z5820,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u63 Z2407 63),Z6781,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3738⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5286 u114 114),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u36 Z1723 36),Z6052,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u52 (R u36 Z2678 36) 52),Z6966,(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩,Z4275⟩,⟨⟨(R u28 Z978 28),Z5398,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6284,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2950 121),Z7314,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4675 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5051,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1219,Z5648,Z1219,Z1219⟩,⟨Z2220,Z6604,Z2220,Z2220⟩,⟨Z3471,Z7786,Z3471,Z3471⟩⟩,⟨⟨(R u76 Z590 76),(R Z5181 u114 114),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5844,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6817,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3806⟩,⟨⟨(R u76 Z803 76),Z5307,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1791,Z6110,Z1791,Z1791⟩,⟨Z2755,Z7012,Z2755,Z2755⟩,(R Z4399 u114 114)⟩,⟨⟨Z1008,Z5513,Z1008,Z1008⟩,⟨(R Z1974 u110 110),Z6332,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7417,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4917⟩⟩,⟨⟨⟨(R u7 Z309 7),Z5083,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1279 121),Z5748,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u36 Z2250 36),Z6652,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3545,Z7845,Z3545,Z3545⟩⟩,⟨⟨(R u79 Z628 79),Z5206,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u30 Z1609 30),Z5964,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u121 Z2547 121),Z6866,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3882⟩,⟨⟨Z879,Z5348,Z879,Z879⟩,⟨(R u36 Z1829 36),Z6176,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2828,Z7077,Z2828,Z2828⟩,Z4461⟩,⟨⟨Z1054,(R Z5566 u114 114),Z1054,Z1054⟩,⟨(R u36 Z2036 36),Z6386,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z7498,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩,Z4942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4989,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1106,Z5608,Z1106,Z1106⟩,⟨(R u121 Z2117 121),Z6468,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3357,Z7618,Z3357,Z3357⟩⟩,⟨⟨Z440,Z5138,Z440,Z440⟩,⟨(R u28 (R u27 Z1396 27) 28),Z5794,(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6726,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3689⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5264,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1694 65),Z6014,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2664 u116 116),Z6927,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4219⟩,⟨⟨(R (R Z966 u67 67) u87 87),(R Z5384 u114 114),(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨Z1897,Z6234,Z1897,Z1897⟩,⟨(R u52 Z2897 52),Z7259,(R u52 Z2897 52),(R u52 Z2897 52)⟩,Z4623⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5033,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1141 7),(R Z5632 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2183 u110 110),Z6532,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3422,Z7729,Z3422,Z3422⟩⟩,⟨⟨(R u27 Z509 27),Z5165,(R u27 Z509 27),(R u27 Z509 27)⟩,⟨Z1484,(R Z5825 u114 114),Z1484,Z1484⟩,⟨(R Z2423 u15 15),Z6788,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3757⟩,⟨⟨(R (R Z779 u12 12) u15 15),Z5290,(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,⟨Z1732,Z6072,Z1732,Z1732⟩,⟨(R u52 (R u36 Z2682 36) 52),Z6976,(R u52 (R u36 Z2682 36) 52),(R u52 (R u36 Z2682 36) 52)⟩,Z4295⟩,⟨⟨Z982,(R Z5403 u114 114),Z982,Z982⟩,⟨(R (R Z1950 u46 46) u54 54),Z6300,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2954 121),Z7338,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4695⟩⟩,⟨⟨⟨Z268,Z5064,Z268,Z268⟩,⟨(R (R Z1229 u72 72) u87 87),Z5715,(R (R Z1229 u72 72) u87 87),(R (R Z1229 u72 72) u87 87)⟩,⟨Z2232,Z6614,Z2232,Z2232⟩,⟨Z3489,Z7799,Z3489,Z3489⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5188,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5853 u114 114),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2489,Z6849,Z2489,Z2489⟩,Z3833⟩,⟨⟨(R u1 Z823 1),Z5332,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z6126,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨Z2770,Z7019,Z2770,Z2770⟩,Z4415⟩,⟨⟨(R (R Z1021 u92 92) u116 116),Z5517,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u7 Z1984 7),Z6350,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3058 121),Z7455,(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4923⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5102,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u30 (R u28 Z1299 28) 30),Z5759,(R u30 (R u28 Z1299 28) 30),(R u30 (R u28 Z1299 28) 30)⟩,⟨(R u36 Z2259 36),Z6664,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3550⟩,⟨⟨(R u79 Z641 79),Z5231,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u30 (R u28 Z1618 28) 30),Z5974,(R u30 (R u28 Z1618 28) 30),(R u30 (R u28 Z1618 28) 30)⟩,⟨(R u52 Z2576 52),Z6873,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z4051⟩,⟨⟨Z891,Z5365,Z891,Z891⟩,⟨(R u36 Z1833 36),Z6184,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u63 Z2833 63),Z7112,(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R Z4531 u114 114)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z5572 u114 114),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2044,Z6404,Z2044,Z2044⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z7540,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,(R Z4946 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27781 ok27781)
