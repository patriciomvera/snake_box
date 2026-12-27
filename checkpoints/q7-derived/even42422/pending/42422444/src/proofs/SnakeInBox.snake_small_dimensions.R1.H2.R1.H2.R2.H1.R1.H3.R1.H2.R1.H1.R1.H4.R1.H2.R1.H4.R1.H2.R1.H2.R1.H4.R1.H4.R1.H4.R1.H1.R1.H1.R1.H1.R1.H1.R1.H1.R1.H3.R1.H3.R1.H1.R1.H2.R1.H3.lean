import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s12360 : Store4 := (node (node (node (node (node (lf 155653) (lf 56630151028807) (lf 3408193) (lf 15301853284)) (node (lf 5436088337) (lf 48934106488855) (lf 3473789) (lf 7010483400919983849484)) (node (lf 2886000675) (lf 1908841) (lf 8456405003) (lf 1071957877524906022)) (node (lf 16040452263) (lf 1693419988264583256) (lf 15435874356) (lf 16040452263))) (node (node (lf 1597587) (lf 48933166964745) (lf 3391829) (lf 122055857192968)) (node (lf 10000416900) (lf 16644776136) (lf 229383) (lf 122055723352084)) (node (lf 6912598055) (lf 61030076604459) (lf 15436144742) (lf 999917876343930928)) (node (lf 1387172460461588500) (lf 14093884496544902529086) (lf 12885688384) (lf 1387172460461588500))) (node (node (lf 9740205138888510980100) (lf 12175328513094792527882) (lf 3440993) (lf 14898724872)) (node (lf 85231410240267290920763402) (lf 15504023779) (lf 425995) (lf 999917874599100438)) (node (lf 1400875) (lf 131407344877742) (lf 737308) (lf 972891874627551300)) (node (lf 1564735) (lf 3211535) (lf 1035953265466703956) (lf 1564735))) (node (node (lf 1433745) (lf 16040714443) (lf 3391859) (lf 7010429357724455305228)) (node (lf 12819112095) (lf 61029808136231) (lf 1035937874518523976) (lf 6272640672762163413028)) (node (lf 3288719403) (lf 2023543) (lf 11543429164) (lf 3288719403)) (node (lf 106115691389105) (lf 3162411) (lf 126452293746774) (lf 106115691389105)))) (node (node (node (lf 77978150488493595035746308) (lf 98531217821735768226848774) (lf 3162439) (lf 90168208162824)) (node (lf 14027202705) (lf 1777753) (lf 3408255) (lf 5682272796012252938260)) (node (lf 1351717) (lf 8121032805) (lf 126452897726550) (lf 7674737338654227218470)) (node (lf 106114751766673) (lf 136905708339384) (lf 8486403096093294919738) (lf 106114751766673))) (node (node (lf 2483101701) (lf 57729259970569) (lf 3359063) (lf 891803990382395400)) (node (lf 10256777031044682629126) (lf 12765696388194831515674) (lf 11543863340) (lf 7305631311597431685142)) (node (lf 126455515504774) (lf 130857655943338) (lf 16643981323) (lf 118759604551748)) (node (lf 16711688377) (lf 3326211) (lf 13422510152) (lf 16711688377))) (node (node (lf 614411) (lf 1695823) (lf 3391845) (lf 972891874627551240)) (node (lf 18143888236557) (lf 59930162520101) (lf 900825487650652224) (lf 6272631660065350516762)) (node (lf 129205167038635) (lf 811091) (lf 15301640220) (lf 999913479773749318)) (node (lf 8523341871) (lf 3326223) (lf 15435874388) (lf 8523341871))) (node (node (lf 1695883) (lf 1712209) (lf 3408249) (lf 7674512144379207122956)) (node (lf 12819095703) (lf 128108608643271) (lf 5772050443) (lf 6494019616045590200356)) (node (lf 4228243499) (lf 991351) (lf 125355869110316) (lf 4228243499)) (node (lf 106115624272048) (lf 3375413) (lf 1032282) (lf 106115624272048)))) (node (node (node (lf 1335429) (lf 1646665) (lf 3342663) (lf 81368424022024)) (node (lf 1812127763) (lf 53332287348809) (lf 109960223064075) (lf 6272613642368306118676)) (node (lf 55528894341157) (lf 128108608659657) (lf 737291) (lf 999917875672842278)) (node (lf 434227) (lf 1040507) (lf 1035930175722405946) (lf 434227))) (node (node (lf 1105927) (lf 128107132035271) (lf 3277145) (lf 855777391849848840)) (node (lf 14563942549) (lf 14966964382) (lf 5637570571) (lf 999890386807996438)) (node (lf 7046750245) (lf 7315693613) (lf 426012) (lf 122059750834256)) (node (lf 11585104751532957909034) (lf 3211529) (lf 128656283091016) (lf 11585104751532957909034))) (node (node (lf 1663115) (lf 5302214727) (lf 3457383) (lf 5534689831825006821388)) (node (lf 1279038238836817932) (lf 15571132642) (lf 1035933476472012864) (lf 7674737332057157451802)) (node (lf 26941055131661) (lf 2023651) (lf 16643981340) (lf 1044957173837004888)) (node (lf 864796144299262110) (lf 3277083) (lf 1032276) (lf 864796144299262110))) (node (node (lf 1433759) (lf 114912791167120) (lf 3506553) (lf 8781316788803793485836)) (node (lf 53330676293663) (lf 131407277777063) (lf 125353386082388) (lf 122058140057636)) (node (lf 7449600047) (lf 7986798679) (lf 12885426228) (lf 7449600047)) (node (lf 1597507) (lf 3522869) (lf 125352782102624) (lf 1597507)))) (node (node (node (lf 1204363) (lf 40136939708425) (lf 3342667) (lf 747680004065902600)) (node (lf 1220629) (lf 66526426865737) (lf 5771591691) (lf 999892585697067028)) (node (lf 125355399856260) (lf 128108541542600) (lf 1106016) (lf 1071957878195994672)) (node (lf 12550824083) (lf 208915397509228) (lf 109964048269376) (lf 12550824083))) (node (node (lf 581639) (lf 127557309112518) (lf 3539291) (lf 114361557975048)) (node (lf 118757994446996) (lf 193520556769312) (lf 9060483124) (lf 936831191234412566)) (node (lf 7046733833) (lf 13503516619794991923246) (lf 13422362652) (lf 999917877283455038)) (node (lf 104466155454634) (lf 3178765) (lf 704596) (lf 104466155454634))) (node (node (lf 81605370723245044590002182) (lf 14966989007) (lf 3309935) (lf 6124985642184786214924)) (node (lf 4228128799) (lf 1892455) (lf 109960223178824) (lf 891813892027105312)) (node (lf 97318390243469) (lf 991349) (lf 94563772039212) (lf 97318390243469)) (node (lf 1581121) (lf 3178785) (lf 15301640278) (lf 1581121))) (node (node (lf 1187857) (lf 6107619411) (lf 3375485) (lf 6272586616372495335436)) (node (lf 12953329809) (lf 8781695141208057757862) (lf 688139) (lf 828759099599880230)) (node (lf 16040468655) (lf 16645021926) (lf 737332) (lf 16040468655)) (node (lf 13624729795) (lf 3359035) (lf 16643981408) (lf 13624729795))))) (node (node (node (node (lf 548869) (lf 56630687899719) (lf 3522881) (lf 128658296356966)) (node (lf 5436219409) (lf 47834326425623) (lf 3539325) (lf 7010501415318493364236)) (node (lf 6644097059) (lf 57731273498697) (lf 6040502283) (lf 999903582021468198)) (node (lf 16040583343) (lf 1693419988130267224) (lf 15704342580) (lf 16040583343))) (node (node (lf 1597603) (lf 57729259986953) (lf 3424597) (lf 765702099425329160)) (node (lf 1237015) (lf 1558312547387064394) (lf 229387) (lf 7674737328758622568468)) (node (lf 95668720124038) (lf 109412288176132714901618730) (lf 15435874315) (lf 122058542874686)) (node (lf 4228177943) (lf 3187075) (lf 1035937872303784008) (lf 4228177943))) (node (node (lf 106507) (lf 15772278987) (lf 3490145) (lf 936857579513495560)) (node (lf 837756402512576650) (lf 15772459235) (lf 9060728884) (lf 6125039693076896153626)) (node (lf 90067113590792198824411146) (lf 131407076245678) (lf 125351037239324) (lf 122059749982276)) (node (lf 4362592303) (lf 3244303) (lf 15301640276) (lf 4362592303))) (node (node (lf 1695889) (lf 14966972615) (lf 3424627) (lf 666609715228344332)) (node (lf 10671579287) (lf 108203214782563847118798918) (lf 13422878792) (lf 6494001601647080685604)) (node (lf 3288719399) (lf 8523817079) (lf 11543461932) (lf 3288719399)) (node (lf 106115691389089) (lf 3195179) (lf 16643981398) (lf 106115691389089)))) (node (node (node (lf 1106053) (lf 8486430125394151096454) (lf 3211591) (lf 1044925281758674980)) (node (lf 1204243) (lf 53332287348821) (lf 3441023) (lf 6125012668180596998164)) (node (lf 3557138469) (lf 7047258185) (lf 1106006) (lf 999907980068044838)) (node (lf 864788446912544912) (lf 136905708208312) (lf 109963645616186) (lf 864788446912544912))) (node (node (lf 4630585349) (lf 57730333810761) (lf 3408215) (lf 122056931065864)) (node (lf 86871553228934) (lf 1827022) (lf 109960223064116) (lf 6125057705276382412822)) (node (lf 1035923583015338118) (lf 129207784521898) (lf 1106046) (lf 936857586492899398)) (node (lf 16644571321) (lf 3350935) (lf 13422559304) (lf 16644571321))) (node (node (lf 1155211) (lf 5436465227) (lf 3424613) (lf 122059749982216)) (node (lf 15944730714125) (lf 107598678076773038304280644) (lf 105562176651328) (lf 6493992588950267789338)) (node (lf 8633913991695749628042) (lf 811059) (lf 125352782102556) (lf 999917877820325958)) (node (lf 8523341855) (lf 3227927) (lf 126452293746772) (lf 8523341855))) (node (node (lf 1302663) (lf 53331750412361) (lf 3424633) (lf 7969660049559096819724)) (node (lf 14966579351) (lf 128108608643239) (lf 9060434004) (lf 7010528450110397169700)) (node (lf 7449468971) (lf 8523800679) (lf 126455380754476) (lf 7449468971)) (node (lf 106115624272032) (lf 3391797) (lf 1035953265466703968) (lf 106115624272032)))) (node (node (node (lf 1597573) (lf 44535120453701) (lf 3195211) (lf 891794094777597960)) (node (lf 10403111059) (lf 66526963769431) (lf 9060401163) (lf 7010483405318030360596)) (node (lf 125905692565637) (lf 136904835915977) (lf 9060728922) (lf 1044957170481561638)) (node (lf 3959857203) (lf 1007723) (lf 12483035194) (lf 3959857203))) (node (node (lf 73735) (lf 128107668906183) (lf 3359067) (lf 891809487940616200)) (node (lf 14564139157) (lf 14966964382) (lf 9060401204) (lf 8560036930209727168534)) (node (lf 3288653833) (lf 1957999) (lf 12482723868) (lf 122060287705176)) (node (lf 11585104751532957909018) (lf 3227913) (lf 136352864600136) (lf 11585104751532957909018))) (node (node (lf 80999653353768227677749252) (lf 7449731147) (lf 3391851) (lf 5682263784414951669772)) (node (lf 1302559) (lf 127558718603428) (lf 12885426187) (lf 7305658338692754096160)) (node (lf 24741897609229) (lf 2023603) (lf 1032220) (lf 24741897609229)) (node (lf 864796144299262110) (lf 3375389) (lf 6443188310) (lf 864796144299262110))) (node (node (lf 1695903) (lf 5839167571) (lf 3539321) (lf 5682272791614206427148)) (node (lf 53330676293661) (lf 135805324288199) (lf 126452897726548) (lf 7674737337554715590692)) (node (lf 11879702699) (lf 974951) (lf 13422362676) (lf 11879702699)) (node (lf 4765294659) (lf 3359031) (lf 1053968763756265568) (lf 4765294659)))) (node (node (node (lf 1335435) (lf 48933703852103) (lf 3178833) (lf 765694402843820040)) (node (lf 46732801122323) (lf 66526963769417) (lf 6040027147) (lf 828759098391920660)) (node (lf 125355869642884) (lf 136355080093896) (lf 786443) (lf 891809487940780080)) (node (lf 1387172460461703204) (lf 1720444884832141422) (lf 12885590080) (lf 1387172460461703204))) (node (node (lf 1237127) (lf 1044953874766045382) (lf 3318163) (lf 118759604551688)) (node (lf 118759605141654) (lf 1859683) (lf 125351036878859) (lf 7674737329858134196246)) (node (lf 7046832137) (lf 110621361574202983892762670) (lf 688156) (lf 936857579513495620)) (node (lf 104466155454618) (lf 3260685) (lf 737364) (lf 104466155454618))) (node (node (lf 1187979) (lf 16040730831) (lf 3342703) (lf 6272559594774731063308)) (node (lf 2080595991) (lf 61029942616135) (lf 109957203165195) (lf 7305766425083811184672)) (node (lf 96768634470540) (lf 958565) (lf 1035922479140995116) (lf 96768634470540)) (node (lf 35738356162593) (lf 3244321) (lf 1117018059967332438) (lf 35738356162593))) (node (node (lf 2214731785) (lf 12544308436063486623812) (lf 3391869) (lf 6493947545257412608012)) (node (lf 105563922088080) (lf 9076843046387410583718) (lf 1138772) (lf 7305703377987562766374)) (node (lf 11745452199) (lf 2039929) (lf 786484) (lf 11745452199)) (node (lf 55531042054213) (lf 3391803) (lf 1032288) (lf 55531042054213))))) (node (node (node (node (lf 548875) (lf 98530627489893313900199942) (lf 3547567) (lf 15436071014)) (node (lf 11879456909) (lf 12618104419557713788998) (lf 3359103) (lf 7010555458514021908492)) (node (lf 11208532131) (lf 8121032807) (lf 9060483158) (lf 891803990382641190)) (node (lf 1450033) (lf 136905775325369) (lf 16643981364) (lf 1450033))) (node (node (lf 7158066364012550996100) (lf 44535120437257) (lf 3490133) (lf 891802890870751240)) (node (lf 47830836371475) (lf 1558312547387064346) (lf 1138716) (lf 999917874464882708)) (node (lf 1035923583015338118) (lf 130857656139978) (lf 128651921178730) (lf 108863999754308)) (node (lf 1396180759832051750) (lf 3195139) (lf 13422461000) (lf 1396180759832051750))) (node (node (lf 221195) (lf 15772246211) (lf 3514795) (lf 122059078811656)) (node (lf 86871821664394) (lf 15772475619) (lf 102263641767994) (lf 6272613645666841002010)) (node (lf 90068884478223274941366282) (lf 974931) (lf 786460) (lf 1044949469739221060)) (node (lf 8523358271) (lf 3260687) (lf 1117018059967332436) (lf 8523358271))) (node (node (lf 1302667) (lf 16040714439) (lf 3252619) (lf 7305577262904345001996)) (node (lf 12819095707) (lf 108203214782563847118798886) (lf 109960223506504) (lf 828753601907441700)) (node (lf 7449485359) (lf 8121147495) (lf 1035922479141093420) (lf 7449485359)) (node (lf 106115691323553) (lf 3244331) (lf 1032278) (lf 106115691323553)))) (node (node (node (lf 1138821) (lf 1035941177416278150) (lf 3227975) (lf 666609712007053320)) (node (lf 1543675923) (lf 48934106603593) (lf 3506559) (lf 6272586620770541846548)) (node (lf 6778363941) (lf 8121032777) (lf 136348502523990) (lf 8560181054193896308774)) (node (lf 97318457409680) (lf 1121531562716496056) (lf 12482936890) (lf 97318457409680))) (node (node (lf 2483200005) (lf 48933703852041) (lf 3424599) (lf 1044926379994693640)) (node (lf 12416458903) (lf 14966964382) (lf 109955995041803) (lf 6272631657866327261206)) (node (lf 3288653861) (lf 7315742821) (lf 136348502573176) (lf 972886383511928902)) (node (lf 1531963) (lf 3547567) (lf 125357748158536) (lf 1531963))) (node (node (lf 1269899) (lf 5436465223) (lf 3457381) (lf 122060286918664)) (node (lf 18143888187405) (lf 107598678076773038304280612) (lf 105562176667712) (lf 999890387076431898)) (node (lf 1417261) (lf 679987) (lf 15435874332) (lf 1044957172629045318)) (node (lf 106115691405487) (lf 3277079) (lf 15704342612) (lf 106115691405487))) (node (node (lf 1433735) (lf 53331750363153) (lf 3449251) (lf 999880490532110348)) (node (lf 14966841503) (lf 135805726957799) (lf 6040485899) (lf 828759099465662500)) (node (lf 4228243495) (lf 8523800663) (lf 136350985551916) (lf 4228243495)) (node (lf 106115624206496) (lf 3473717) (lf 15301640288) (lf 106115624206496)))) (node (node (node (lf 1204359) (lf 48933166964805) (lf 3244363) (lf 936830091722391560)) (node (lf 12013723795) (lf 53332287332425) (lf 109960223064092) (lf 828752501322055700)) (node (lf 94569074278532) (lf 136904835899593) (lf 8456454155) (lf 7674737340853250474026)) (node (lf 483379) (lf 1007707) (lf 125356808634426) (lf 483379))) (node (node (lf 188423) (lf 128107668971721) (lf 3391835) (lf 12348588040)) (node (lf 14564139169) (lf 14966964382) (lf 5771788299) (lf 999895884366217238)) (node (lf 7046750217) (lf 69826438324327) (lf 102263037575196) (lf 127558248497256)) (node (lf 11585104749883086422042) (lf 3260681) (lf 13422805064) (lf 11585104749883086422042))) (node (node (lf 11611021453) (lf 7449731143) (lf 3244399) (lf 5903624713299868942348)) (node (lf 2214846491) (lf 15369781412) (lf 1116998269764829248) (lf 8560036935707285307424)) (node (lf 97318390292645) (lf 1859763) (lf 11543150636) (lf 97318390292645)) (node (lf 105565935485086) (lf 3391773) (lf 737366) (lf 105565935485086))) (node (node (lf 1695919) (lf 6107603027) (lf 3187075) (lf 6051225687487578062860)) (node (lf 53330676293649) (lf 135805324288167) (lf 128651921014868) (lf 999917875538624548)) (node (lf 11879702695) (lf 974935) (lf 688180) (lf 11879702695)) (node (lf 5033730115) (lf 3424567) (lf 15435874400) (lf 5033730115)))) (node (node (node (lf 1597579) (lf 57729796874311) (lf 3211601) (lf 82467935666184)) (node (lf 46732801187861) (lf 12691900403601495457864) (lf 125351036682251) (lf 891794094777991188)) (node (lf 385063) (lf 136355080077512) (lf 15301927012) (lf 7674737344151785357360)) (node (lf 1387172460461703188) (lf 14093884496544902529086) (lf 12885606464) (lf 1387172460461703188))) (node (node (lf 1368199) (lf 1663051) (lf 3375457) (lf 122058541875208)) (node (lf 1269787) (lf 7181475939) (lf 126452897726516) (lf 999907978994302998)) (node (lf 1333091880531165192) (lf 131407411994799) (lf 704540) (lf 972886377069330500)) (node (lf 104466155389082) (lf 3293453) (lf 125351037239380) (lf 104466155389082))) (node (node (lf 1187975) (lf 13893198023) (lf 3482023) (lf 6493920523659648335884)) (node (lf 4228112411) (lf 57731273252903) (lf 109960223260744) (lf 891800691847757856)) (node (lf 95119165653132) (lf 958549) (lf 11543412780) (lf 95119165653132)) (node (lf 175926223028272) (lf 3277089) (lf 1053968763756265558) (lf 175926223028272))) (node (node (lf 3288473609) (lf 12544308436063486623764) (lf 3416479) (lf 7010456379322219577356)) (node (lf 1335331) (lf 9076870068535266164902) (lf 136348502523988) (lf 891813892429758502)) (node (lf 12819226795) (lf 13872496543863466164312) (lf 15301640244) (lf 12819226795)) (node (lf 11953940559313576148996) (lf 3522875) (lf 126459138850916) (lf 11953940559313576148996))))) (node (node (node (node (lf 548883) (lf 98531217785703672605851654) (lf 3227973) (lf 15704506474)) (node (lf 11879587985) (lf 12618104419557713788950) (lf 3383707) (lf 7674737324360576057356)) (node (lf 11476983971) (lf 7047274569) (lf 125353386082390) (lf 122056931311654)) (node (lf 106114751783085) (lf 136904835801273) (lf 1032244) (lf 106114751783085))) (node (node (lf 1409359877) (lf 48933166948361) (lf 3539285) (lf 765703198936973320)) (node (lf 5838725143) (lf 1558312547386998810) (lf 9060728860) (lf 5903651740395191353366)) (node (lf 126455045701766) (lf 130857656139946) (lf 16644104312) (lf 114361557975108)) (node (lf 1396180759026647062) (lf 3227907) (lf 13422477384) (lf 1396180759026647062))) (node (node (lf 352267) (lf 1053955576127045770) (lf 3539297) (lf 1044943972181000200)) (node (lf 18143888236565) (lf 1876069) (lf 12483387450) (lf 7010483408616565243930)) (node (lf 90068884532267569981440010) (lf 974899) (lf 1035953265466703900) (lf 7969930297422576746566)) (node (lf 8523341883) (lf 3293455) (lf 125352782102612) (lf 8523341883))) (node (node (lf 1433739) (lf 16040845519) (lf 3375481) (lf 7453151215494289850380)) (node (lf 14966579355) (lf 131407277777123) (lf 9060401236) (lf 7305658340891777351716)) (node (lf 3154468903) (lf 8121147479) (lf 11543511084) (lf 3154468903)) (node (lf 106115288670369) (lf 3309867) (lf 16643981402) (lf 106115288670369)))) (node (node (node (lf 1204357) (lf 1035941177349128326) (lf 3260743) (lf 101165002031112)) (node (lf 1812111379) (lf 66526426882133) (lf 3539327) (lf 7010456383720266088468)) (node (lf 6778429477) (lf 136904835916005) (lf 9060728918) (lf 999913477626265638)) (node (lf 105564995960976) (lf 136904768684216) (lf 102263037788218) (lf 105564995960976))) (node (node (lf 11074117765) (lf 57729796874249) (lf 3490135) (lf 792726996127137800)) (node (lf 14564139159) (lf 1826974) (lf 9060384820) (lf 6494001593950499291158)) (node (lf 2617548809) (lf 7315742765) (lf 11543085084) (lf 122059079745606)) (node (lf 34638576050203) (lf 3178761) (lf 126457259802696) (lf 34638576050203))) (node (node (lf 1400971) (lf 7449747535) (lf 3506533) (lf 127558247841800)) (node (lf 1279039888305635340) (lf 107598678058756990325784612) (lf 105562176749632) (lf 891797393312874522)) (node (lf 26941055131685) (lf 111830139851395718072385586) (lf 15704342556) (lf 999917878491414608)) (node (lf 106115691405471) (lf 3162395) (lf 16643981396) (lf 106115691405471))) (node (node (lf 1695879) (lf 1513254010252492816) (lf 3473785) (lf 8559955859918876213260)) (node (lf 1318945) (lf 131407277777095) (lf 9060483156) (lf 7010555471708161441828)) (node (lf 7449468967) (lf 1040503) (lf 12482723892) (lf 7449468967)) (node (lf 869299194036617376) (lf 3506485) (lf 1117018059967332448) (lf 869299194036617376)))) (node (node (node (lf 1335431) (lf 57729259987013) (lf 3293515) (lf 122055722958856)) (node (lf 14161207443) (lf 66526963769429) (lf 109955994845195) (lf 8560036929110215540756)) (node (lf 125355869642914) (lf 136355080093924) (lf 126452897726560) (lf 891813893100847152)) (node (lf 12550824099) (lf 1007675) (lf 126456320278586) (lf 12550824099))) (node (node (lf 319495) (lf 118761216090310) (lf 3440987) (lf 108863999754248)) (node (lf 101165808402580) (lf 193520556769360) (lf 6040223755) (lf 122058139942934)) (node (lf 3288637449) (lf 61030076833839) (lf 12885426204) (lf 7674737351848366751806)) (node (lf 105015911211163) (lf 3326217) (lf 125351037157460) (lf 105015911211163))) (node (node (lf 774698310208405636) (lf 14027448519) (lf 3285391) (lf 6051198665889813790732)) (node (lf 2214846487) (lf 15571132580) (lf 109960223162440) (lf 7305703374689027883040)) (node (lf 97318390292621) (lf 135255098540210) (lf 109962706092076) (lf 97318390292621)) (node (lf 105015844126878) (lf 3522845) (lf 125351037239382) (lf 105015844126878))) (node (node (lf 7600842271574581133446) (lf 5704933443) (lf 3219847) (lf 6125012663782550487052)) (node (lf 10625612834976808796176) (lf 128108608413863) (lf 1106004) (lf 6494019617145101828134)) (node (lf 12819243183) (lf 16712130791) (lf 704564) (lf 12819243183)) (node (lf 5033746499) (lf 3522871) (lf 126452293746784) (lf 5033746499)))) (node (node (node (lf 1335443) (lf 44535120453641) (lf 3375445) (lf 936831191234035720)) (node (lf 46732801122309) (lf 16711885001) (lf 126452897726492) (lf 936830091722784788)) (node (lf 843815) (lf 1925227) (lf 125353386295396) (lf 999907980739133488)) (node (lf 11363716796102272647188) (lf 1720444884832141374) (lf 12885639232) (lf 11363716796102272647188))) (node (node (lf 1630343) (lf 12175256455500754599946) (lf 3408225) (lf 1044939574134423560)) (node (lf 50031738724379) (lf 7181492323) (lf 1105972) (lf 999913476552523798)) (node (lf 1333122667527847972) (lf 131407344877774) (lf 6443188252) (lf 122059078811716)) (node (lf 102816283967642) (lf 3162383) (lf 786516) (lf 102816283967642))) (node (node (lf 1302673) (lf 14966972619) (lf 3359091) (lf 828743704692031500)) (node (lf 4228112407) (lf 61029808365639) (lf 1026930675263766600) (lf 7674737335355692335136)) (node (lf 1433647) (lf 958517) (lf 1035922479141011500) (lf 1433647)) (node (lf 175926223028256) (lf 3457321) (lf 15435874390) (lf 175926223028256))) (node (node (lf 5435957257) (lf 12544308434414017740820) (lf 3441021) (lf 6272613637970259607564)) (node (lf 2617548835) (lf 9076870067985174806694) (lf 9060728916) (lf 122058140074022)) (node (lf 12819226791) (lf 1693419988264583272) (lf 125352782102580) (lf 12819226791)) (node (lf 1630279) (lf 3350935) (lf 136354743648356) (lf 1630279))))))
set_option maxRecDepth 524288 in
private def p12360 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x78c0a881af029e04540654151829a003400d815082a704bc096862e829f054c0a7868482a3054408a867482a3012c0268153029e19ea065c68302a21bba064c04f0cf219fc06480cb0d2119fe33c804b009e196c063867e8d171bac35681a30dc11a2613a827c8d0309f40ce867787e2109a33ac04b009e013433a86c902a21b2a339c67703461a2435380cd0ce519f6032801901550b9e17383568cef012c02686c30d16033433b46798096013c02686790d8a0334346447f8096013433e847f0d26032c340467d8cfa1b1a347c3f10d1d1dfe00c800d01410ea63c983a88d1f11cc1bf467d8d1e033433e447f818e032433041b781ca06dc06140e1810e038403b441982e60632102c47f04090f2e3bf82a48013106400443bd8202014c1de878a831300d41e54055831201540ad40e381c6024c05547a784ba1e9a0bec0e5036e05f23d8c1c70eaa1d643b647af8b0a0c242be44878382121a3d6c273051609f23d4c2730f511eae15c844309191ea6145839f04fa108c24547a783f2082a3cbc28f0f2e09f23d0c1c103751e7e21f82b68f2f109423883808f27108c13e41d386c60e020bec17d03a51e46234838081a30274068476f82920c9a3b0c149037106d60c981b4819f011402180f3019d121e07781ea855309d4154400f801e0452241c2c5064912060158219040e11fe3d0804088fb02240c6447b82ee078423a447784ea0a8a23ac089031d11b60bc818c88cb07840bb818e839f073c03b418381da060a231c26703a10f3e131820e8307060c3b0420d84c608321ddc2c3065506c60c981b08773066c1f5840103b907460c183428183024406a83b907760f3c1ee80c101ee06b40ec81d088bb110c15b43ab84a20eaa0a1c04702850e761c8839c88b7035c3c94459849a1e5a1cdc3910edd08ae116822a808300cc020432387260c8a153c395054d0a8e1ca82a2859f0d6c16740c1808a03020a2c0470289081e01c820680a7010c029424180920902102c0390409082601c8208815300d4054423f809208fa0cfc35f033d06761af819c83430d7c0d0427f86ba09fa13ec35d04f9066e1af819a828f011c0a3437f86b20dfa1cbc391073506c61cb81b085530e5415442a5872a0a920dac397036906ce1cb81b287070d641c1427b86ba09ea1d0c39107410b2e1ad82ca859b0d6c166445788da118a216c46d08590fd623683f4888b11f423d43d588fa0f521d3c465074d101623a87908807101420143fd880a0ff21f8c40507e10f5e20283d688871114221442f888a10ba212c4450849114622e8450889b1174226434f890e0d3a1ffc3ff08b510ee21d84588863115c21843dd88ae0f721d2c47707490e66241839888f711ec1cc445f89020e621d4c47f07310d3e22f834e80130ea400443a7874e00221d2c3a50011023e06a808e8f1b095c3cf447986be11e23bbc3950f190e7e1c8839e824f00f40934125807a0492094c03d0251052e027814a841700fc10540ab807602aa062c04d0189030e02680c2841b00fc106412b807a04aa047c045011e031c060420f807e083a20cc3ff08310f3e23a83ce824700f400f81228893043c22443c5807a1dda02cc3c500b11e96044825900ed1e8e0bc818e8f4310241d743ab806601241d587948f3f00f411882f70419104e23b84128f3b013c0b980768f3700cc3cd43cb80b20f2c054479b8082000c102424780a2091a3ccc03d02ea01da1dfc07503190e8e02c83a3077d1e56125803303ee1e523cbc0330f2b087c10343c9879201623c9c03301511e461df805888c311f4230834e845300cc015822900811e3e0a6818a8237002402c811b07490f9e21d83e6880f1194203441187fe10421e0c3c100b10f6e1ed80f6828706bc0a1478d84f20a923c1c03d0f051e2e02381428f030d643c04789810e079c3c343fb88fa0fea1dec3e708760ef23c3c175031d00be025808502b200ba3c2c39908d211f423d43df88ba0f7a3c1c1750eed11ae23582b88f030d8c1bf477f891210d623e8434878f0f1c02c477d885e1114246442188fa10821cfc36d073d11e60c9819a87c311d41f043db87b60ece23283b287f3121c1fc4057869e0e6423c845e805f00bc02b43e388ee0f8a1d5c41100b20eac1e443c3878601623bdc1f300b2081c1e1840d88ca10321e5c3cb08ca0f0a229c03d02450f4622b83d087b30f64204c4750811046e23b83c0822f11f42294011822e004408d4779807a05fc3bbc10502450fde3ac837c873b0d8c1ce43ad875a0fda3bac3630ed9106e23483eb88fa0faa1d1c3a3083609ba3b9c37104060a123b8c2b906ba09cc220842304f91dbe1b7839e87e7121c1f9476d87220e7a242c485090e0fa21c0c3590701118e231834e884711b42114433890e10ca3b5c2850ed3107c214c48708511d9e15b846b88d611b4220476586de07140d2476386ba0a34139827a8c8f014412e81f9048d0f3602f8063055908ae115821b0c8d0bce22b83cc85d30ba4179835688970e64225846d08fd1d8613380768ebf0ddc1c640fb80ba01ac07d475d86ee0e2a3adc08703ce063a157c17906850aae1578073055511e6243847888930d641bf82cd08d211f4224439d86fe0e743acc4670eaf121c242475586b20da41c0412b820e05ec0954753872a09e4151413f823e04fa1bec35906f9) (ReplayFast.packedGroup 6 0x8a6114823f0166076a11fc23f04420864078821100de01741388740847f015c10d80f1042201bc02e803f04e21d1a117c3eb034108ae17e835105f108a6078821100de017401f822904e21a8a114c0f104220864203869e83b701bc02e8211007e03c4138872b04321c9a078c1c303b6089401f80f10e7d08761b1839684370a6c148850c83b7070c01f80f10c89070e02b821b043a084c293838308d2108427b87630a1504fe0fb823e814f11a41f5819a80af015c1158281014e0e1c09f806d00ba00fc01e81c30dfa063c20b41c3843e084c31a413f84560a7c27140a780ae029c078822e814f0a04037806d00d6029c0ea813f09ca0c1c264413f853e08aa09ec0ef016d029e140822b0512015c1c2829f0992137426b84d909560d740c8827308e6066c1f78425088609ec15c83e9010212ac0c8819b07da0f7c1ba8491007e00f4018800b002e0fcc2148285050e093405381f3027a138424082fb08760aec08c8609069d04f608f81a50386076c202813f027a0ebc1144281835208ac02b829d07120ddc078822f055a117401e82810dfd0ab614f84e0853b08ac14f84e3055a0c3c14e809909ee08ac1448414855b015c115829f00de01ac01f84e309ee14740fd82ad0c82087c39f42db84e61dca14ec22b053e0a7402b82db0769105628c85210a1609cc3b987690f590ed614e822b051200ec26e84d7016e13640778770853b0ed4115829f00ae00fc14e8414876b08ac14f83b5082b11fc26b43b58c6a015c01f82130c6d0b6e01f82db043e089434e42db807e184c1098610853b087c112872485030b7439a422f807e0a043a6822f0c890a0610f821d0c9d08ae078822a847709cc13d422b845600f400580170c9a1c4409781350dea1d441da8118845700fc01e803b045606a407886ff07161cbc35b8377050108ae02b8269007e0a74115823b06260b6a140c28108290ee60c883b884570a7402b806d00ba00fc005801704560464271821b045a1894096818f0c6508ae01f83b50456047c270837708750ed618782da853b015c01f803d053a0ed423a80f10e1511d6134803f092a08ec18a847509720a2c25944758016005c08c805d00da063c01e803b093e1abc371828108e9127e01e803b026e142c14086aa886307cc24043b5807a03c4315429d80ae09a41bd806d00ba00fc01e803b0016005c252823b062a04640c784a9053a04c430c429d8952093424f803d007601fc1da86ab05020a74218839c876b00f401d813700521abc0208281076a10c414e44a9807e00f431486e7026e1bea252c05709ae127e01f803d043608b4314405781e2015a24ac4e3052a146223ac10f0a0d0b6e08f852080af0b6c0d48057093e00f4388874f0a161254036813308ea1c8224fc0570a1600ec24f86bf094a125401d803d0d6201b423a81330d6912960d482da893f0b6c0d4803f0a160a043a48057092a00f401f870b00da04cc23a871e892b00fc01d864d0c420a043224447838a1c0a16dc05701e20b6a20ac11f0a110b6e399803f0e5e00ec35b81318502142a078c06f00d60aca02bc29f00ae01ac03782b3070e105202bc28900da01ac01f803d053e0b6c0d48385016602d40ea849501e20bf402b83330a1e14141b7849e81e3111c078405786ea00fc01e843b05f60bf415d82c5066604c427f84c30a3e14941ae82730322015a098c49f099e04c425c449f88060e5a098c1c50261125616c811f01e10b6e035806f05661174144838906c20ddc16d84950406145c27982b7087e10843d6849f013a12f224ac29f0512135c26e82b7087e10843d6847f892a027425542db80d601bc159803d0a1e141428482b7087a1d5c1cb82e105b61c4a22ec03f0e5d100e22e848c860f07141598722826306441b7839b0912122c1f583f50336069409781310c7d085e0e2839b040307740c4c403091d015e196839300ad03d6036805d031d03c601e80f109c2145c279850904e60dd415b843f08821084216827b050a085c10c862c81e300fc01e803b08fe13642828493099a12cc183837303221b54359870d0d2e0adc07a80f1011a0804220818907ea070c0d2447f894a137426b847f056d129601f803d060e080c386447f84e610fc22083eb085a1dcc2558191033611ce084810f05ae137a223c51709e6134425e8191056e10fc220844707d610b4201819b025a0774284827306ea068c143443b807e00f416082fa882f00fc31b81330e2d1056398840780de0174138439d876a103c10f879a868f101c20a426584ca082a1a2c241067210ec20b42cb807a049400d807683db0af416541e3868a0d1c3404151858205420efc1c503bd075e16082d082b70ddc1c4415388520a1a0a8c31105a1032e00d84528193109413d404b86660e82006c67d001a131c02584a880cf06741f884730701012e02580670036114c0f381e10efe1294064847f035e032a025c04b009e056a032c44d07d9016e0c8819c801b131c33e806500360534006811500b6019c00d8453009e1b840a981510dd1054e02780670036114c0f0868a80b7019c00d8453029a016c02781530c4e04dc0c686f682a7013c09781530c3607840d1863082a304cc311414f86b2071c1ce406580ce053402d818d00c9032e025804d0ce611fa032c06700ca032c0eb81ec81970534025800d0036)) (q (ReplayFast.packedGroup 6 0xe04234842100761eb422d8099013d02de15c809f81de02da040c327028206d202ec23d064900c61ec806f00d60acc078851908d60dec0ec83610062005400583db054208441bc82d9070211c4221805d089e014c0e38081092608ac273408183b20d841a980f709d6131413c844480bb0e04238844308ce10a4234843508420d64018850f09fe144c3d6827308b60e543a98777056e027c2178287050a020406b81f704a202f411a8103023a01721edc64d007a1c441cb87330e72078426743d9805e11aa1cbc03d00761c440d186c081ef09cc234846708e210843ab842908860d043d6823b0eea087414282b7057202740f980d904aa020407b83d9040d0ac605f8776846b00f431586cd0082031c1ed4223813a016a0edc4ff0f5a02742534195832a06920a9c273050903c6235851909660a4c037806b0566130c078803d007e1c2c01d86bd0346113a078c5190966130c037806b056611ac149837b007a054c388862b03b61c4c0788255007a18ac15882350e1e1c1c1bc807f05b210c20edc4b305260dec18082230956076c261415386c2054c13984ae85bb0b8416e4153889e068c0a9831c845705c415b82b9049e020406c8059080a0f741d780f7013a028430b80070d41076e01f822b091a110c0ed82b684570d8401f803d072e0ccc115837888d7015c293445b852e11aa11cc421047508163b7814908e5076e1348238800f089401580408003076c10f82f308b6001c000820483db0d6c0f640b5816a11da007c01f001d133e0998720828b0c840a243bd86b20ef2245c1810249014e1b1805287eb0fd42454475823e1d920e7c37f0f0211d20e6c1cd039d133613c85608993018402f81d487970db413c83cb072d131e3be8286888b11a423384350eae111415244bd85260a5c2ac415382a6119a217c369085d12e61b6827907961db2254c7ab0ed912160c584850891129608f82e485af0d6c16b40b5886e108c05a4295852a0a2c2d344818902155a24fc7670701125613a82a4882b00940dc422986c611d20ccc3050b01065e1ac8228809b013402781bc804b065c0cc8024874310543a9438d861e0e32100c2010741124614f875e8903042c224447f838a0e7a23ac36506ce1782239c355037111ae2358380889f1d542338757073511163ba80bd0f410ee60e283b883db0cc422240c983da0324227445d852a07ec13d442f832211843c843df851a09cc1ef4407880e16f21a0c443085e10941b6827306810c1e18387ac889709cc1ef805a814f029c3aa44498322066a1c2c385073110ee14782970bad106e2f88417852e0bf217dc365060a0bea1fbc3f70bdd02de0d580b685af0e4c15e832d08960b32053c191014d08fe11f82d6882b10d43cf4407852616da1fbc28b0bb50ef61c982bf06ca11841de419d88d20fac210819c87bf19dc13e42ef87220bba1dec46906fd0ed604e854c87570c3c0eb439d866a16ba1c3c3350b910d161178468868309ec1428213056d0cfe1848448823309cc19f40138026046219fc09d06ce1e5a183c42707e2016a17ec191013a0c1c3aa411382260b5217cc551013a173a177c44508d21e0216ec2dd01e10ac601384aa855b05cc0c74265865a170a0cec27d069a0672114c7850705089e129834484370dbc3d841db80fe0e720e1c07f0755050e01b841481c305dc07040e782d2050a062c0e7018906de0bc875a831707141cd415986da0e5a098c1750251046e0828126822b02743d440f186c60fdc1cb40e985de0992066c2f10251031612f82b0818303a40ea4091867e01d41a0405d808a024406d811a805f00bc277829309cd00be14b828f0a09009e0178027042201bc02e827100760ed410c821f0d7102d613a827a80a70e5c3ac8380805f08a401780f100de01ac159864a805f08a40138223043e0864029802f04221d141c382a080a70844037805d04e2009c029821f044208643a04053855a04c4013402f83b6009c11481c30c71009e013803f0422101c078872a804f009c1ef803f045202d4017822d044e1cea017c73d044a1d1a013c3df007e009c36c802f0dae00fc01d86a9007a1b4c0d186db08f61b7411286de805f0f7c013803d007e04cc36940278452009c1ef803f007a106c1ef803f007a089417e803f0e35009e017822907be086c04c803f007a00ec05b80c501e21c2435d86d1004e078417c4027804e00ec01f86bb007a1c2403d806d00d6017409786f3031605640a6868700a6068c0608736818b0f7c10d80f1002a01ac06181ad007e00f438480c502da059c39b81b70e29031601f803d0e1201ec013800b002e04bc3798115029a05640aa8687077a1c52017c22907be086c01f803d019a03143848687087600bc20b443b807e00f420dc70902661c72062c21b00d600541ef8225018a031c01f86ce882f04bc3794415808e04041d243df842201bc02e8271007e03c432143b580761874109861e870b0fc40d0437586ea18dc113872486eb088410a8634863b0d9c1c0431b86fe0c1e20d819c85fb04cc38242fb8d1e016a10dc21b0a310be60d1873684530844203421b842201bc02e80f10452086c13886148437015c10d80f104520844037805d05f209c431c42f9816608a4156c06f00ba084407882710c910a7615e832d05990a0616082d2847f0c7418d82c105a9) (q (ReplayFast.packedGroup 6 0xaba010c0f90ca9007e12480e6801f007c32c800f0ca200dc30681a30042198201bc01f0cb201f40078651003e196432f81a30cc2006c01b401f803e006c229807503bd00de0f081d4804305dc099865c802b04ec32e400f801e005433881790cba060400cc0c50cb1005600a800f0126194c0228097012a05ac00c865d02ea1964010806d0c1a04d4337803705d2199201bc659006e09541e0805f00f619a407e865480db008400780190cba05d432c80370126194c00a804502d603bc1e0865f0c1a01ec04640218126194c00780190cba05dc33081730cb606bc0ba8659020201d40b5802107c6051c18f8321048e199a00cc0c50cb2183400f8095012e04ec337812705ea01b200ac00f00ea024c32980150032035406e86550cc203840bf860d0cba018e0998658801f006400a801b00c601dc007866102461964062865d0cbe05860f084c8829711ec32f406380c6003c33081230cb2031432e8183031d003e0078161001e048c32c8097012a052c0d3866f026a18320a5c343001f005400c801b001e01e402f80770cd20964336400f8ce2003c33680ef00420f3c332865f0246196417080370126194c022816b01ba0f0c1d9840d0356000c30640ef84aa094c0e9400f8ce2003c33680ef01cf006c15a400f8126194c06e81c10246196401b8095003e052c32d8101035a039c0a6860d025e003c32b41ad808a05ac1f183c104aa094c33286470ccd052e0dd814a82d7057c00f84530cb205b4330816b036a19b20b5c65902de0596338816184ce19b20aac2630cd9051602f80068287093c0b883c2818700dc32d8047075e101432f80ad8cc2037c32880d9011b02b432a408b875e10241d8821108f608c433086650cc605b40f9808d0cb604040a1808b018605e4338825505c2081a061c08d0cb611ec33083af07c2006c23e814d0f16039c0d680c30ca502360b9808c808307cc12a821505b2081c20883b70056041c32a80410cb203f403ec0c50cb9010601581f304aa085416c820708220edc0a2865d00fa01020a2c2150056041c3c48654820f01ec02040fd8cb203ae32f847b0cc202b40d1865081a7084c3bd407f82d60512038c2d900e204c432c407185b20b843388267055d001e003866280bf01fc30640038082000c103401b803601c402f80a583461962046c15508f9006e00d866080e701f430640718ca203ac336405f8c1a017c0388453020a195c09b865d031e183432f81370cba079c0f08655014a19bc306807b0cc2034c039805f00e200cc1e280670252195c32d82f705e21994338825502d20ecc0468211043e03b61388668814b1834038813901c500a60aa818c803703b43364017820e196c02381050ca205840bf866d01da0b641e686570ca219b407e801b002e01dc12c825f0cd2199c30681f7007200a43ca81c3081602941d24161820e196c08286570036005c0b5867102ca04960b5867102c219740ec81248413019c32d41fd84be19b20efc2b50cd9076e0d1866083b3183417881390cdd0496044866903b21834097865900c2077c33281db0249077e04386550c1a035c0238033011219a403c821f011a19b41d783b3080a05a40b5866108c619c20edc02300c6083a0ecc24b049a074e33380570cc906d607682b482d3011c0b483c28307078432f417d815619420b2c1830cd903e60f3865e800b031432c810508aa103400282d9024d001610f84590f2a001433380c10cd9038e1e2865681b7196c0be8652818b04cc30640c184be014401e80d3018a194c06e80d501b6198432a865102fe01dc07c80c081071944071865e800b00140b28083049a00e41d141ab815e1834110866a81c702b432a80d501c6194a0d3c2ed05cd00c60188321083a104c120419584f20a120c4c273051e09f2054c0a90315007600e820e8243013c02883ba823b09840e8410386d21a3c22440fb8696066a07bc373094903be133825f0905032e08f819481770db4263876c817307d4120834703f902de11d82730ed502a60c481de81430c2c2ff409f819601da046c029008101b6175835680d70b0418782d280cf041c0bd845280af09740fc820e806b00d401b81a68063092c137402f85860c9a005c4bf0062002c235850b0512146418e84670eae0d9c1ac806f00d60acc01f803b032200bc1c8839f08fe014c199805700ce068c17086bc80cf00fc01e803b0e161ac416f8283069d015e1b3828901ee00fc01e84f305fe0b1416082bb09ea13c4132833e805f002c235850b0512146418e84690842076a013c2c50edd002e037806b056614ac02b802f03a6119c3ab800b072e0e7a005c0570a5600bc005806f00d60acc013803f007a00ec3a587110d821a94029844f05ba0954104808d01be103c17980a8805f00bc02bc51900ce142c145805709f9019e295800b00de01ac15980b70a3200f401d87110d8202e407782b9087a1d5c0d1839e8017005400580a08063015c0188067051200ec07d81ab0175019e02b80670062027c037806b0566040c296806d00d600f40ea8446820701bc03582b300ae019c2968031013e01b40ea81c5042e04cc31e40b780ae143204fc05709a9019e1b0838108ce1d5c04f80670316130a033c51906c20e04238844306f600c401d819100ce026405b40f182420b9204fc50b0a3200c41b084cb06f6) (ReplayFast.packedGroup 6 0x24e1c883930c0d023618683050b5d003e04e800e811709cc05d87a909520264051813c811308e4244408586c6127a020c273013a010413e407180e201fc23483eb0b5a15cc041c191021e066a033c1c7073602fc033848880ff0da41bf407980f216b2005c00b082901f600581cc804b002c012407b865a16c203cc3310aad01de1c885b480eb027418340738322015a038c07106120c342d64071814216ca037c00304c21dba034c35f013a0e12017c149005d019e1fd843503660d341524065852e1a22031c365060a0dfa030c3110501017e15f80f680af0da418d4051807e15fa027c58d0a6602742b740418cee067a01fc5c70836152a01ec1c7073d005e1b5801680770a341a0403784a204fa019c32d019100c60bf812880570dcc0654021846603a200fc0f3015100761ac82ee8037047c38040198626124200bc2bf066a0b9200ac10b021a15f2007c35d075100361af845f073211341f880fb0599001e08781a100ca0b3a002c1f7044d000e0a4832a800300040428157083100060068659000a19440008003000e1e0c32b81250411003632f80030002058c32e816d02c21982003c00d0cb90006000801f0cd9000600780070cb20014328800300f20184306845302521de432b8137027219743378089010e0bdc33486550cca005c0004007801e0014328800300f2183401981330cba197c044808703c219a432a80d7002a10141d78006802b011c02280da800f000c03c80070c19003e00286510cc20294006865d0cc2183400180050ca2022433480df00f200cc033865b02d20ecc0a2400d8c1a04dc099800d0cae041432c400d80060184306813308a61962002c00f003602aa001c0030032000c039860d006600740af818102f619c432d8047005619a412780150cca04dc32b8005001a0b6419c83210cda199c06080d30cc50036006860c802b00540158669003a05ec32d81810ce2183401082f70cc61e9c02b8666802b1834001802b0cd204ec33780150062199200ac60d05ee005433640318cc61834001865f003a04dc32b802b0cd207fc0f982370236183401982d908b202bc206807d0ca100ae001860d005604ec337402b80561e34332402b8c1a00ac006c00302360032015c01d030219c40bd865b008e05fc330815f0006198c0f982d904aa01cc30680330cbe198c10c8041040e19ac20680af0786037c32840218c1a19bc09d8002803b000c306813701c5003609b86568007197404b866f0006003432c82f70261003601086690cba000c01f801b006e0034127824b0ce2199c0bc805100ed003601b865f0cba000c01f801b003a19c40bc87a300ee00340f0804c803b197401b8003007e003c00d801d0cce014403a8076803b197400e802b0cb6059c010866900be1834019803b008e0f1c1f383c907fe0404018832102ee0cec0a381c70cc100ee32f865d08ca02b201bc65d02aa000a018c047078e0f9c046402b8c1a04bc04940218cba025c337800304ae08c41384003803a025c3328069000600dc338803104e2198c0f9860d0cc600ac1088255040e10441db802080630254332860d0cc6086433280970006198c0f980370ce2095400e860d0066081c206814b0062063c330865502e601ec031403181d6000e0348665003a006c33480030cce00f432d804f0f3a1e6432c8071007619443068031038605b4045403181ae037c018403d8cca007430686690006199c03f803d0cb2059c0378083038500f6034801b007a05d404f407f8006199c332866900fe02563c3865880ff0074306879508160f8c080816703861e8c32f8671015a01fc0bb878e800719a4034800f003601443cc86590006063c03ac1770cc2068c0be4071803603d43ce400380d2006c02887990cb21994001867102f201dc01d865100df197c0f081da80070934306821f00be0074019816f025e195c32f81e703c2195433080d90052196c0618169081a000a034c66500ea063c00e806f0cb201a4334807102c9022e0c1866080e318340b7865f03c202b40e1808a80df0efc033878302b901a603a806f00d2006c3d2866c80630254330401d818a196400e87a30ce20b84332803100e219a412b827080e3007415680970cde00743d18671018a1964170866505b200c43d386670c1a196c33180578642094c015822501720b1c18c4031812e19bc00e87a30ce208c43318155003600fc3ce865b05b2015c334824f00be183433381f500610076062865905b2183400e846d031a19c403a815f02ee05cc170865b0cca198c015807104161e9c0f8866701da094c306805f006308940184071812e19bc3068211046219a402f824f018600860838020803b0b6400d818700e2199401f866d04c6007403b407180e219b2062c2d90261025e3068135027219643c18656812b079432a40938cba195c014c173005102360c6814d00fd022e0fe8666802b098c00a820e80fb017c0bf817b0302198432d867101be011c0a14015802a19ac116805f004607c40fc8667049604ac245865b006219c200ac20d046619bc098801480db0b0c16a40638cb603640b4403780da183401b865d0cde018c03080cc80db19bc01b865d04b6006c30681330cb2060417882ca806f19bc12d8089006e09c417886590c1a0844331802b0cbe06dc32a8107011604bc32b403784b6)))) (q (q (ReplayFast.packedGroup 6 0xf4005857b0a7e16fc02285d2811702840664089882e027417d85ea810f0074050809480af0a6402b40838aba158408c852e80df11dc3a985b880770dec01d40598a92019406285c2802b0054032403b80760192006c1110019013e23c804e80af0a6c2df400180020162025c001074d01260bf817503dd011e18b803d06310036198800c808b088c04e83de8087027402b403d853e00a200ac5ed0bb215a41498015014d00ee0c8803c8003000401d8369011a0dfa01dc46907aa130402280430946034427c40018a36128c02280490002033c1e98433054e1442000c00109a500be109800a8003146c294802f096e00a4276829f09b6140c0d48043008e1454155803b091a0e7c0e081e9012e126c04e80010d3100be014829f03520114021804b08720f5c017806f09d2034424c406f835200a40258435087e0a24022806f0a02032c25c406f84f200a414f804b08720f5c21b842d08460a24022804301a201bc2918773092d01be1d5800b08ba1272017c04b086e10b421184b5095a12c413c845d005e12ec05985228097011402482a90ea613a201ec19b00ed00a60d480830eba17d41c7875d007a0c5401485df05221ccc10680ac80530e3c3ae8089007a0c54302838b06a20d4c2d3804b0382071c014858880971ea42d14029837207a40f5808700520b5201ec08b007a0534008810b05561bc201ec08b01120e3c180838b06c20d441a9875d0122043c11781a109120fb41f4844d07f20a7401e85f70aca17cc0378593038e06c40a0804b064d01be037876f03a21d8201ec08b01220e3c180810f011206841f6844d053a0fbc212822f09121d7404f87ad0b96022c048810f071e0c04044822f091206841f7842507da113414e809f0f5a1d741cf803d0382156c1c783010116043c14e838b0eba180c1a987610b2d027e1c583530eba17842af85dd073607040e387610b2102463ae85fc81171d742c040898eba020c2c080830eba0ed43ae85c901071d7401c8031806204c40f4407b8606002a03cc191090a071410b812d01b5019e03382b8804b0274003c10f0342001c01283ee80ef01942c240718446027c1f44065814602341c1846908e2108421a844300c9017613a805c80d700742be4039823e00e2020c6950d3604dc307403985561bfa017c28d05b5002601c8049001100ae17c8584804b1094054401b88060562007c37b047d002e005800f011a16ca005c5b5001e16cc0388573001e16cc3c0846907d6002c08484488017003c2d9878108ce1d5c16a82c1058602bc10e40038586044c0a4876f000602ec0058025023a034c064400f8b5600ac00d802f00f215cc03b85390b4a16ac2d48275052a003a017c5b50ae606440e3858b06de006c2d6835b00ee020c1f4802f029216c415e834f0b4a09d42d4402f8a72006c2d68573021e01dc017807b00d21692017c5b5038e162c0e081bd017a06e41aa801b0b5a15cc04183e90866000c11e85a905521692015c0890b49006e2da801b0b16071c06b80b30b4e16bc01583ad017d006e06b85b5003606140208599038a00bc1bb838d0512169c2d2808b0b5500be0c280410b3215cc2d785b5038a064401740418ae6064406b85b503d202cc0e085af005f047c06d401b8ae606442d3801b021214e42d285ab052a010200dc5730036155c06b80b30b5e042c08f86ed02621b9200dc0d7005e02cc2d7801b0172036408f806b0df2024415782c300dd01ae06b83ab01ba1c0200dc0d700d616bc06c806d01221c64098801a805f15cc2da836f0b3207141dc820103ba0424199840107d61204017806b015d037608f85ae81b70dbc0d283f507350366199802f015d035e1d585af0b6a15cc0c881a90b3211d41d6848f031500ae0e3802a818f0234081405d88d2119c21a875700b902fe247839e8103064c1b68391017e09e41e582b1066610dc21c845707fa0aec04040ab821e0b5a044c5a70ae616d408a853880fb02240ac4067818e1dda011c24300f9004e0118012803b0c2400e80ab0b0d0076033832d0039019e033878108d20fac041858281ab0ccc241405d843a017415140d382921d84037805500f9019e3c084670eae11a41f580d5010614c42bc8067043a0e6c069856e81ab00743c08469072207b41b1835b0aaa158c08181910592133423040658a6215e42ba857b052e019424a80c7057103260a48027067a032204cc3730131022e1b6808a81a7070419982048197121c15c405d86660172062c09d03c606741be40c18216040a01bc0c1018a032c14b85c2801307dc0048036819b0fdc2e240c5818a17b2065c0c5066212f2064c1b903aa06e407281be818303042b640c58662159a061c5d1070e1732060c3310bfd02ee12283ba815f02bc2d840ad86ea02b205cc7830ef207a2056c0ad0e5102ce187815a815f0e742da40ad8c76086439640ab86d20dfc23483eb010502a61a4827e81330afc19b80f0809b0db40ca400b809a002a047c6890572023c24a40958b8602642be408d812a0664046809506f605443d74095812a02340a883090b86152404e822307de10940c485d8814b08ec29e40a38af60a5c2ba40a18876101a046c0a1011901c61bd807081430c34180837b03ae01c204fc7570315026617e8548812f02c405981ea809f013c0d04095860a177c2e481190a99) (ReplayFast.packedGroup 5 0x56c18080050b7e15142f6804500490016000800902b60c040598019000a000c00585d9008a001a005c30700050016000800902b60c0405982d9000600a414485b90ba2170c08780ab034208bc1f4842b0912010c219839f02b201bc026817100090026000815b060202cc00c800306be00a400a801b0722004427d853b0b86043c00680ab0aba173402182ab0012020437882690b1a004c00b8021001500460008391002a000c0148289013a09cc2a4810f001a01142978011004600cc19984270a9e0fc4013804e8037000c2e8809d0aa50056001853d013a16e2007c0490251000e001803d0001000e0018015001e15f200ac5750aee15ec2c08001003a0dc413980290512054c215842d0a62108421a844104fa019c0214003800200f400081a9002a00a414485770aea09cc022827b0066107c2c187570036161c0ac800301a9006e00081a90aea011400d82c7008d006e00085750aee00a4144815b071216041b0801d016d0056000830100f6056c2c0400b80161904325802f0c89002e005802b005a1cfa005c74300161d22007c3ab0001002600a801b07420ccc11e8482800708f405a80428003003c001800900ee0004183401b802a006a005c219001500b610f800a80570894005401d8406002a00ac29100150046145807c80030004015400f8002178a004c0010bf1000e2e780018012021c161812100ca003c000806d05a2042418080030086073c23483eb08f2164c016805d0b19003e0328001003a003c00883050a8e02242e040118106042c0078011000200741bd83170a92170c02c860b006e01a2007c08d01820024000806d0ad614bc0848063001e0d12000c001003a0054000801d00120dec01a80270666022c0298050806b000400e837b01161d5423387570c021dd40e3859480030544000800b061a01fc23483eb021200ea011c0a50a7500261bd8077010e0024048800180c20002004c08d039e11a41f58035011a01940048297004500d604681cf08de114406185cd00be1722016c535082e163a011c2230a89005e102814906520154011400f8aaa02742ae400984520df4237845108d2045c1bd8077012603142a7854d0aa612840c8810300e60afc04c8335002e0ef4016809b05c6053c07f827704ea012c0cb800907ca0cbc3c583228003003c005801d00d600fc1b18057012a010c0c880850702086c227826b04da11a423384710392072c210843507e6110c01a800107a2023c2e14095803a150c17e85be81230424063404583f6002a021c5e90086167c03c8578808701142f385790a8202340c880430b7501162bc80450b76175403a8540808b)) (q (ReplayFast.packedGroup 2 0x160008570800717442ba800100f2166a000c001035200040058009000a000c01482890072177c003844b0b7d002e0008009000a00a408d8131001e02c402040078012002c1f784250f5a001a005c00900b6000a004c009000a00c401c854c8013000c04e8007800a00c401c85c8800b000400180190166) (q (ReplayFast.packedGroup 1 0x6005800300f20002001c5870bf617442f280750aa500060018007000a01d4000400b800a14c400f85868003000429b400980021682003c0010b39) (ReplayFast.packedGroup 0 0x180010b7e15ec00480710a89)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12360 : (runProg 5 (evenMask 217) (s12360,get4 s12360 0) p12360).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h47 h56 h64 h68 h76 h84 h90 h91 h98 h102 h107 h110 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u109 := (R u126 (R u110 (R u102 Z2382 102) 110) 126)
  have u112 := (R u126 (R u110 (R u102 Z2388 102) 110) 126)
  have u106 := (R u126 (R u110 (R u102 Z2391 102) 110) 126)
  have u78 := (R u126 (R u110 (R u102 Z2394 102) 110) 126)
  have good : Claims4 f s12360 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1771,Z3615,(R (R (R Z5861 u56 56) u120 120) u127 127)⟩,⟨(R u7 Z343 7),Z2198,Z3877,Z6937⟩,⟨(R u1 Z823 1),Z2666,(R (R Z4587 u106 106) u127 127),(R Z7596 u28 28)⟩,⟨(R u71 Z1174 71),(R (R Z3094 u28 28) u64 64),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u71 Z1174 71)⟩⟩,⟨⟨(R u65 Z32 65),Z1827,Z3708,(R (R Z6761 u47 47) u68 68)⟩,⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z2289 u106 106) u107 107) u112 112),(R (R (R Z4109 u56 56) u78 78) u120 120),(R (R Z7149 u47 47) u98 98)⟩,⟨(R u27 Z935 27),Z2735,(R (R Z4698 u56 56) u120 120),(R Z7727 u47 47)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z3237 u47 47),(R (R (R Z5635 u56 56) u112 112) u120 120),(R (R Z1314 u28 28) u30 30)⟩⟩,⟨⟨(R Z163 u12 12),(R Z1894 u38 38),Z3760,(R (R (R Z6860 u47 47) u68 68) u98 98)⟩,⟨Z620,(R u121 Z2535 121),(R (R (R Z4303 u56 56) u90 90) u120 120),(R Z7287 u47 47)⟩,⟨Z1023,(R (R Z2873 u120 120) u127 127),(R (R (R (R Z5033 u56 56) u78 78) u109 109) u120 120),(R Z7808 u98 98)⟩,⟨Z1553,Z3384,(R Z5774 u106 106),Z1553⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z2019 71),Z3835,Z6892⟩,⟨(R u71 Z739 71),Z2632,Z4494,Z7489⟩,⟨(R u7 Z1132 7),Z3018,(R (R (R Z5282 u56 56) u107 107) u120 120),(R u7 Z1132 7)⟩,⟨Z1637,Z3517,(R (R Z5810 u107 107) u127 127),Z1637⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),Z1790,Z3642,(R Z5975 u68 68)⟩,⟨(R u71 Z370 71),Z2242,Z3882,Z7037⟩,⟨Z864,(R u20 Z2681 20),(R Z4602 u107 107),Z7613⟩,⟨Z1222,(R (R Z3119 u122 122) u128 128),Z5527,Z1222⟩⟩,⟨⟨(R u1 Z38 1),Z1834,Z3716,(R Z6811 u68 68)⟩,⟨(R Z515 u12 12),(R Z2320 u46 46),(R (R Z4244 u56 56) u120 120),Z7195⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z2769 u118 118) u125 125),(R (R Z4723 u56 56) u120 120),(R (R Z7744 u28 28) u98 98)⟩,⟨(R u76 Z1439 76),Z3327,(R (R (R Z5684 u56 56) u109 109) u120 120),(R u76 Z1439 76)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1977,Z3776,(R Z6874 u68 68)⟩,⟨Z654,Z2567,Z4422,Z7308⟩,⟨Z1058,(R u57 Z2945 57),(R (R (R Z5044 u56 56) u78 78) u120 120),(R Z7824 u47 47)⟩,⟨(R u27 Z1571 27),Z3390,(R (R (R Z5780 u56 56) u106 106) u120 120),(R u27 Z1571 27)⟩⟩,⟨⟨(R u71 Z326 71),Z2030,Z3859,Z6896⟩,⟨(R u71 Z748 71),Z2642,(R (R Z4555 u106 106) u107 107),Z7501⟩,⟨(R u7 Z1143 7),(R u57 (R u27 Z3022 27) 57),(R (R Z5300 u56 56) u120 120),(R u7 Z1143 7)⟩,⟨(R (R Z1654 u94 94) u128 128),Z3563,(R (R (R (R Z5836 u56 56) u109 109) u120 120) u127 127),(R (R Z1654 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1818,Z3651,(R (R Z6740 u68 68) u98 98)⟩,⟨(R u1 Z398 1),Z2247,Z3927,Z7070⟩,⟨Z882,Z2695,(R (R (R Z4639 u56 56) u109 109) u120 120),(R Z7627 u47 47)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u62 (R u57 Z3125 57) 62),(R Z5554 u107 107),(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z88,Z1850,Z3729,(R Z6820 u68 68)⟩,⟨(R u76 Z585 76),(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R Z4275 u90 90) u106 106),(R Z7224 u47 47)⟩,⟨(R u20 Z974 20),(R u62 Z2790 62),(R (R (R (R Z4949 u56 56) u78 78) u90 90) u120 120),(R (R Z7760 u28 28) u47 47)⟩,⟨(R Z1469 u30 30),Z3352,(R (R Z5702 u56 56) u120 120),(R Z1469 u30 30)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u7 Z1990 7),Z3789,Z6884⟩,⟨(R (R Z677 u30 30) u46 46),(R (R (R Z2607 u98 98) u118 118) u122 122),Z4450,Z7378⟩,⟨Z1079,(R u121 Z2955 121),(R (R (R Z5054 u56 56) u78 78) u120 120),(R Z7849 u47 47)⟩,⟨(R Z1600 u91 91),Z3446,(R (R (R (R Z5787 u56 56) u106 106) u120 120) u127 127),(R Z1600 u91 91)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z2081 u112 112) u120 120),Z3863,Z6900⟩,⟨Z768,Z2646,(R Z4566 u106 106),(R (R Z7528 u28 28) u47 47)⟩,⟨(R u7 Z1149 7),(R u57 Z3032 57),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u7 Z1149 7)⟩,⟨Z1659,Z3570,(R (R Z5842 u112 112) u127 127),Z1659⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1822,Z3670,(R Z6751 u68 68)⟩,⟨Z440,Z2256,(R (R Z4087 u78 78) u107 107),(R Z7115 u47 47)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z2715 u84 84) u120 120),(R (R (R Z4662 u56 56) u112 112) u120 120),(R Z7696 u28 28)⟩,⟨(R u121 Z1280 121),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z5595 u56 56) u120 120),(R u121 Z1280 121)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1867 u68 68) u98 98),Z3741,(R (R Z6843 u28 28) u68 68)⟩,⟨(R u76 (R Z594 u68 68) 76),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z4286 u90 90) u112 112),(R Z7267 u98 98)⟩,⟨(R u20 Z986 20),(R Z2848 u56 56),(R (R (R Z4999 u56 56) u78 78) u120 120),(R Z7791 u47 47)⟩,⟨(R (R Z1495 u94 94) u125 125),Z3372,(R (R (R (R Z5758 u56 56) u106 106) u107 107) u120 120),(R (R Z1495 u94 94) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R u71 Z2012 71),Z3824,Z6888⟩,⟨(R u7 Z713 7),Z2613,(R Z4478 u107 107),(R Z7446 u28 28)⟩,⟨Z1114,(R u62 (R u57 Z2966 57) 62),(R (R Z5268 u106 106) u107 107),Z1114⟩,⟨Z1606,Z3469,(R (R (R Z5804 u56 56) u107 107) u120 120),Z1606⟩⟩,⟨⟨Z334,(R u57 Z2095 57),Z3873,Z6920⟩,⟨(R u76 Z801 76),Z2662,(R (R (R Z4579 u56 56) u106 106) u120 120),(R Z7578 u28 28)⟩,⟨(R u71 Z1165 71),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),(R u71 Z1165 71)⟩,⟨(R u65 Z1698 65),Z3589,(R (R (R Z5850 u56 56) u112 112) u120 120),(R u65 Z1698 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1773,Z3619,(R (R Z5863 u56 56) u120 120)⟩,⟨(R u7 Z344 7),Z2204,Z3879,Z6950⟩,⟨(R u1 Z827 1),Z2669,(R (R Z4591 u107 107) u109 109),(R Z7602 u47 47)⟩,⟨(R u71 Z1175 71),(R (R Z3097 u28 28) u64 64),(R (R (R Z5412 u56 56) u90 90) u120 120),(R u71 Z1175 71)⟩⟩,⟨⟨(R u65 Z33 65),Z1828,Z3710,(R Z6794 u68 68)⟩,⟨Z493,(R (R Z2316 u46 46) u47 47),(R (R (R Z4111 u56 56) u78 78) u120 120),Z7153⟩,⟨(R (R Z964 u84 84) u91 91),Z2745,(R (R Z4699 u56 56) u120 120),(R (R Z7738 u28 28) u47 47)⟩,⟨(R u27 Z1358 27),Z3318,(R Z5667 u106 106),(R u27 Z1358 27)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u102 Z1900 102),Z3762,(R Z6864 u68 68)⟩,⟨(R Z646 u78 78),(R u121 Z2538 121),(R (R Z4310 u90 90) u127 127),Z7294⟩,⟨Z1044,(R (R Z2876 u120 120) u127 127),(R (R Z5036 u78 78) u112 112),(R (R Z7809 u47 47) u98 98)⟩,⟨(R u27 Z1558 27),Z3385,(R (R (R Z5776 u56 56) u106 106) u120 120),(R u27 Z1558 27)⟩⟩,⟨⟨(R u71 Z322 71),(R u71 Z2021 71),Z3837,(R Z6893 u98 98)⟩,⟨(R u71 Z742 71),Z2634,(R (R Z4502 u56 56) u120 120),Z7490⟩,⟨(R u7 Z1135 7),(R u57 Z3019 57),(R (R (R Z5289 u56 56) u109 109) u120 120),(R u7 Z1135 7)⟩,⟨Z1638,Z3519,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1638⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1814,Z3644,Z6395⟩,⟨Z387,Z2243,Z3883,Z7055⟩,⟨(R u20 Z875 20),(R u20 Z2682 20),(R (R (R Z4610 u56 56) u107 107) u120 120),(R Z7615 u47 47)⟩,⟨(R Z1229 u84 84),(R (R Z3120 u122 122) u128 128),(R (R Z5529 u56 56) u120 120),(R Z1229 u84 84)⟩⟩,⟨⟨(R u1 Z39 1),Z1835,Z3718,(R (R Z6815 u47 47) u68 68)⟩,⟨(R (R Z545 u91 91) u107 107),(R (R (R (R Z2448 u107 107) u109 109) u112 112) u127 127),(R Z4266 u90 90),Z7202⟩,⟨(R Z969 u91 91),(R (R Z2770 u118 118) u125 125),(R (R (R Z4726 u56 56) u120 120) u127 127),(R Z7749 u28 28)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z3328,(R (R (R Z5690 u56 56) u112 112) u120 120),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u7 Z1981 7),Z3778,(R (R Z6875 u47 47) u68 68)⟩,⟨Z657,Z2581,(R Z4430 u106 106),Z7309⟩,⟨Z1075,(R u57 Z2946 57),(R (R Z5046 u78 78) u127 127),(R Z7827 u47 47)⟩,⟨(R u27 Z1572 27),Z3425,(R (R Z5782 u106 106) u127 127),(R u27 Z1572 27)⟩⟩,⟨⟨(R u71 Z327 71),Z2035,Z3860,Z6897⟩,⟨(R u71 Z749 71),Z2643,(R (R Z4558 u106 106) u109 109),Z7503⟩,⟨(R u7 Z1145 7),(R u57 Z3029 57),(R (R Z5304 u56 56) u120 120),(R u7 Z1145 7)⟩,⟨(R (R Z1655 u94 94) u128 128),Z3564,(R Z5838 u112 112),(R (R Z1655 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1819,Z3663,(R Z6741 u68 68)⟩,⟨(R u65 Z424 65),Z2248,(R Z3939 u107 107),Z7073⟩,⟨Z909,Z2700,(R (R Z4646 u109 109) u127 127),(R Z7630 u47 47)⟩,⟨(R u57 Z1242 57),(R u62 (R u57 Z3129 57) 62),(R (R (R Z5569 u56 56) u112 112) u120 120),(R u57 Z1242 57)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1852,Z3733,(R Z6832 u68 68)⟩,⟨(R u76 Z588 76),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R Z4278 u90 90) u107 107),Z7225⟩,⟨(R u20 Z976 20),Z2825,(R (R (R Z4976 u56 56) u78 78) u120 120),(R (R Z7763 u28 28) u47 47)⟩,⟨(R Z1470 u30 30),Z3353,(R (R Z5705 u56 56) u120 120),(R Z1470 u30 30)⟩⟩,⟨⟨Z268,(R u7 Z1993 7),Z3803,Z6885⟩,⟨Z705,(R (R Z2608 u118 118) u122 122),(R (R Z4459 u56 56) u120 120),Z7416⟩,⟨Z1082,(R u121 Z2957 121),(R (R (R (R Z5055 u56 56) u78 78) u120 120) u127 127),Z1082⟩,⟨(R Z1603 u127 127),Z3451,(R (R (R Z5789 u107 107) u109 109) u112 112),(R Z1603 u127 127)⟩⟩,⟨⟨(R u71 Z331 71),(R u57 Z2086 57),Z3864,Z6901⟩,⟨Z774,Z2647,(R Z4570 u106 106),Z7547⟩,⟨(R u71 Z1158 71),(R u57 (R u27 Z3033 27) 57),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u71 Z1158 71)⟩,⟨(R u1 Z1663 1),Z3572,(R Z5843 u112 112),(R u1 Z1663 1)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1823,Z3689,(R Z6752 u68 68)⟩,⟨Z450,Z2259,(R (R Z4091 u78 78) u109 109),(R Z7118 u28 28)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z2717 u84 84) u120 120),(R (R (R Z4663 u56 56) u112 112) u120 120),(R Z7705 u98 98)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z3232 u47 47) u64 64),(R (R (R Z5614 u56 56) u106 106) u120 120),(R (R Z1310 u28 28) u30 30)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1869 u68 68),Z3756,(R (R Z6844 u28 28) u68 68)⟩,⟨(R u76 (R Z597 u68 68) 76),Z2507,(R Z4291 u90 90),Z7273⟩,⟨(R u20 Z989 20),Z2851,(R (R (R (R Z5018 u56 56) u78 78) u106 106) u120 120),(R Z7798 u98 98)⟩,⟨(R (R Z1496 u94 94) u125 125),Z3376,(R (R (R (R Z5765 u56 56) u106 106) u109 109) u120 120),(R (R Z1496 u94 94) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R u71 Z2013 71),Z3825,Z6889⟩,⟨(R u7 Z716 7),Z2619,(R Z4483 u109 109),Z7454⟩,⟨(R (R Z1126 u94 94) u118 118),(R u62 (R u57 Z2970 57) 62),(R Z5272 u106 106),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1614,Z3471,(R Z5805 u107 107),Z1614⟩⟩,⟨⟨(R u7 Z339 7),(R Z2157 u46 46),Z3874,Z6921⟩,⟨(R (R Z808 u78 78) u112 112),Z2663,(R (R (R Z4580 u56 56) u106 106) u120 120),Z7581⟩,⟨(R u71 Z1167 71),Z3071,(R (R (R (R Z5400 u56 56) u90 90) u112 112) u120 120),(R u71 Z1167 71)⟩,⟨Z1726,Z3591,(R (R (R (R Z5851 u56 56) u112 112) u120 120) u127 127),Z1726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1787,Z3620,(R (R (R Z5867 u56 56) u120 120) u127 127)⟩,⟨(R u71 Z363 71),(R Z2210 u47 47),Z3880,Z6983⟩,⟨(R u65 Z840 65),(R u20 Z2675 20),(R (R Z4594 u107 107) u112 112),(R Z7605 u98 98)⟩,⟨Z1182,Z3107,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1182⟩⟩,⟨⟨(R u65 Z34 65),Z1831,Z3713,(R Z6799 u68 68)⟩,⟨Z506,(R (R Z2318 u46 46) u47 47),(R (R (R Z4112 u56 56) u78 78) u120 120),(R Z7167 u47 47)⟩,⟨(R Z966 u84 84),(R (R Z2766 u118 118) u125 125),(R Z4718 u127 127),(R (R Z7741 u28 28) u98 98)⟩,⟨(R (R u27 Z1363 27) u28 28),Z3319,(R (R (R Z5669 u56 56) u106 106) u120 120),(R (R u27 Z1363 27) u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u102 Z1903 102),Z3763,(R (R Z6866 u47 47) u68 68)⟩,⟨(R (R Z647 u78 78) u109 109),(R u121 Z2544 121),(R Z4382 u106 106),Z7295⟩,⟨Z1046,(R u57 Z2940 57),(R (R (R (R Z5039 u56 56) u78 78) u112 112) u120 120),(R Z7810 u98 98)⟩,⟨(R u27 Z1560 27),Z3386,(R Z5777 u106 106),(R u27 Z1560 27)⟩⟩,⟨⟨(R u71 Z324 71),(R u71 Z2022 71),Z3854,Z6894⟩,⟨(R u71 Z745 71),Z2635,(R Z4510 u127 127),(R Z7491 u28 28)⟩,⟨(R u7 Z1139 7),(R u57 Z3020 57),(R Z5293 u112 112),(R u7 Z1139 7)⟩,⟨Z1640,Z3521,(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),Z1640⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R Z1816 u107 107),Z3645,(R Z6713 u68 68)⟩,⟨(R u1 Z389 1),Z2244,Z3885,Z7056⟩,⟨(R u20 Z877 20),(R u20 Z2686 20),(R Z4614 u107 107),Z7616⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z3121 u122 122),(R (R (R Z5548 u56 56) u106 106) u120 120),(R (R Z1231 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z43 1),Z1836,Z3719,(R Z6816 u68 68)⟩,⟨(R u76 Z578 76),(R (R (R Z2449 u107 107) u109 109) u112 112),(R Z4267 u90 90),Z7203⟩,⟨(R u20 Z971 20),(R u62 Z2777 62),(R Z4730 u127 127),(R Z7750 u28 28)⟩,⟨Z1447,Z3339,(R (R Z5695 u56 56) u120 120),Z1447⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u7 Z1984 7),Z3780,(R (R Z6878 u47 47) u68 68)⟩,⟨Z663,Z2582,(R Z4434 u107 107),(R Z7329 u47 47)⟩,⟨Z1076,(R u57 Z2947 57),(R (R (R Z5048 u56 56) u78 78) u120 120),(R Z7830 u47 47)⟩,⟨Z1581,Z3427,(R (R (R Z5783 u56 56) u106 106) u120 120),Z1581⟩⟩,⟨⟨(R u71 Z328 71),Z2048,Z3861,(R Z6898 u47 47)⟩,⟨(R u71 Z751 71),Z2644,(R (R Z4559 u106 106) u109 109),(R Z7512 u28 28)⟩,⟨(R u7 Z1146 7),(R u57 Z3030 57),(R (R Z5310 u56 56) u120 120),(R u7 Z1146 7)⟩,⟨(R (R Z1656 u94 94) u128 128),Z3568,(R (R (R Z5840 u56 56) u112 112) u120 120),(R (R Z1656 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1820,Z3665,(R Z6743 u68 68)⟩,⟨(R u65 Z427 65),Z2253,(R Z4074 u78 78),(R Z7085 u28 28)⟩,⟨(R (R Z911 u84 84) u90 90),Z2706,(R (R Z4647 u109 109) u127 127),Z7668⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u62 (R u57 Z3130 57) 62),(R (R Z5574 u56 56) u120 120),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1861,Z3735,(R (R (R Z6840 u28 28) u68 68) u98 98)⟩,⟨(R u76 Z591 76),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R Z4279 u90 90) u107 107),(R Z7245 u47 47)⟩,⟨(R u20 Z980 20),Z2836,(R (R Z4978 u78 78) u127 127),(R (R Z7766 u28 28) u47 47)⟩,⟨(R Z1472 u30 30),Z3355,(R (R (R Z5706 u56 56) u120 120) u127 127),(R Z1472 u30 30)⟩⟩,⟨⟨(R u102 Z289 102),(R u7 Z1996 7),Z3821,Z6886⟩,⟨(R u7 Z707 7),(R (R (R Z2611 u98 98) u118 118) u122 122),Z4462,Z7421⟩,⟨Z1103,(R u121 Z2962 121),(R (R (R Z5205 u56 56) u90 90) u120 120),Z1103⟩,⟨(R (R Z1604 u91 91) u127 127),Z3452,(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),(R (R Z1604 u91 91) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R u57 Z2089 57),Z3866,Z6918⟩,⟨Z778,Z2648,(R Z4574 u106 106),(R Z7561 u47 47)⟩,⟨(R u71 Z1161 71),(R u57 (R u27 Z3034 27) 57),(R (R (R (R Z5379 u56 56) u90 90) u106 106) u120 120),(R u71 Z1161 71)⟩,⟨(R u1 Z1666 1),Z3575,(R (R (R Z5844 u56 56) u112 112) u120 120),(R u1 Z1666 1)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1824,Z3690,(R (R Z6756 u68 68) u98 98)⟩,⟨Z459,(R Z2266 u12 12),(R Z4099 u78 78),(R Z7145 u98 98)⟩,⟨(R u27 (R u20 Z922 20) 27),(R (R Z2718 u84 84) u120 120),(R (R Z4682 u56 56) u120 120),Z7713⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z3233 u64 64),(R (R (R Z5622 u56 56) u107 107) u120 120),(R (R Z1311 u28 28) u30 30)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1871,Z3758,(R (R Z6853 u47 47) u68 68)⟩,⟨Z599,(R u57 Z2512 57),(R Z4294 u90 90),(R Z7275 u47 47)⟩,⟨(R (R u20 Z991 20) u28 28),Z2864,(R (R (R (R Z5026 u56 56) u78 78) u107 107) u120 120),(R Z7799 u98 98)⟩,⟨(R (R Z1497 u94 94) u125 125),Z3378,(R (R Z5768 u106 106) u112 112),(R (R Z1497 u94 94) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R u71 Z2016 71),Z3830,Z6890⟩,⟨(R u7 Z719 7),Z2623,(R Z4486 u112 112),(R Z7461 u98 98)⟩,⟨(R (R Z1127 u94 94) u118 118),(R u62 (R u57 Z2971 57) 62),(R (R (R Z5274 u56 56) u106 106) u120 120),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z3472,(R Z5807 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z2159 u46 46),Z3875,Z6923⟩,⟨Z811,Z2664,(R Z4582 u106 106),(R Z7590 u28 28)⟩,⟨(R u71 Z1169 71),(R Z3092 u64 64),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u71 Z1169 71)⟩,⟨(R Z1735 u38 38),Z3596,(R (R Z5854 u56 56) u120 120),(R Z1735 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1788,Z3635,(R (R (R Z5870 u56 56) u120 120) u127 127)⟩,⟨(R u71 Z368 71),(R Z2212 u47 47),Z3881,Z7017⟩,⟨(R u65 Z849 65),(R u20 Z2676 20),(R Z4598 u107 107),(R (R Z7609 u47 47) u98 98)⟩,⟨Z1210,Z3117,(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),Z1210⟩⟩,⟨⟨(R u1 Z37 1),Z1833,Z3715,(R Z6806 u68 68)⟩,⟨(R u27 Z512 27),(R (R Z2319 u46 46) u47 47),(R (R Z4118 u78 78) u127 127),Z7173⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z2767 u118 118) u125 125),(R (R Z4722 u56 56) u120 120),(R (R Z7743 u28 28) u98 98)⟩,⟨(R (R u27 Z1365 27) u28 28),Z3321,(R (R (R Z5677 u56 56) u107 107) u120 120),(R (R u27 Z1365 27) u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z1923 u109 109),Z3764,(R Z6867 u68 68)⟩,⟨Z653,Z2560,(R (R Z4412 u56 56) u120 120),Z7298⟩,⟨Z1049,(R u57 Z2941 57),(R Z5042 u78 78),Z7823⟩,⟨(R u27 Z1566 27),Z3388,(R (R Z5778 u106 106) u127 127),(R u27 Z1566 27)⟩⟩,⟨⟨(R u71 Z325 71),(R u71 Z2023 71),Z3858,Z6895⟩,⟨(R u71 Z746 71),Z2640,(R (R Z4554 u106 106) u107 107),Z7494⟩,⟨(R u7 Z1141 7),(R u57 Z3021 57),(R (R (R Z5295 u56 56) u112 112) u120 120),(R u7 Z1141 7)⟩,⟨Z1649,Z3524,(R (R (R Z5835 u56 56) u109 109) u120 120),Z1649⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1817 u107 107),Z3647,(R (R Z6738 u28 28) u68 68)⟩,⟨(R u1 Z392 1),Z2245,Z3886,Z7059⟩,⟨(R u20 Z879 20),Z2694,(R (R Z4618 u107 107) u127 127),(R Z7624 u47 47)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z3123 u122 122) u128 128),(R (R Z5550 u106 106) u127 127),(R (R Z1233 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z67 65),Z1837,Z3722,(R Z6818 u68 68)⟩,⟨(R u76 Z582 76),(R (R (R (R Z2450 u107 107) u109 109) u112 112) u127 127),(R (R Z4274 u90 90) u106 106),Z7216⟩,⟨(R u20 Z973 20),(R u62 Z2781 62),(R (R (R Z4934 u56 56) u78 78) u120 120),(R (R Z7751 u28 28) u47 47)⟩,⟨Z1461,Z3351,(R (R Z5699 u56 56) u120 120),Z1461⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u7 Z1987 7),Z3782,(R (R Z6881 u47 47) u68 68)⟩,⟨(R (R Z676 u30 30) u46 46),Z2584,(R Z4442 u112 112),(R Z7370 u98 98)⟩,⟨Z1077,(R u57 Z2948 57),(R (R (R Z5051 u56 56) u78 78) u120 120),(R Z7843 u47 47)⟩,⟨Z1582,Z3441,(R (R (R Z5786 u56 56) u106 106) u120 120),Z1582⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z2053 u38 38) u56 56),Z3862,Z6899⟩,⟨Z758,Z2645,(R (R Z4562 u106 106) u112 112),Z7513⟩,⟨(R u7 Z1148 7),(R u57 (R u27 Z3031 27) 57),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u7 Z1148 7)⟩,⟨(R Z1657 u128 128),Z3569,(R Z5841 u112 112),(R Z1657 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1821,Z3668,(R (R Z6745 u47 47) u68 68)⟩,⟨(R u65 Z428 65),Z2254,(R Z4075 u78 78),Z7105⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z2714 u84 84) u120 120),(R Z4654 u112 112),(R Z7690 u28 28)⟩,⟨(R u121 Z1279 121),(R u62 (R u57 Z3131 57) 62),(R (R Z5578 u56 56) u120 120),(R u121 Z1279 121)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1866 u68 68) u98 98),Z3737,(R (R Z6841 u28 28) u68 68)⟩,⟨(R u76 (R Z593 u68 68) 76),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z4283 u90 90) u109 109),(R (R Z7254 u28 28) u47 47)⟩,⟨(R u20 Z982 20),Z2838,(R (R (R Z4988 u56 56) u78 78) u120 120),Z7777⟩,⟨Z1487,Z3359,(R (R Z5755 u106 106) u107 107),Z1487⟩⟩,⟨⟨(R Z294 u78 78),(R u71 Z2010 71),Z3823,Z6887⟩,⟨(R u7 Z710 7),(R (R (R Z2612 u98 98) u118 118) u122 122),(R Z4474 u106 106),Z7437⟩,⟨Z1105,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5255 u56 56) u120 120),Z1105⟩,⟨(R (R Z1605 u91 91) u127 127),Z3458,(R (R Z5796 u107 107) u112 112),(R (R Z1605 u91 91) u127 127)⟩⟩,⟨⟨(R u71 Z333 71),(R u57 Z2091 57),Z3868,Z6919⟩,⟨(R Z779 u12 12),Z2649,(R (R (R Z4578 u56 56) u106 106) u120 120),Z7567⟩,⟨(R u71 Z1163 71),(R u121 Z3046 121),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u71 Z1163 71)⟩,⟨(R u1 Z1672 1),Z3579,(R (R Z5846 u112 112) u127 127),(R u1 Z1672 1)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1825,Z3707,(R Z6759 u68 68)⟩,⟨Z460,(R u76 Z2288 76),(R Z4102 u78 78),(R Z7147 u98 98)⟩,⟨(R u27 (R u20 Z926 20) 27),Z2719,(R Z4690 u127 127),(R Z7715 u47 47)⟩,⟨(R Z1312 u28 28),(R (R Z3234 u47 47) u64 64),(R (R (R Z5629 u56 56) u109 109) u120 120),(R Z1312 u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1893 u38 38),Z3759,(R Z6854 u68 68)⟩,⟨Z609,(R u57 Z2518 57),(R (R (R Z4302 u56 56) u90 90) u120 120),(R Z7284 u47 47)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z2872 u120 120) u127 127),(R (R (R Z5029 u78 78) u109 109) u112 112),(R (R Z7800 u47 47) u98 98)⟩,⟨(R (R Z1498 u94 94) u125 125),Z3382,(R (R (R (R Z5771 u56 56) u106 106) u112 112) u120 120),(R (R Z1498 u94 94) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z2018 71),Z3833,(R Z6891 u28 28)⟩,⟨(R u7 Z722 7),Z2625,Z4490,Z7469⟩,⟨Z1129,(R u62 (R u57 Z2972 57) 62),(R Z5280 u107 107),Z1129⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z3512,(R (R (R Z5808 u56 56) u107 107) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z2161 u46 46),Z3876,Z6934⟩,⟨(R u1 Z814 1),Z2665,(R (R Z4586 u106 106) u127 127),(R (R Z7594 u28 28) u47 47)⟩,⟨(R u71 Z1172 71),(R (R Z3093 u28 28) u64 64),(R (R Z5407 u90 90) u127 127),(R u71 Z1172 71)⟩,⟨Z1765,Z3613,(R (R Z5860 u56 56) u120 120),Z1765⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12360 ok12360)
