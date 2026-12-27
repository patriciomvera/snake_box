import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s22618 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 10469408796) (lf 548871) (lf 548871)) (node (lf 88859811084653856798556166) (lf 119860189937736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6510223439) (lf 972885281584218132) (lf 6510223439) (lf 6510223439)) (lf 3162371)) (node (node (lf 647215) (lf 426024) (lf 647215) (lf 647215)) (node (lf 106114751766673) (lf 15302656096) (lf 106114751766673) (lf 106114751766673)) (node (lf 69825498701903) (lf 6272613645666841002010) (lf 69825498701903) (lf 69825498701903)) (lf 3440961)) (node (node (lf 12416458903) (lf 11543429204) (lf 12416458903) (lf 12416458903)) (node (lf 1564735) (lf 138001058709546) (lf 1564735) (lf 1564735)) (node (lf 1108016365720846502) (lf 1071975469308297248) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359103)) (node (node (lf 4228112407) (lf 8486403096093294919738) (lf 4228112407) (lf 4228112407)) (node (lf 47834058006599) (lf 8781325796003048243212) (lf 47834058006599) (lf 47834058006599)) (node (lf 2040053) (lf 122060287705182) (lf 2040053) (lf 2040053)) (lf 105558888153099))) (node (node (node (lf 873787397950750852) (lf 9150485866255372320796) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 102816082665643) (lf 123158993305686) (lf 102816082665643) (lf 102816082665643)) (node (lf 1008921229187940496) (lf 8559982887014198624278) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3211535)) (node (node (lf 5435957261) (lf 119860458373160) (lf 5435957261) (lf 5435957261)) (node (lf 169328347856932) (lf 1130500272888872972) (lf 169328347856932) (lf 169328347856932)) (node (lf 1144037465621381278) (lf 8191120065332397817882) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3260747)) (node (node (lf 1269787) (lf 139653278957694) (lf 1269787) (lf 1269787)) (node (lf 12819325087) (lf 1130525564072607792) (lf 12819325087) (lf 12819325087)) (node (lf 136355080093896) (lf 7010555475006696325162) (lf 136355080093896) (lf 136355080093896)) (lf 85771235803164)) (node (node (lf 53330676293661) (lf 9371927876426256826426) (lf 53330676293661) (lf 53330676293661)) (node (lf 14564270277) (lf 792710504929165324) (lf 14564270277) (lf 14564270277)) (node (lf 206716307161192) (lf 972891881875308612) (lf 206716307161192) (lf 206716307161192)) (lf 1138772))) (node (node (node (lf 188423) (lf 10469687324) (lf 188423) (lf 188423)) (node (lf 792728653582860428) (lf 125358956036180) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12618104419007622332438) (lf 7010555464011580047382) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3375389)) (node (node (lf 1812111379) (lf 136354743648296) (lf 1812111379) (lf 1812111379)) (node (lf 855785096216887446) (lf 138003206029334) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9445746397716005191840) (lf 8781650062872800903194) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3440987)) (node (node (lf 8043618172539944263818) (lf 1035937872303685684) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 141300197695665) (lf 1130517868430622782) (lf 141300197695665) (lf 141300197695665)) (node (lf 909393) (lf 118759605272624) (lf 909393) (lf 909393)) (lf 11543429131)) (node (node (lf 12953329809) (lf 1144019866924777536) (lf 12953329809) (lf 12953329809)) (node (lf 927853687049044106) (lf 1044953870201847820) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056411) (lf 1044957173837004894) (lf 2056411) (lf 2056411)) (lf 1117015860944044043))) (node (node (node (lf 1206973497100812292) (lf 136349911810076) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11879702695) (lf 1867862) (lf 11879702695) (lf 11879702695)) (node (lf 122610245001371) (lf 972881983183503382) (lf 122610245001371) (lf 122610245001371)) (lf 3260715)) (node (node (lf 10182836931262867980292) (lf 102266124795962) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105016045559963) (lf 138001058627616) (lf 105016045559963) (lf 105016045559963)) (node (lf 1099005867797004484) (lf 7231979448788838760480) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3457393)) (node (node (lf 103914654638221) (lf 1117012562409111604) (lf 103914654638221) (lf 103914654638221)) (node (lf 1017928978064244931) (lf 134704671621200) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 2023669) (lf 882809992917844030) (lf 2023669) (lf 2023669)) (lf 1138740)) (node (node (lf 12013854883) (lf 9372062987713613070400) (lf 12013854883) (lf 12013854883)) (node (lf 6376005711) (lf 8781415872393642328084) (lf 6376005711) (lf 6376005711)) (lf 1720444884563509310) (lf 125354794876956)))) (node (node (node (node (lf 548899) (lf 102265050841116) (lf 548899) (lf 548899)) (node (lf 126455515504802) (lf 9371954905720602493000) (lf 126455515504802) (lf 126455515504802)) (node (lf 114912858317001) (lf 1071938082557181972) (lf 114912858317001) (lf 114912858317001)) (lf 3285391)) (node (node (lf 1433745) (lf 125356808290344) (lf 1433745) (lf 1433745)) (node (lf 105564995960976) (lf 139653010145376) (lf 105564995960976) (lf 105564995960976)) (node (lf 69825364418639) (lf 720660607472500762) (lf 69825364418639) (lf 69825364418639)) (lf 3178821)) (node (node (lf 14564139159) (lf 136350985551956) (lf 14564139159) (lf 14564139159)) (node (lf 69823350956063) (lf 1130517867088445482) (lf 69823350956063) (lf 69823350956063)) (node (lf 7047274537) (lf 118759605174308) (lf 7047274537) (lf 7047274537)) (lf 3473791)) (node (node (lf 12819112095) (lf 13691732026) (lf 12819112095) (lf 12819112095)) (node (lf 98531217785703672605851654) (lf 693631313126834188) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121147495) (lf 1071984267011932264) (lf 8121147495) (lf 8121147495)) (lf 981894675969933323))) (node (node (node (lf 2483200005) (lf 1035940074951065628) (lf 2483200005) (lf 2483200005)) (node (lf 783720904639398026) (lf 1117012568046501978) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5704933443) (lf 7010483406417541988374) (lf 5704933443) (lf 5704933443)) (lf 3227925)) (node (node (lf 1187981) (lf 15301509160) (lf 1187981) (lf 1187981)) (node (lf 12416606375) (lf 1130488178797658132) (lf 12416606375) (lf 12416606375)) (node (lf 193520556818512) (lf 8781442897289941483546) (lf 193520556818512) (lf 193520556818512)) (lf 3375445)) (node (node (lf 85232590957989897410068490) (lf 900822184887795764) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 17114325167) (lf 16845832262) (lf 17114325167) (lf 17114325167)) (node (lf 7449927759) (lf 999900283755282474) (lf 7449927759) (lf 7449927759)) (lf 125354794778635)) (node (node (lf 10625756967207516225552) (lf 136351925076026) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15638077641) (lf 101164465569804) (lf 15638077641) (lf 15638077641)) (node (lf 141303956300009) (lf 118761215098950) (lf 141303956300009) (lf 141303956300009)) (lf 119852807929867))) (node (node (node (lf 1646737) (lf 8486484144393913319452) (lf 1646737) (lf 1646737)) (node (lf 1433647) (lf 15033172052) (lf 1433647) (lf 1433647)) (node (lf 136354476007624) (lf 972874286601994262) (lf 136354476007624) (lf 136354476007624)) (lf 3522845)) (node (node (lf 14161191059) (lf 16643981352) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974287171734) (lf 1130494776270176282) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1859683) (lf 8781415878990712094752) (lf 1859683) (lf 1859683)) (lf 3375457)) (node (node (lf 18143888236565) (lf 119860458373172) (lf 18143888236565) (lf 18143888236565)) (node (lf 9445602264933595480224) (lf 1130531062570352702) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7449747505) (lf 972881984928333872) (lf 7449747505) (lf 7449747505)) (lf 1409031)) (node (node (lf 8265006124671624773776) (lf 1144019866924793920) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 114912724082885) (lf 8559964871516177481748) (lf 114912724082885) (lf 114912724082885)) (lf 2056381) (lf 139653278580747))) (node (node (node (lf 112711552868493) (lf 109962706092072) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226795) (lf 17046683734) (lf 12819226795) (lf 12819226795)) (node (lf 9224371956933029609626) (lf 118757322702870) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3424565)) (node (node (lf 1237015) (lf 112163072344128) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029098) (lf 1130514567882424352) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892455) (lf 972885282389524512) (lf 1892455) (lf 1892455)) (lf 3391859)) (node (node (lf 8117414157133615939732) (lf 136354743648308) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1459205866317692932) (lf 1130534362313244752) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 2007219) (lf 118760410644548) (lf 2007219) (lf 2007219)) (lf 864793387331960843)) (node (node (lf 8338730055520019054755) (lf 13691846728) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449731147) (lf 792714902975676436) (lf 7449731147) (lf 7449731147)) (lf 140203773386943) (lf 900814493943660572)))) (node (node (node (node (lf 1335429) (lf 105563585773596) (lf 1335429) (lf 1335429)) (node (lf 10920940892388331929636) (lf 126457259802696) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 114912724066449) (lf 999917874464931860) (lf 114912724066449) (lf 114912724066449)) (lf 3482023)) (node (node (lf 1695883) (lf 1035933474257109032) (lf 1695883) (lf 1695883)) (node (lf 3557187619) (lf 16644866168) (lf 3557187619) (lf 3557187619)) (node (lf 123710025195679) (lf 6494001596149522546714) (lf 123710025195679) (lf 123710025195679)) (lf 3211591)) (node (node (lf 1515669) (lf 1409110) (lf 1515669) (lf 1515669)) (node (lf 12953575611) (lf 138001058758704) (lf 12953575611) (lf 12953575611)) (node (lf 66527500509225) (lf 882806693175001126) (lf 66527500509225) (lf 66527500509225)) (lf 94568470110236)) (node (node (lf 14966579355) (lf 125356808503354) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453701) (lf 972865489837752332) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798679) (lf 1044939574134489150) (lf 7986798679) (lf 7986798679)) (lf 119860458373131))) (node (node (node (lf 1220741) (lf 85767679016988) (lf 1220741) (lf 1220741)) (node (lf 97318390292645) (lf 136354744336504) (lf 97318390292645) (lf 97318390292645)) (node (lf 119860928987282) (lf 828753600967917590) (lf 119860928987282) (lf 119860928987282)) (lf 3277079)) (node (node (lf 1319057) (lf 139646433148968) (lf 1319057) (lf 1319057)) (node (lf 12416508055) (lf 134704671129620) (lf 12416508055) (lf 12416508055)) (node (lf 123710025212121) (lf 8781505947684724785178) (lf 123710025212121) (lf 123710025212121)) (lf 3490133)) (node (node (lf 102814874558611) (lf 981890277923356724) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356162593) (lf 16443441336) (lf 35738356162593) (lf 35738356162593)) (node (lf 140203773452495) (lf 972888581595545642) (lf 140203773452495) (lf 140203773452495)) (lf 11543052299)) (node (node (lf 12953329823) (lf 8486403099391829803072) (lf 12953329823) (lf 12953329823)) (node (lf 12175256455500754599946) (lf 972885281047347212) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 141303956054201) (lf 130856380121158) (lf 141303956054201) (lf 141303956054201)) (lf 139646433148939))) (node (node (node (lf 221195) (lf 1026943870812553244) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 1144040757645852756) (lf 7449485359) (lf 7449485359)) (node (lf 1558297154224275482) (lf 101165136658454) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3277089)) (node (node (lf 14161240211) (lf 119858310889524) (lf 14161240211) (lf 14161240211)) (node (lf 2039993) (lf 1130507970409906202) (lf 2039993) (lf 2039993)) (node (lf 15369789635) (lf 972874287273082912) (lf 15369789635) (lf 15369789635)) (lf 3514795)) (node (node (lf 1279039888305635348) (lf 136353133035572) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5033730115) (lf 138002668585030) (lf 5033730115) (lf 5033730115)) (node (lf 7047094321) (lf 1044931877553094704) (lf 7047094321) (lf 7047094321)) (lf 105557411659787)) (node (node (lf 6644080675) (lf 9150566950839874437184) (lf 6644080675) (lf 6644080675)) (node (lf 990906280989769924) (lf 7231844334202947633172) (lf 990906280989769924) (lf 990906280989769924)) (lf 2007261) (lf 16643981323))) (node (node (node (lf 112711552966797) (lf 119858310889512) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040583343) (lf 123159932829786) (lf 16040583343) (lf 16040583343)) (node (lf 14832853149) (lf 8560199059796312801302) (lf 14832853149) (lf 14832853149)) (lf 3391803)) (node (node (lf 10256777031044682629126) (lf 1035933478955040832) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9224227823600260169882) (lf 1130525562998865952) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108203214782563847118798918) (lf 118757993791520) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424633)) (node (node (lf 1302559) (lf 17046683700) (lf 1302559) (lf 1302559)) (node (lf 125907840344261) (lf 134706148081774) (lf 125907840344261) (lf 125907840344261)) (node (lf 2023603) (lf 14497022022) (lf 2023603) (lf 2023603)) (lf 102260353220619)) (node (node (lf 125905692565667) (lf 13422461000) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027448523) (lf 8781442893991406600212) (lf 14027448523) (lf 14027448523)) (lf 9408965512754617893054) (lf 125355869569052)))) (node (node (node (node (lf 1597579) (lf 8043681221830785957916) (lf 1597579) (lf 1597579)) (node (lf 1333122667527872548) (lf 126457528238164) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 8265082710607389065360) (lf 5903651740395191353366) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3195149)) (node (node (lf 927837191354318986) (lf 109956800512040) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1466515) (lf 1130484879725854732) (lf 1466515) (lf 1466515)) (node (lf 140202699612319) (lf 8781397861293667696666) (lf 140202699612319) (lf 140202699612319)) (lf 3457353)) (node (node (lf 1777825) (lf 1117012565899018330) (lf 1777825) (lf 1777825)) (node (lf 17114341567) (lf 1130514568956166192) (lf 17114341567) (lf 17114341567)) (node (lf 136904835899593) (lf 118759605190694) (lf 136904835899593) (lf 136904835899593)) (lf 112160655245323)) (node (node (lf 8191210140627843104918) (lf 8265123232001670463546) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1477237857751474246) (lf 828755799320117260) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 17114783975) (lf 999917877283504190) (lf 17114783975) (lf 17114783975)) (lf 5772050443))) (node (node (node (lf 13221601413) (lf 1144000075715477532) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511141) (lf 119852807929940) (lf 103915728511141) (lf 103915728511141)) (node (lf 186922681532436) (lf 7674611229068567592982) (lf 186922681532436) (lf 186922681532436)) (lf 3195163)) (node (node (lf 14027071633) (lf 1035951066443415592) (lf 14027071633) (lf 14027071633)) (node (lf 12013854871) (lf 1130500273559961622) (lf 12013854871) (lf 12013854871)) (node (lf 141302345441489) (lf 7674755346455666966554) (lf 141302345441489) (lf 141302345441489)) (lf 3424599)) (node (node (lf 120409073901723) (lf 1144019866924613684) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691389089) (lf 134705745166440) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407076245678) (lf 882806693846089776) (lf 131407076245678) (lf 131407076245678)) (lf 136348770959400)) (node (node (lf 15100813469) (lf 1035940077366984768) (lf 15100813469) (lf 15100813469)) (node (lf 113813212455107) (lf 1044912086343794700) (lf 113813212455107) (lf 113813212455107)) (node (lf 9445854497302812229816) (lf 1044953874362597450) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 14630469643))) (node (node (node (lf 1269899) (lf 15302098972) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 125358956036182) (lf 4228243495) (lf 4228243495)) (node (lf 122610379350227) (lf 1071957876451164182) (lf 122610379350227) (lf 122610379350227)) (lf 3408169)) (node (node (lf 46731190509587) (lf 136350985551924) (lf 46731190509587) (lf 46731190509587)) (node (lf 1414164371814629418) (lf 1130534358689366042) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 128108474425541) (lf 936849888300892192) (lf 128108474425541) (lf 128108474425541)) (lf 3457383)) (node (node (lf 86322065875085) (lf 15301525556) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161584323) (lf 138004279394374) (lf 14161584323) (lf 14161584323)) (node (lf 811091) (lf 8191291214212866113584) (lf 811091) (lf 811091)) (lf 119852807651339)) (node (node (lf 11476967587) (lf 15302393920) (lf 11476967587) (lf 11476967587)) (node (lf 990906280989720716) (lf 8781370836397368541204) (lf 990906280989720716) (lf 990906280989720716)) (lf 2089087) (lf 94568469299228))) (node (node (node (lf 139275) (lf 109955995041832) (lf 139275) (lf 139275)) (node (lf 3288670225) (lf 126458467762266) (lf 3288670225) (lf 3288670225)) (node (lf 1826911) (lf 1044953870872936470) (lf 1826911) (lf 1826911)) (lf 3309887)) (node (node (lf 1237141) (lf 13423181896) (lf 1237141) (lf 1237141)) (node (lf 12953559213) (lf 134702523793446) (lf 12953559213) (lf 12953559213)) (node (lf 131407143526567) (lf 8191291205416773091360) (lf 131407143526567) (lf 131407143526567)) (lf 3539321)) (node (node (lf 6375612447) (lf 105565599039546) (lf 6375612447) (lf 6375612447)) (node (lf 1026932878649893058) (lf 828743704692031500) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1859795) (lf 118761215950928) (lf 1859795) (lf 1859795)) (lf 12482723851)) (node (node (lf 125355399856260) (lf 13422477384) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040714443) (lf 1044936278552674324) (lf 16040714443) (lf 16040714443)) (lf 17249018081) (lf 1144008873822109724))))) (node (node (node (node (node (lf 155659) (lf 7379535384781250838556) (lf 155659) (lf 155659)) (node (lf 11745419427) (lf 9371927884122838220872) (lf 11745419427) (lf 11745419427)) (node (lf 6510223433) (lf 8781532965983954173972) (lf 6510223433) (lf 6510223433)) (lf 3195139)) (node (node (lf 81605370723245044590002182) (lf 136347495333928) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 864788446912544912) (lf 126458870415456) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 69825364451415) (lf 828750302701420570) (lf 69825364451415) (lf 69825364451415)) (lf 3506497)) (node (node (lf 14563942551) (lf 15302230100) (lf 14563942551) (lf 14563942551)) (node (lf 35738356244527) (lf 1130507971483648042) (lf 35738356244527) (lf 35738356244527)) (node (lf 1908841) (lf 828753601907441700) (lf 1908841) (lf 1908841)) (lf 3383707)) (node (node (lf 6375596055) (lf 109963645616186) (lf 6375596055) (lf 6375596055)) (node (lf 56630687899719) (lf 6125012663782550487052) (lf 56630687899719) (lf 56630687899719)) (node (lf 2007269) (lf 127557845844072) (lf 2007269) (lf 2007269)) (lf 981890277923356683))) (node (node (node (lf 1409392645) (lf 112160655720476) (lf 1409392645) (lf 1409392645)) (node (lf 102815948431523) (lf 1671254) (lf 102815948431523) (lf 102815948431523)) (node (lf 1728595) (lf 6272613643467817746454) (lf 1728595) (lf 1728595)) (lf 3244303)) (node (node (lf 3288604689) (lf 1671208) (lf 3288604689) (lf 3288604689)) (node (lf 169328347856916) (lf 134702523580428) (lf 169328347856916) (lf 169328347856916)) (node (lf 1144036915530023070) (lf 8560054946807259938842) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3178833)) (node (node (lf 50031738724379) (lf 15436447846) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325179) (lf 1103509463866605616) (lf 17114325179) (lf 17114325179)) (node (lf 136355080077512) (lf 972874287944171562) (lf 136355080077512) (lf 136355080077512)) (lf 981870486713761803)) (node (node (lf 53330676293649) (lf 123157785346106) (lf 53330676293649) (lf 53330676293649)) (node (lf 15638012101) (lf 972874285930905612) (lf 15638012101) (lf 15638012101)) (node (lf 206716307161192) (lf 1044953873959944260) (lf 206716307161192) (lf 206716307161192)) (lf 136347495596043))) (node (node (node (lf 319495) (lf 1144000075715493916) (lf 319495) (lf 319495)) (node (lf 846773498580123788) (lf 1035947767908483156) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 15101272265) (lf 7231916392896497319958) (lf 15101272265) (lf 15101272265)) (lf 3391773)) (node (node (lf 1812127763) (lf 139653278580776) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974287270054) (lf 1130531059885998102) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9445746397716005126304) (lf 828753601639006240) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3539291)) (node (node (lf 8043618171440365453450) (lf 13422362676) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7121298999747529801888) (lf 134704671473726) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 909361) (lf 999900284157935664) (lf 909361) (lf 909361)) (lf 123156845821963)) (node (node (lf 15100813457) (lf 981890277923536960) (lf 15100813457) (lf 15100813457)) (node (lf 981897982156300426) (lf 6493929535256949604372) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056379) (lf 1071978771601277022) (lf 2056379) (lf 2056379)) (lf 1144037459110920203))) (node (node (node (lf 1206980094371930122) (lf 139648446742556) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 12819243183) (lf 15435874390) (lf 12819243183) (lf 12819243183)) (node (lf 120410684874907) (lf 8560145016600784257046) (lf 120410684874907) (lf 120410684874907)) (lf 3260721)) (node (node (lf 10537312403) (lf 981886984891613242) (lf 10537312403) (lf 10537312403)) (node (lf 105015911276715) (lf 1130507970812559392) (lf 105015911276715) (lf 105015911276715)) (node (lf 1099005867797004452) (lf 855771894828744736) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3482023)) (node (node (lf 121506840682637) (lf 125359358738484) (lf 121506840682637) (lf 121506840682637)) (node (lf 1613893) (lf 138003206504528) (lf 1613893) (lf 1613893)) (node (lf 2056437) (lf 104465953243198) (lf 2056437) (lf 2056437)) (lf 136347495333899)) (node (node (lf 15235080355) (lf 112163608494152) (lf 15235080355) (lf 15235080355)) (node (lf 7449747535) (lf 828759098391920660) (lf 7449747535) (lf 7449747535)) (lf 141304358953183) (lf 10469310492)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7379562406379015110684) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 1035953272043389000) (lf 26940786663461) (lf 26940786663461)) (node (lf 123709085573325) (lf 972888580119150612) (lf 123709085573325) (lf 123709085573325)) (lf 3293443)) (node (node (lf 1695889) (lf 1035930175722176552) (lf 1695889) (lf 1695889)) (node (lf 105564995944592) (lf 9372063005305799114848) (lf 105564995944592) (lf 105564995944592)) (node (lf 105784551419033653416149022) (lf 7674566195271317061658) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195205)) (node (node (lf 1319061) (lf 139649520484436) (lf 1319061) (lf 1319061)) (node (lf 11732417495893935505438) (lf 1130525563669954602) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 8121032777) (lf 828755801064947750) (lf 8121032777) (lf 8121032777)) (lf 3506559)) (node (node (lf 14966595743) (lf 1144026468021420090) (lf 14966595743) (lf 14966595743)) (node (lf 98531217821735768226848774) (lf 972862191302819852) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8121147479) (lf 972885284402790462) (lf 8121147479) (lf 8121147479)) (lf 1035937874786959432))) (node (node (node (lf 4630683653) (lf 13691486236) (lf 4630683653) (lf 4630683653)) (node (lf 837765199746654346) (lf 15034056800) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6107619411) (lf 7674566193072293806102) (lf 6107619411) (lf 6107619411)) (lf 3162391)) (node (node (lf 10805715085) (lf 688168) (lf 10805715085) (lf 10805715085)) (node (lf 12819308711) (lf 1130491477332590612) (lf 12819308711) (lf 12819308711)) (node (lf 193520556818464) (lf 909828290133966874) (lf 193520556818464) (lf 193520556818464)) (lf 3391829)) (node (node (lf 87421711769747) (lf 981886979388424244) (lf 87421711769747) (lf 87421711769747)) (node (lf 17114325151) (lf 138002266783818) (lf 17114325151) (lf 17114325151)) (node (lf 7449927727) (lf 936842186350706730) (lf 7449927727) (lf 7449927727)) (lf 10469212171)) (node (node (lf 10805829789) (lf 139650460008506) (lf 10805829789) (lf 10805829789)) (node (lf 15638143177) (lf 936849886958714892) (lf 15638143177) (lf 15638143177)) (node (lf 136905775456473) (lf 999913472794427462) (lf 136905775456473) (lf 136905775456473)) (lf 123151745466379))) (node (node (node (lf 13422952580) (lf 119857237147676) (lf 13422952580) (lf 13422952580)) (node (lf 3288719403) (lf 1867860) (lf 3288719403) (lf 3288719403)) (node (lf 1794139) (lf 8560081966206000955414) (lf 1794139) (lf 1794139)) (lf 3178785)) (node (node (lf 10403111059) (lf 17046683688) (lf 10403111059) (lf 10403111059)) (node (lf 1107989973884518550) (lf 1130496975293464602) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 6913024035) (lf 7010555469509138186272) (lf 6913024035) (lf 6913024035)) (lf 3408225)) (node (node (lf 18143888236557) (lf 15302492212) (lf 18143888236557) (lf 18143888236557)) (node (lf 9445602264933327044768) (lf 134704671522884) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 860241) (lf 972885283463266352) (lf 860241) (lf 860241)) (lf 1409035)) (node (node (lf 1335331) (lf 8265123235300205346880) (lf 1335331) (lf 1335331)) (node (lf 114912724082829) (lf 828747003763834900) (lf 114912724082829) (lf 114912724082829)) (lf 2105589) (lf 15435874315))) (node (node (node (lf 95118293049477) (lf 13691617320) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452267) (lf 1144050653250650198) (lf 16040452267) (lf 16040452267)) (node (lf 9224362949183415074970) (lf 1044917583901933590) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3506485)) (node (node (lf 1252017190627065862) (lf 105564659679296) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 9224227824150620029082) (lf 1130517866417356832) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 61029942616135) (lf 8191237162221244547104) (lf 61029942616135) (lf 61029942616135)) (lf 3252619)) (node (node (lf 8117414157133615939724) (lf 139653278580788) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 112713432342723) (lf 134705074339934) (lf 112713432342723) (lf 112713432342723)) (node (lf 2056439) (lf 1044942878038360132) (lf 2056439) (lf 2056439)) (lf 900822184887795723)) (node (node (lf 1351717) (lf 1117004871196672072) (lf 1351717) (lf 1351717)) (node (lf 6375989319) (lf 7674638249566820237332) (lf 6375989319) (lf 6375989319)) (lf 9445881521099734106334) (lf 94568469659676)))) (node (node (node (node (lf 1597573) (lf 9371810766343270563868) (lf 1597573) (lf 1597573)) (node (lf 10920940892388331929636) (lf 136352864600136) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 123709085556881) (lf 1044953870738718740) (lf 123709085556881) (lf 123709085556881)) (lf 3514795)) (node (node (lf 1433759) (lf 12885426216) (lf 1433759) (lf 1433759)) (node (lf 3557187603) (lf 136354877866086) (lf 3557187603) (lf 3557187603)) (node (lf 140202833862863) (lf 828753601236353050) (lf 140202833862863) (lf 140202833862863)) (lf 3227975)) (node (node (lf 1777813) (lf 1008926174841929818) (lf 1777813) (lf 1777813)) (node (lf 140200686117051) (lf 1130507971886301232) (lf 140200686117051) (lf 140200686117051)) (node (lf 136904835916005) (lf 101166210400294) (lf 136904835916005) (lf 136904835916005)) (lf 837755296490422283)) (node (node (lf 12819095703) (lf 12482936890) (lf 12819095703) (lf 12819095703)) (node (lf 57729259987013) (lf 8781370831999322030092) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114800375) (lf 7674755366246876266558) (lf 17114800375) (lf 17114800375)) (lf 123158993657952))) (node (node (node (lf 1351813) (lf 125354795237404) (lf 1351813) (lf 1351813)) (node (lf 97318390292621) (lf 15436709990) (lf 97318390292621) (lf 97318390292621)) (node (lf 186922681647172) (lf 6494019608349008805910) (lf 186922681647172) (lf 186922681647172)) (lf 3293463)) (node (node (lf 1450129) (lf 125358956036136) (lf 1450129) (lf 1450129)) (node (lf 16577405095) (lf 1130488178931875862) (lf 16577405095) (lf 16577405095)) (node (lf 123710025212065) (lf 999883785980395546) (lf 123710025212065) (lf 123710025212065)) (lf 3539285)) (node (node (lf 120407060603027) (lf 125357210992692) (lf 120407060603027) (lf 120407060603027)) (node (lf 175926223028272) (lf 16846094520) (lf 175926223028272) (lf 175926223028272)) (node (lf 140203773452463) (lf 972891880130478122) (lf 140203773452463) (lf 140203773452463)) (lf 15301148679)) (node (node (lf 15100813471) (lf 109964048269376) (lf 15100813471) (lf 15100813471)) (node (lf 1486230763019452426) (lf 8781532961585907662860) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 136904835801273) (lf 1071984262045827142) (lf 136904835801273) (lf 136904835801273)) (lf 1008926169741606923))) (node (node (node (lf 352267) (lf 8486511165991677591580) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 16643981396) (lf 3154468903) (lf 3154468903)) (node (lf 1558297154224209946) (lf 936849887629803542) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3293473)) (node (node (lf 7748434236364146507923) (lf 15302230068) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711688377) (lf 137999044624410) (lf 16711688377) (lf 16711688377)) (node (lf 15369789603) (lf 8781442900588476366880) (lf 15369789603) (lf 15369789603)) (lf 3539297)) (node (node (lf 1279039888305635340) (lf 139651667968052) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 6644342851) (lf 16443441222) (lf 6644342851) (lf 6644342851)) (node (lf 1657385142991847472) (lf 7674755358550294872112) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 109955995041803)) (node (node (lf 3422871587) (lf 9371927879724791709760) (lf 3422871587) (lf 3422871587)) (node (lf 936861435992506508) (lf 720657308937617428) (lf 936861435992506508) (lf 936861435992506508)) (lf 2007229) (lf 16644137080))) (node (node (node (lf 6346382602072256233604) (lf 15302230056) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450033) (lf 9150593986731289870426) (lf 1450033) (lf 1450033)) (node (lf 15101305037) (lf 972891878788300822) (lf 15101305037) (lf 15101305037)) (lf 3440955)) (node (node (lf 1237139) (lf 12886310976) (lf 1237139) (lf 1237139)) (node (lf 12953559227) (lf 1130534359092019232) (lf 12953559227) (lf 12953559227)) (node (lf 108203214782563847118798886) (lf 999887084515278880) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3449251)) (node (node (lf 2214846491) (lf 7379562422871689527354) (lf 2214846491) (lf 2214846491)) (node (lf 112713432342661) (lf 138004682965102) (lf 112713432342661) (lf 112713432342661)) (node (lf 2056419) (lf 127555697705030) (lf 2056419) (lf 2056419)) (lf 981886979388424203)) (node (node (lf 125905692565637) (lf 1117002666804412488) (lf 125905692565637) (lf 125905692565637)) (node (lf 14966989007) (lf 882806691967041556) (lf 14966989007) (lf 14966989007)) (lf 17249067257) (lf 1035922482765021212)))) (node (node (node (node (lf 1335443) (lf 8265042150715703230492) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 1671252) (lf 1400875) (lf 1400875)) (node (lf 941365585509941392) (lf 7010456384819777716246) (lf 941365585509941392) (lf 941365585509941392)) (lf 3244301)) (node (node (lf 1187857) (lf 125357747929128) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 1130488178260787212) (lf 12550824099) (lf 12550824099)) (node (lf 1144037465621479630) (lf 828755800259641370) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3162443)) (node (node (lf 14564139169) (lf 15033794656) (lf 14564139169) (lf 14564139169)) (node (lf 140200686117039) (lf 1130517867491098672) (lf 140200686117039) (lf 140200686117039)) (node (lf 136355080093924) (lf 999900283486847014) (lf 136355080093924) (lf 136355080093924)) (lf 85767544340491)) (node (node (lf 1318945) (lf 1026940574290886714) (lf 1318945) (lf 1318945)) (node (lf 119311039013061) (lf 8781415867995595816972) (lf 119311039013061) (lf 119311039013061)) (node (lf 2089207) (lf 1044953873557291070) (lf 2089207) (lf 2089207)) (lf 119852807913483))) (node (node (node (lf 11074183301) (lf 981870486714236956) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 15301525588) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641372183) (lf 8560054944608236683286) (lf 52232641372183) (lf 52232641372183)) (lf 3244315)) (node (node (lf 14027202705) (lf 15033172008) (lf 14027202705) (lf 14027202705)) (node (lf 12819161239) (lf 134702523662358) (lf 12819161239) (lf 12819161239)) (node (lf 141302345441441) (lf 972888580521803802) (lf 141302345441441) (lf 141302345441441)) (lf 3490135)) (node (node (lf 120409073868947) (lf 112163608395828) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691323553) (lf 134706147819630) (lf 106115691323553) (lf 106115691323553)) (node (lf 139654017433774) (lf 101166881488944) (lf 139654017433774) (lf 139654017433774)) (lf 139646432772107)) (node (node (lf 106113677893777) (lf 13691781184) (lf 106113677893777) (lf 106113677893777)) (node (lf 120410416455883) (lf 1071933684510670860) (lf 120410416455883) (lf 120410416455883)) (node (lf 9187586568371679461560) (lf 999917878491463760) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 1117012562409111563))) (node (node (node (lf 1400971) (lf 1144039660147687452) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 14630469718) (lf 7449468967) (lf 7449468967)) (node (lf 122610379350171) (lf 855766397270605846) (lf 122610379350171) (lf 122610379350171)) (lf 3457321)) (node (node (lf 46732801122323) (lf 864793394579767354) (lf 46732801122323) (lf 46732801122323)) (node (lf 1414164371814629402) (lf 1130496975696117792) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 128108474425509) (lf 118759605141536) (lf 128108474425509) (lf 128108474425509)) (lf 3285391)) (node (node (lf 103914386186389) (lf 704564) (lf 103914386186389) (lf 103914386186389)) (node (lf 15235326147) (lf 138004682096710) (lf 15235326147) (lf 15235326147)) (node (lf 811059) (lf 999917876343980080) (lf 811059) (lf 811059)) (lf 15301246987)) (node (node (lf 12013838499) (lf 9150620994035402981440) (lf 12013838499) (lf 12013838499)) (node (lf 1695823) (lf 828753600833699860) (lf 1695823) (lf 1695823)) (lf 69826438225983) (lf 900805692213231644))) (node (node (node (lf 385041) (lf 119852807651368) (lf 385041) (lf 385041)) (node (lf 4362477585) (lf 136354072559706) (lf 4362477585) (lf 4362477585)) (node (lf 53332690034775) (lf 1071975468637208598) (lf 53332690034775) (lf 53332690034775)) (lf 3350935)) (node (node (lf 12416376981) (lf 119860459044954) (lf 12416376981) (lf 12416376981)) (node (lf 12953559197) (lf 138001058676774) (lf 12953559197) (lf 12953559197)) (node (lf 135805726941351) (lf 8781587015776552484896) (lf 135805726941351) (lf 135805726941351)) (lf 3187075)) (node (node (lf 2080595991) (lf 900822185693216826) (lf 2080595991) (lf 2080595991)) (node (lf 918844288368394372) (lf 972858892767887372) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859763) (lf 999913478834339920) (lf 1859763) (lf 1859763)) (lf 1116994970222805003)) (node (node (lf 125355869642884) (lf 1144024264971305032) (lf 125355869642884) (lf 125355869642884)) (node (lf 16040845519) (lf 1071957876316946452) (lf 16040845519) (lf 16040845519)) (lf 17249018049) (lf 900805692213329948))))) (node (node (node (node (node (lf 548875) (lf 918836589034422300) (lf 548875) (lf 548875)) (node (lf 15503515811) (lf 8486511190180933402696) (lf 15503515811) (lf 15503515811)) (node (lf 5436416017) (lf 936830091722801172) (lf 5436416017) (lf 5436416017)) (lf 3219847)) (node (node (lf 1187979) (lf 102260219002920) (lf 1187979) (lf 1187979)) (node (lf 105564995961004) (lf 9371981940512506298464) (lf 105564995961004) (lf 105564995961004)) (node (lf 69825364451407) (lf 7010483408616565243930) (lf 69825364451407) (lf 69825364451407)) (lf 3522881)) (node (node (lf 1515671) (lf 126455380754516) (lf 1515671) (lf 1515671)) (node (lf 69823350956091) (lf 138000118366250) (lf 69823350956091) (lf 69823350956091)) (node (lf 8121032807) (lf 828759099465662500) (lf 8121032807) (lf 8121032807)) (lf 3408255)) (node (node (lf 10805829787) (lf 112162668970042) (lf 10805829787) (lf 10805829787)) (node (lf 56630687883331) (lf 6272586616372495335436) (lf 56630687883331) (lf 56630687883331)) (node (lf 2023543) (lf 130856380727406) (lf 2023543) (lf 2023543)) (lf 12885426187))) (node (node (node (lf 2483134469) (lf 1008918477186793500) (lf 2483134469) (lf 2483134469)) (node (lf 102816082649251) (lf 125358956970074) (lf 102816082649251) (lf 102816082649251)) (node (lf 5839167571) (lf 6493974572352735019030) (lf 5839167571) (lf 5839167571)) (lf 3260687)) (node (node (lf 5436088337) (lf 5772050472) (lf 5436088337) (lf 5436088337)) (node (lf 1387137825643986964) (lf 138001058463756) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1843297) (lf 828759098794573850) (lf 1843297) (lf 1843297)) (lf 3244369)) (node (node (lf 85231410240267290920763402) (lf 16644407416) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200551866543) (lf 134703329247300) (lf 140200551866543) (lf 140200551866543)) (node (lf 1957999) (lf 909828291207708714) (lf 1957999) (lf 1957999)) (lf 981870490002604060)) (node (node (lf 10625612834976808796176) (lf 15302344762) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 128107668971721) (lf 8781442889593360089100) (lf 128107668971721) (lf 128107668971721)) (node (lf 25233924214) (lf 1071975471724216388) (lf 25233924214) (lf 25233924214)) (lf 136348770959444))) (node (node (node (lf 581639) (lf 8265123215508996046876) (lf 581639) (lf 581639)) (node (lf 846771849111306380) (lf 14630469716) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16711950553) (lf 792716002487304214) (lf 16711950553) (lf 16711950553)) (lf 3440925)) (node (node (lf 10403094675) (lf 15435874344) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974287270038) (lf 1130491477735243802) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9445746397715736690848) (lf 6494019613846566944800) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3318163)) (node (node (lf 8043618172539877081226) (lf 1117002666804314164) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9445602264933595545776) (lf 138003206357054) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449944145) (lf 1044936280431722544) (lf 7449944145) (lf 7449944145)) (lf 15302230023)) (node (node (lf 15101075617) (lf 1035933474257289280) (lf 15101075617) (lf 15101075617)) (node (lf 981896882577490058) (lf 675621312663830548) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2105595) (lf 1071984269159415912) (lf 2105595) (lf 2105595)) (lf 1867787))) (node (node (node (lf 95118293082253) (lf 102266124582952) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040468655) (lf 1144040757645852758) (lf 16040468655) (lf 16040468655)) (node (lf 9224371956933029675210) (lf 8781505945485701529622) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3375413)) (node (node (lf 10537312389) (lf 12483657786) (lf 10537312389) (lf 10537312389)) (node (lf 105015911211163) (lf 1130511269347491872) (lf 105015911211163) (lf 105015911211163)) (node (lf 1099004218327990436) (lf 7674701306558673305632) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3506545)) (node (node (lf 6936696433977169445004) (lf 15033172020) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 46734143692867) (lf 1130525566220091472) (lf 46734143692867) (lf 46734143692867)) (node (lf 2007267) (lf 909831590682116158) (lf 2007267) (lf 2007267)) (lf 136348770959412)) (node (node (lf 12013887651) (lf 981896882375311432) (lf 12013887651) (lf 12013887651)) (node (lf 5302214727) (lf 7010555462912068419604) (lf 5302214727) (lf 5302214727)) (lf 141304358953151) (lf 1116978477548240924)))) (node (node (node (node (lf 1138821) (lf 8043645193033766928412) (lf 1138821) (lf 1138821)) (node (lf 57727649128487) (lf 15302459464) (lf 57727649128487) (lf 57727649128487)) (node (lf 123709085573321) (lf 972891878654083092) (lf 123709085573321) (lf 123709085573321)) (lf 3350935)) (node (node (lf 1302667) (lf 12482723880) (lf 1302667) (lf 1302667)) (node (lf 1466419) (lf 1117019166726881382) (lf 1466419) (lf 1466419)) (node (lf 123710025195727) (lf 972865490777276442) (lf 123710025195727) (lf 123710025195727)) (lf 3227973)) (node (node (lf 12416458901) (lf 123156845822038) (lf 12416458901) (lf 12416458901)) (node (lf 11732696719620923834398) (lf 1130534359763107882) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 8121032745) (lf 828759099599880230) (lf 8121032745) (lf 8121032745)) (lf 3539327)) (node (node (lf 10671579287) (lf 102260353433658) (lf 10671579287) (lf 10671579287)) (node (lf 98531217821735768159698950) (lf 6493974566855176880140) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8523800679) (lf 936853181466984510) (lf 8523800679) (lf 8523800679)) (lf 1144024264971190283))) (node (node (node (lf 4630814725) (lf 1117004868243882012) (lf 4630814725) (lf 4630814725)) (node (lf 837764100167843978) (lf 1117015866581385312) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14698569923) (lf 8560009908611962896406) (lf 14698569923) (lf 14698569923)) (lf 3211543)) (node (node (lf 11879456909) (lf 15301525544) (lf 11879456909) (lf 11879456909)) (node (lf 12819308695) (lf 134702523645972) (lf 12819308695) (lf 12819308695)) (node (lf 1585320401457250336) (lf 855768596293861402) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3424597)) (node (node (lf 102815008792731) (lf 12482723892) (lf 102815008792731) (lf 102815008792731)) (node (lf 9371810785588751483038) (lf 134704134553680) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 8523735119) (lf 1044928579018211370) (lf 8523735119) (lf 8523735119)) (lf 1116978478823964700)) (node (node (lf 106113677910173) (lf 918844288031850560) (lf 106113677910173) (lf 106113677910173)) (node (lf 1044953874766045380) (lf 118759604977676) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 141303956185305) (lf 1044949469739221062) (lf 141303956185305) (lf 141303956185305)) (lf 704523))) (node (node (node (lf 1138699) (lf 9150566931048665137180) (lf 1138699) (lf 1138699)) (node (lf 3288719399) (lf 139653278580820) (lf 3288719399) (lf 3288719399)) (node (lf 52232909840411) (lf 8781442895090918227990) (lf 52232909840411) (lf 52232909840411)) (lf 3211553)) (node (node (lf 14161207443) (lf 109962706092084) (lf 14161207443) (lf 14161207443)) (node (lf 1581241) (lf 1130500273828397082) (lf 1581241) (lf 1581241)) (node (lf 1594330349826490402) (lf 7231916398394055458848) (lf 1594330349826490402) (lf 1594330349826490402)) (lf 3440993)) (node (node (lf 15944730714125) (lf 126457528238132) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445602263833815416992) (lf 1103509465208782916) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 860209) (lf 936845484885590064) (lf 860209) (lf 860209)) (lf 1409163)) (node (node (lf 2617548835) (lf 1026940574693539904) (lf 2617548835) (lf 2617548835)) (node (lf 112713566560397) (lf 972862191839690772) (lf 112713566560397) (lf 112713566560397)) (lf 2105565) (lf 1117019160754192486))) (node (node (node (lf 112710479093893) (lf 11543412776) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226791) (lf 1026943874973302874) (lf 12819226791) (lf 12819226791)) (node (lf 15101305051) (lf 1071939182068809750) (lf 15101305051) (lf 15101305051)) (lf 3522869)) (node (node (lf 10256777031044682629126) (lf 981890283426496576) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9224227824150619963546) (lf 134704671227936) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 57731273252903) (lf 8781532972581023940640) (lf 57731273252903) (lf 57731273252903)) (lf 3375481)) (node (node (lf 8117414155484147122316) (lf 15435874356) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125907571876035) (lf 134705745428584) (lf 125907571876035) (lf 125907571876035)) (node (lf 2023651) (lf 1071964475802632260) (lf 2023651) (lf 2023651)) (lf 112162668757003)) (node (node (lf 29139809902627) (lf 981894675970031688) (lf 29139809902627) (lf 29139809902627)) (node (lf 7449731143) (lf 972874286467776532) (lf 7449731143) (lf 7449731143)) (lf 9445881521099734106302) (lf 94568469676060)))) (node (node (node (node (lf 1204363) (lf 918844285615931420) (lf 1204363) (lf 1204363)) (node (lf 1333122667058085924) (lf 139651399532616) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 123709085524113) (lf 1071975468502990868) (lf 123709085524113) (lf 123709085524113)) (lf 3383707)) (node (node (lf 1695903) (lf 1116998268757737512) (lf 1695903) (lf 1695903)) (node (lf 1532083) (lf 9372063008604333998182) (lf 1532083) (lf 1532083)) (node (lf 140202833862815) (lf 7674593216869081333786) (lf 140202833862815) (lf 140202833862815)) (lf 3260743)) (node (node (lf 14564139157) (lf 125358956707930) (lf 14564139157) (lf 14564139157)) (node (lf 12953575599) (lf 1130511270421233712) (lf 12953575599) (lf 12953575599)) (node (lf 128108608659657) (lf 909828290939273254) (lf 128108608659657) (lf 128108608659657)) (lf 864776894657298443)) (node (node (lf 14966579351) (lf 1144016568389894202) (lf 14966579351) (lf 14966579351)) (node (lf 57729796874311) (lf 828753600296828940) (lf 57729796874311) (lf 57729796874311)) (node (lf 16712130791) (lf 972888582937722942) (lf 16712130791) (lf 16712130791)) (lf 15302492171))) (node (node (node (lf 1613957) (lf 1035913683047972892) (lf 1613957) (lf 1613957)) (node (lf 103915460059301) (lf 16644669560) (lf 103915460059301) (lf 103915460059301)) (node (lf 186922681647124) (lf 765694404723032086) (lf 186922681647124) (lf 186922681647124)) (lf 3326231)) (node (node (lf 1712273) (lf 14630469672) (lf 1712273) (lf 1712273)) (node (lf 12819259559) (lf 1130491477466808342) (lf 12819259559) (lf 12819259559)) (node (lf 123710025179345) (lf 1044919782925189146) (lf 123710025179345) (lf 123710025179345)) (lf 3359063)) (node (node (lf 120409073885339) (lf 12885426228) (lf 120409073885339) (lf 120409073885339)) (node (lf 175926223028256) (lf 134705074077790) (lf 175926223028256) (lf 175926223028256)) (node (lf 139654017630414) (lf 1044953872215113770) (lf 139654017630414) (lf 139654017630414)) (lf 15301148683)) (node (node (lf 10805813393) (lf 112163071623232) (lf 10805813393) (lf 10805813393)) (node (lf 1486237360290619402) (lf 936825693676290060) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 9445854497302812360920) (lf 8191291228506517274698) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 125358956036107))) (node (node (node (lf 614411) (lf 123155772080156) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 17046683732) (lf 4228243499) (lf 4228243499)) (node (lf 1558295504352788506) (lf 118759605059606) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3326241)) (node (node (lf 1220629) (lf 126455380754484) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 1130514567479771162) (lf 1531963) (lf 1531963)) (node (lf 15504007363) (lf 882806692772347936) (lf 15504007363) (lf 15504007363)) (lf 3309923)) (node (node (lf 1279038238836817932) (lf 688180) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5033746499) (lf 138003608223814) (lf 5033746499) (lf 5033746499)) (node (lf 974931) (lf 972888581998198832) (lf 974931) (lf 974931)) (lf 5637570571)) (node (node (lf 6644097059) (lf 123158187999296) (lf 6644097059) (lf 6644097059)) (node (lf 990906280989769868) (lf 7674566191972782178324) (lf 990906280989769868) (lf 990906280989769868)) (lf 1810621) (lf 17046683659))) (node (node (node (lf 7526974222789667537028) (lf 1409064) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4362477615) (lf 9371954915616207143002) (lf 4362477615) (lf 4362477615)) (node (lf 15101304989) (lf 8560226081394077073430) (lf 15101304989) (lf 15101304989)) (lf 3506491)) (node (node (lf 1302679) (lf 109962706190408) (lf 1302679) (lf 1302679)) (node (lf 12685107373) (lf 134704671260708) (lf 12685107373) (lf 12685107373)) (node (lf 128108608643239) (lf 1071944679626948640) (lf 128108608643239) (lf 128108608643239)) (lf 3473785)) (node (node (lf 2214846487) (lf 864793388674187322) (lf 2214846487) (lf 2214846487)) (node (lf 125907571875973) (lf 1130534363252768862) (lf 125907571875973) (lf 125907571875973)) (node (lf 2056403) (lf 130854232637510) (lf 2056403) (lf 2056403)) (lf 1008908577555300359)) (node (node (lf 94569074278532) (lf 981894675970048072) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040730831) (lf 101165002440724) (lf 16040730831) (lf 16040730831)) (lf 17249067233) (lf 11544002588)))) (node (node (node (node (lf 1597587) (lf 8486403079600620503068) (lf 1597587) (lf 1597587)) (node (lf 1342097980609806346) (lf 136353133035604) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1008921229322190992) (lf 693636810684973078) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3260685)) (node (node (lf 2214731789) (lf 13422362664) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 1130491476795719692) (lf 12550824083) (lf 12550824083)) (node (lf 1008928926708908190) (lf 7674611231267590848538) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3195211)) (node (node (lf 1777849) (lf 1867948) (lf 1777849) (lf 1777849)) (node (lf 140200686117023) (lf 134704671359024) (lf 140200686117023) (lf 140200686117023)) (node (lf 128108541542600) (lf 1044936279760633894) (lf 128108541542600) (lf 128108541542600)) (lf 85771235786780)) (node (node (lf 53330676293663) (lf 119859250413626) (lf 53330676293663) (lf 53330676293663)) (node (lf 14027399365) (lf 7010555458514021908492) (lf 14027399365) (lf 14027399365)) (node (lf 2023655) (lf 1071975471321563198) (lf 2023655) (lf 2023655)) (lf 688135))) (node (node (node (lf 13221666949) (lf 1008892084881113116) (lf 13221666949) (lf 13221666949)) (node (lf 103915460010125) (lf 704596) (lf 103915460010125) (lf 103915460010125)) (node (lf 12618104422856248672326) (lf 8781415873493153955862) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3277083)) (node (node (lf 1204243) (lf 126459138850856) (lf 1204243) (lf 1204243)) (node (lf 16577454231) (lf 138001058545686) (lf 16577454231) (lf 16577454231)) (node (lf 9445746397716005191888) (lf 972891879056736282) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3359067)) (node (node (lf 6862900449933387776138) (lf 109956800512052) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557171377) (lf 138004682702958) (lf 106115557171377) (lf 106115557171377)) (node (lf 1144045712428351662) (lf 909828291610361904) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 102266124582923)) (node (node (lf 123705863938193) (lf 981890277923520576) (lf 123705863938193) (lf 123705863938193)) (node (lf 120410282221763) (lf 972891878117212172) (lf 120410282221763) (lf 120410282221763)) (node (lf 9445854496202495295672) (lf 1044953874765250640) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 1144034160575987723))) (node (node (node (lf 1663115) (lf 126454307012636) (lf 1663115) (lf 1663115)) (node (lf 7449600047) (lf 1117012562409111638) (lf 7449600047) (lf 7449600047)) (node (lf 122610245066955) (lf 7453340372176197894166) (lf 122610245066955) (lf 122610245066955)) (lf 3522857)) (node (node (lf 46732801187861) (lf 900822191598796858) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414164371814563866) (lf 1130500274231050272) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 125909316706469) (lf 999900283084193824) (lf 125909316706469) (lf 125909316706469)) (lf 3375473)) (node (node (lf 103914386186381) (lf 125358956036148) (lf 103914386186381) (lf 103914386186381)) (node (lf 14161633475) (lf 138003206455370) (lf 14161633475) (lf 14161633475)) (node (lf 679987) (lf 1044953872617766960) (lf 679987) (lf 679987)) (lf 425991)) (node (node (lf 15235063971) (lf 136352327729216) (lf 15235063971) (lf 15235063971)) (node (lf 5436465227) (lf 6494019607249497178132) (lf 5436465227) (lf 5436465227)) (lf 1720444884563640414) (lf 85767544438812))) (node (node (node (lf 253963) (lf 15301247016) (lf 253963) (lf 253963)) (node (lf 11215908654132681310224) (lf 139652607492186) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 69825498701915) (lf 8560289131788860375062) (lf 69825498701915) (lf 69825498701915)) (lf 3375425)) (node (node (lf 14563860629) (lf 123158993928288) (lf 14563860629) (lf 14563860629)) (node (lf 12684992669) (lf 134704671277094) (lf 12684992669) (lf 12684992669)) (node (lf 1108016365787996386) (lf 999917875270238240) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3219847)) (node (node (lf 4228112411) (lf 8043681238323460374586) (lf 4228112411) (lf 4228112411)) (node (lf 1026930679425286276) (lf 6493929530858903093260) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1728691) (lf 1044949475108126800) (lf 1728691) (lf 1728691)) (lf 1144016568389681163)) (node (node (lf 1368103) (lf 8265123239698251857992) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 972881983049285652) (lf 1712209) (lf 1712209)) (lf 17248821441) (lf 981870486713958428))))) (node (node (node (node (node (lf 548883) (lf 8043618171436002656284) (lf 548883) (lf 548883)) (node (lf 15503581351) (lf 123158724870216) (lf 15503581351) (lf 15503581351)) (node (lf 12396644407632502259728) (lf 118757188485140) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3252619)) (node (node (lf 1302673) (lf 981886979388424232) (lf 1302673) (lf 1302673)) (node (lf 97318457409680) (lf 136354475212896) (lf 97318457409680) (lf 97318457409680)) (node (lf 69825364451359) (lf 7231844337501482516506) (lf 69825364451359) (lf 69825364451359)) (lf 3547567)) (node (node (lf 1777815) (lf 1409108) (lf 1777815) (lf 1777815)) (node (lf 69823350956079) (lf 1130514568553513002) (lf 69823350956079) (lf 69823350956079)) (node (lf 7047274569) (lf 972874287541518372) (lf 7047274569) (lf 7047274569)) (lf 3441023)) (node (node (lf 10805829783) (lf 981896881435787322) (lf 10805829783) (lf 10805829783)) (node (lf 98530627489893313900199942) (lf 828747003226963980) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8523817079) (lf 1071978769453793374) (lf 8523817079) (lf 8523817079)) (lf 1144019866924613643))) (node (node (node (lf 4630618117) (lf 125358017052700) (lf 4630618117) (lf 4630618117)) (node (lf 6862972516324592599178) (lf 14631403610) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107603027) (lf 828750302432985110) (lf 6107603027) (lf 6107603027)) (lf 3326223)) (node (node (lf 5436219409) (lf 119852807913512) (lf 5436219409) (lf 5436219409)) (node (lf 169328347742228) (lf 134704671064076) (lf 169328347742228) (lf 169328347742228)) (node (lf 53332689952801) (lf 972874286870429722) (lf 53332689952801) (lf 53332689952801)) (lf 3342673)) (node (node (lf 85232590831888008332066826) (lf 17047060606) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200551866527) (lf 16443179078) (lf 140200551866527) (lf 140200551866527)) (node (lf 8523735143) (lf 118759605223466) (lf 8523735143) (lf 8523735143)) (lf 1008892084880637959)) (node (node (lf 10625756950164884652048) (lf 126456320278586) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14564335817) (lf 882806691430170636) (lf 14564335817) (lf 14564335817)) (node (lf 25233924200) (lf 1044946171204288582) (lf 25233924200) (lf 25233924200)) (lf 139646433132555))) (node (node (node (lf 1646725) (lf 1026940572277620764) (lf 1646725) (lf 1646725)) (node (lf 846773498580074636) (lf 1117012562409111636) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16711885001) (lf 7674638250666331865110) (lf 16711885001) (lf 16711885001)) (lf 3490077)) (node (node (lf 12013707411) (lf 1144040757645852712) (lf 12013707411) (lf 12013707411)) (node (lf 1107986675349635222) (lf 1130493676758532122) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9445746396616225063072) (lf 972870988738150432) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3342687)) (node (node (lf 1286173) (lf 13690912820) (lf 1286173) (lf 1286173)) (node (lf 9445602264933595545760) (lf 1130525565012131902) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7449944113) (lf 1071957878195994672) (lf 7449944113) (lf 7449944113)) (lf 15302230027)) (node (node (lf 123708011454609) (lf 12885606464) (lf 123708011454609) (lf 123708011454609)) (node (lf 981897982089117834) (lf 7453160227091591118868) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056413) (lf 8781695136252470034526) (lf 2056413) (lf 2056413)) (lf 1867915))) (node (node (node (lf 112710479126669) (lf 105564659515432) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745452199) (lf 16643981398) (lf 11745452199) (lf 11745452199)) (node (lf 9224371956933029675162) (lf 8781532967083465801750) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3391797)) (node (node (lf 85771907383428) (lf 900825490133680192) (lf 85771907383428) (lf 85771907383428)) (node (lf 102816351084699) (lf 137999447277600) (lf 102816351084699) (lf 102816351084699)) (node (lf 1099005867796758692) (lf 972881983854592032) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3359091)) (node (node (lf 8117288054694580748428) (lf 1867828) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 46734143692805) (lf 1103509466014089296) (lf 46734143692805) (lf 46734143692805)) (node (lf 2007251) (lf 118760007991358) (lf 2007251) (lf 2007251)) (lf 139646432870411)) (node (node (lf 15235113123) (lf 1035940077903855688) (lf 15235113123) (lf 15235113123)) (node (lf 6375989323) (lf 7231916391796985692180) (lf 6375989323) (lf 6375989323)) (lf 141304358756543) (lf 864785696924631068)))) (node (node (node (node (lf 1204357) (lf 8486367050803601473564) (lf 1204357) (lf 1204357)) (node (lf 57727649128485) (lf 1117018065336205384) (lf 57727649128485) (lf 57727649128485)) (node (lf 123709085556937) (lf 8781587009179482718228) (lf 123709085556937) (lf 123709085556937)) (lf 3449251)) (node (node (lf 1433739) (lf 125357210992680) (lf 1433739) (lf 1433739)) (node (lf 3959857203) (lf 1144040764491153510) (lf 3959857203) (lf 3959857203)) (node (lf 140202833862875) (lf 8781388854094412939290) (lf 140202833862875) (lf 140202833862875)) (lf 3162439)) (node (node (lf 14563942549) (lf 15302230102) (lf 14563942549) (lf 14563942549)) (node (lf 11732696719070832476190) (lf 134702523875376) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 7047028777) (lf 855785095410728998) (lf 7047028777) (lf 7047028777)) (lf 94568469200907)) (node (node (lf 12819095707) (lf 981886979388637242) (lf 12819095707) (lf 12819095707)) (node (lf 1646665) (lf 828750301761896460) (lf 1646665) (lf 1646665)) (node (lf 8523800663) (lf 118760007057470) (lf 8523800663) (lf 8523800663)) (lf 13690912779))) (node (node (node (lf 1155205) (lf 1144026466008154140) (lf 1155205) (lf 1155205)) (node (lf 837765199679471754) (lf 1867980) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14698569875) (lf 8781370837496880168982) (lf 14698569875) (lf 14698569875)) (lf 3227927)) (node (node (lf 14026940557) (lf 704552) (lf 14026940557) (lf 14026940557)) (node (lf 16577454265) (lf 138001058529300) (lf 16577454265) (lf 16577454265)) (node (lf 193520556703776) (lf 972881983451938842) (lf 193520556703776) (lf 193520556703776)) (lf 3473749)) (node (node (lf 120407194837147) (lf 900825483422728244) (lf 120407194837147) (lf 120407194837147)) (node (lf 1581121) (lf 138002669437008) (lf 1581121) (lf 1581121)) (node (lf 8523735087) (lf 7674755355251759988778) (lf 8523735087) (lf 8523735087)) (lf 1144000075715018763)) (node (node (lf 123705863954589) (lf 900825484228100160) (lf 123705863954589) (lf 123705863954589)) (node (lf 1663051) (lf 1044936278015803404) (lf 1663051) (lf 1663051)) (node (lf 141303956185273) (lf 127557845188678) (lf 141303956185273) (lf 141303956185273)) (lf 136347495612427))) (node (node (node (lf 106507) (lf 9371927859933582409756) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 15435874388) (lf 4228259887) (lf 4228259887)) (node (lf 1558297154224275530) (lf 855785094336987158) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244321)) (node (node (lf 12013756563) (lf 11543429172) (lf 12013756563) (lf 12013756563)) (node (lf 16711688377) (lf 138001058578458) (lf 16711688377) (lf 16711688377)) (node (lf 15504023779) (lf 792721500045443104) (lf 15504023779) (lf 15504023779)) (lf 3490145)) (node (node (lf 18143888187405) (lf 1671220) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 138002265882694) (lf 4765294659) (lf 4765294659)) (node (lf 663601) (lf 118759067533360) (lf 663601) (lf 663601)) (lf 139649520484363)) (node (node (lf 2885984291) (lf 119859653066816) (lf 2885984291) (lf 2885984291)) (node (lf 121509793849485) (lf 828750302298767380) (lf 121509793849485) (lf 121509793849485)) (lf 2105533) (lf 16643981319))) (node (node (node (lf 112711552835717) (lf 11543429160) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452263) (lf 8486511200076538052698) (lf 16040452263) (lf 16040452263)) (node (lf 14832853197) (lf 972888580253368342) (lf 14832853197) (lf 14832853197)) (lf 3359035)) (node (node (lf 1252047977422446598) (lf 125357211877440) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 9224218816401005428890) (lf 138003206111264) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 61029808136231) (lf 936836688792567840) (lf 61029808136231) (lf 61029808136231)) (lf 3408249)) (node (node (lf 8117414157133615890572) (lf 16643981364) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125907840311491) (lf 138004280311912) (lf 125907840311491) (lf 125907840311491)) (node (lf 2023635) (lf 114361557975110) (lf 2023635) (lf 2023635)) (lf 102260219002891)) (node (node (lf 29139809902597) (lf 1035937872303784008) (lf 29139809902597) (lf 29139809902597)) (node (lf 7449862223) (lf 8191147083631627206676) (lf 7449862223) (lf 7449862223)) (lf 9445881521099733975230) (lf 1008900885000749084)))) (node (node (node (node (lf 1335435) (lf 900805693018800156) (lf 1335435) (lf 1335435)) (node (lf 1333122667527872550) (lf 15302492244) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 1008921229322191048) (lf 8781695095570539806740) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3178765)) (node (node (lf 1695919) (lf 112163608395816) (lf 1695919) (lf 1695919)) (node (lf 1466531) (lf 139654620758136) (lf 1466531) (lf 1466531)) (node (lf 140202699612367) (lf 8191102050933888303130) (lf 140202699612367) (lf 140202699612367)) (lf 3342663)) (node (node (lf 1515681) (lf 14631141466) (lf 1515681) (lf 1515681)) (node (lf 12953575583) (lf 138000521019440) (lf 12953575583) (lf 12953575583)) (node (lf 136904835915977) (lf 936849888703545382) (lf 136904835915977) (lf 136904835915977)) (lf 900805692213133323)) (node (node (lf 14966841503) (lf 981886979388653626) (lf 14966841503) (lf 14966841503)) (node (lf 57729796874309) (lf 6494019602851450667020) (lf 57729796874309) (lf 57729796874309)) (node (lf 2040055) (lf 972891881472655422) (lf 2040055) (lf 2040055)) (lf 1671179))) (node (node (node (lf 11074117765) (lf 10469670940) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 17047322750) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531270608053633044) (lf 7453250300183650320406) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3162395)) (node (node (lf 11879587985) (lf 125359358738472) (lf 11879587985) (lf 11879587985)) (node (lf 12819259543) (lf 1130496975025029142) (lf 12819259543) (lf 12819259543)) (node (lf 141302345490649) (lf 1071941381092065306) (lf 141302345490649) (lf 141302345490649)) (lf 3408215)) (node (node (lf 102815008776339) (lf 1116998268757737524) (lf 102815008776339) (lf 102815008776339)) (node (lf 175926222913568) (lf 138003608961118) (lf 175926222913568) (lf 175926222913568)) (node (lf 139654017630382) (lf 1071975469979385898) (lf 139654017630382) (lf 139654017630382)) (lf 1138728)) (node (node (lf 12953329821) (lf 125358017347648) (lf 12953329821) (lf 12953329821)) (node (lf 12175256455500754599946) (lf 118756651614220) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9445854497302812360888) (lf 8560226109981379395658) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 125358956437594))) (node (node (node (lf 1155211) (lf 9371954881531346681884) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 1008926169741606998) (lf 7449468971) (lf 7449468971)) (node (lf 12765570287405265141786) (lf 1044936278686892054) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3211559)) (node (node (lf 29139004465171) (lf 1409076) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638576050203) (lf 138003206062106) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007331) (lf 101165807747104) (lf 15504007331) (lf 15504007331)) (lf 3424615)) (node (node (lf 88521223397517) (lf 119852807929908) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624713411) (lf 134705744511046) (lf 13624713411) (lf 13624713411)) (node (lf 974899) (lf 972891880533131312) (lf 974899) (lf 974899)) (lf 5771788299)) (node (node (lf 11208532131) (lf 9150593972437638709312) (lf 11208532131) (lf 11208532131)) (node (lf 990904631520952460) (lf 972865490374623252) (lf 990904631520952460) (lf 990904631520952460)) (lf 1153058959936684220) (lf 1144050653250650123))) (node (node (node (lf 7527046280383705464964) (lf 139649520484392) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362477609) (lf 15302606938) (lf 4362477609) (lf 4362477609)) (node (lf 14832738461) (lf 8781587010278994346006) (lf 14832738461) (lf 14832738461)) (lf 3522875)) (node (node (lf 10805764245) (lf 1035937877001551944) (lf 10805764245) (lf 10805764245)) (node (lf 12685107357) (lf 1130500274633703462) (lf 12685107357) (lf 12685107357)) (node (lf 131407277777063) (lf 972891879459389472) (lf 131407277777063) (lf 131407277777063)) (lf 3506553)) (node (node (lf 4228128799) (lf 8043645209526441345082) (lf 4228128799) (lf 4228128799)) (node (lf 125907840311429) (lf 1103512766159634536) (lf 125907840311429) (lf 125907840311429)) (node (lf 2056371) (lf 1044946176573243466) (lf 2056371) (lf 2056371)) (lf 125356808290315)) (node (node (lf 125355869642914) (lf 1008916274136924232) (lf 125355869642914) (lf 125355869642914)) (node (lf 14966972619) (lf 936849887495585812) (lf 14966972619) (lf 14966972619)) (lf 17249067201) (lf 1116987276057837596)))) (node (node (node (node (lf 1597603) (lf 109961632350236) (lf 1597603) (lf 1597603)) (node (lf 10994520702000933650442) (lf 119860458373206) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1008921229322158224) (lf 7453178242589612261398) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3162383)) (node (node (lf 3288473613) (lf 1117002666804314152) (lf 3288473613) (lf 3288473613)) (node (lf 29140480991253) (lf 1130496974353940492) (lf 29140480991253) (lf 29140480991253)) (node (lf 1144037465621479582) (lf 972870988335497242) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3244363)) (node (node (lf 972878685320429716) (lf 136354744074360) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12819325103) (lf 138003206242352) (lf 12819325103) (lf 12819325103)) (node (lf 1117020816129425608) (lf 1071957877524906022) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 85767678558219)) (node (node (lf 35736342732817) (lf 9150566947541339553850) (lf 35736342732817) (lf 35736342732817)) (node (lf 128107668906181) (lf 7231916387398939181068) (lf 128107668906181) (lf 128107668906181)) (node (lf 2039929) (lf 118760409710660) (lf 2039929) (lf 2039929)) (lf 688139))) (node (node (node (lf 13221798021) (lf 125354795253788) (lf 13221798021) (lf 13221798021)) (node (lf 846773498580123812) (lf 139646433149012) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12618104422856248672278) (lf 828759098526138390) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3293467)) (node (node (lf 1543675923) (lf 1867816) (lf 1543675923) (lf 1543675923)) (node (lf 16577257623) (lf 134704671146006) (lf 16577257623) (lf 16577257623)) (node (lf 8302034753247350751392) (lf 1044953871141371930) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3391835)) (node (node (lf 8043492070650799079562) (lf 981894675969933364) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115288670369) (lf 1130514569895690302) (lf 106115288670369) (lf 106115288670369)) (node (lf 909417) (lf 936849889374634032) (lf 909417) (lf 909417)) (lf 105564659515403)) (node (node (lf 123708011454621) (lf 12885590080) (lf 123708011454621) (lf 123708011454621)) (node (lf 8043708269824413548682) (lf 8781587004781436207116) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2089211) (lf 1071975472529522768) (lf 2089211) (lf 2089211)) (lf 15033171979))) (node (node (node (lf 9887580933094851559428) (lf 9371981903129110954012) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11879702699) (lf 15033172054) (lf 11879702699) (lf 11879702699)) (node (lf 122610245066907) (lf 7674701301061115166742) (lf 122610245066907) (lf 122610245066907)) (lf 3195179)) (node (node (lf 46732801122309) (lf 112162669690938) (lf 46732801122309) (lf 46732801122309)) (node (lf 1414162721943142426) (lf 134702523744288) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 128108474179749) (lf 1044936279357980704) (lf 128108474179749) (lf 128108474179749)) (lf 3408241)) (node (node (lf 121506572230797) (lf 14630469684) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235375299) (lf 1130534361910591562) (lf 15235375299) (lf 15235375299)) (node (lf 1666396739890462770) (lf 1071975470382039088) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 425995)) (node (node (lf 11476983971) (lf 139650862661696) (lf 11476983971) (lf 11476983971)) (node (lf 5436465223) (lf 8191120062033862934548) (lf 5436465223) (lf 5436465223)) (lf 1720444884563640382) (lf 981870486713860124))) (node (node (node (lf 385055) (lf 126450682724392) (lf 385055) (lf 385055)) (node (lf 106114751783085) (lf 9372063002007264231514) (lf 106114751783085) (lf 106114751783085)) (node (lf 69825498701911) (lf 8781695096670051434518) (lf 69825498701911) (lf 69825498701911)) (lf 3408193)) (node (node (lf 1319063) (lf 1671340) (lf 1319063) (lf 1319063)) (node (lf 864795044787617948) (lf 1130500274902138922) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1108013067185963174) (lf 1044953871544025120) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3416479)) (node (node (lf 6375596059) (lf 8265042167208377647162) (lf 6375596059) (lf 6375596059)) (node (lf 1026932878649892996) (lf 8559964867118130970636) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9224480056518695862450) (lf 1071971072872398928) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 105558753935371)) (node (node (lf 10846892702916925472774) (lf 8486484168583169130568) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 53331750412361) (lf 882786895523250196) (lf 53331750412361) (lf 53331750412361)) (lf 1157564758855778496) (lf 125354794975260))))))
set_option maxRecDepth 524288 in
private def p22618 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcfc457819b0b8222d42df88cb0e6e170c0c28141037e22ec23e84ab08fa1b2c36786ff0da21afc38584510aaa178219fcabd01d222bc2bb856b06020b14167833f1192199c4404e79895610842d246f18de61bc2333c5c3111a0a3c2df88cb0b0e17242d286ef0dfe199c33882a105be07ac10d8e78957b22bc55e8101157a22bc08d8ac0915f170c44685bf119617242e288af06020c144498e8d859a0d1a55ecabd028a2b3a73ec6bb0da21c2a457c5c3111a170445a85bf119622bc2c784830bc21c1437f86711cf91aae37f86aa9d131bfc3388e889d170a3c1514e898b8639f44464e878b862692742c5770ad60b2a337c2db0666185630a866e9d07163c23f85e09d030a3c1504e7f80b2170c116822b0036024c7264145831a051273ec2db051e220273dc3f50a751c0638187011c85396604380b11cb1398e1fd853a9caf0fd404c4aab8152395a54ec0c51cc92a6e0eb81f495332a745558a9902922a6a555c14f02962aa254ecaab158a053454e41e3851e078a55ace63156605cc55a46618db60876330821c9ce303ac06180bf155118ae02080ea81e30104041862b01e1078e15081e305b539be381866e9cc705d40bd8ac48c331bf430c4e61806e01ca72bc057005e01ca4d3c5c3134d2d3e2e485c7005e00c40b6460787e2181a59bc3e907da2d3a306c697010618343134b2b8c46020a588c0830712188c580c6eb0d25181e02b85c11cc10ed658b838d86aa10ec1c6414580b20512000c0011ce2398c1558b01167a0aac13685c90b8a170c2df80531622181c1a6832d057605c40cb818f07692a9606186088c0f2c4459e8001055639c413685c30b7e062419682bb0c0e2a92594c0331be1181e55e8b2902f6030c020809f04ae014c3a68b2b01320f6c3034b2b817215245974b29959e06dc7344b1185562c42570c05d156f0fc404c400185560002304c609010518be375862e876b094455e8ae1159e010406180a301d60ed4315c62f0dd6188a304c6090c4900061368e570002075c01b82090ae615ac27e81d70c55181e0418b290c46181c31780f10a9210ec59783f3166d18ae5b9804a86d701440298aca800300041b546058df618aa1b5c02f1cf5000600085c904da015c73b823f0b8e15cc2b18087031e0624017804b00ee01cc0b480e300420dac272891c83df07bc46943b5957a2cdc02083ef010500062e4826d00ae39dc11f8b3d0b8e1704008801b003e399473d8087012a05c40cb818900e60f1c0b48147076a064c00043b5803639940e585c904da39dc11f8053156e01043028acd16422c6406183ef089a0ed473781268c7b1b6c31e46058c0a0444595460584ae014c2e083e9122e087432f86050c42020c0518ac5089a2bc273dc5c904da015c73b823f0b8a170c2df832d0556395c1a681b700e52ade15582bb157900060008ab69cf308fc43a4e578b9217142e185bf010e02ac72b400195b62bfc5658b0b160e028c128805101860fbc22680009cef170c0ef822e8c13182431880ea9ceb05ec0754b738a2a07e259ecb3d023a2dca31cc6fd0c7139c62e485c30486091c02d82691ce139ce1238e7183b208ba347c6fb0d1d1a8631c83b18dfa1882000c1270c7218f430286090c421a84041800107610cee19d832c9cdf18f436d86a09cdb192c0d34e598b9217142e185bf1cb139ae0d280831cbb39743254e698b861704733c059028139960c78e4c9cc7170c0fdc05b03f539861e583c29c03017470041458b8617040a241fb84d208aa0fbc1f7002207ea72fc059028b032c0a24e5d8df6187a72dc26d0dc3075c10446118c221b8272cc0890166395e1a6832c9cab37442d04e538026007c0fa4e51806a0e72727c0b3050d39362e185c11c9701640a24dd58b0e3752724c095065938ce201850b1c35078e719866e83c307840f1857e8c27184c37b4e4780ce0f62722c12302a1390e2c385e09c831bbc71fc6ff0ccd183e378860f0d020cca71ec425086938ee2c88383087938e604b84a09c6f165c2c085fb059e16e20eec1dd0041185630a867c9c6b1ab421a46698cd20cd430786809c671c0c3324e318c8a1ab637986ac8d7b1af438186409c5f16fc2c985ec9c5b1aa4715c7030d7938a60df84c68d6b1c0c35a4e278b860bac176829b0451389637986689c4711dc03381bd02d538860f3826b0451387e17d85d69c3b099c11446dd8e021c0c36e4e1b8b421b3625484218de21bcc3664417882e022c2104e198be616da70bc42508653856007801d06f5384e0ed81d91c1d38461758e0f00b60764134822885df170c17a82ee9c1f170c1774e0d810e022c24e4e0b8b7e17dc704c2f90bad381e34a8e058db618c2701c091004107760ed81dd0afd38061fb83c69bff0fec04c4dfd819210c26fdc47307a937e60c5849c8b7b17ec2de4df78b2a16ea6fac01d01cd37ce23983d89be30ea40254def8b0216f26f6c5810b2616e26f5c3f3083d37a62df85c31355379e059804a9bcb0e8c025449f816e0cfc144449b893e025424d439d816a0e740254de38aea159c6f0c4771bbf0bf42eb4ddd8aea159c17d8ddb88ee175a6ecc26b0455089e0ef82269baf11cc2eb4415819203440b4440d881a105404c4dd58b46374e2ef8dd18dda373e38187009b9b162c2d24dcb81a204fa6e4c47b0856113a516c4031459) (ReplayFast.packedGroup 6 0x175a0b3c05101820524092416582ce17540b2434b8d8a19e21a1c34b0b9e0d0a075c1410b8216fc07589a70b7e048c74f886281d729f42938a7881071bec31b40098012020c2bb856b028a0b12041c117010604745a24083810604745ae40838c420fa43388b030012044408e880911b6024c0c880eb15de060458f80a30662020a075c3e71d1d020e020805500b217042e180830286051c73540838082015400d80bd041213a407586310db6189434a808301460ed459048db8012172402c85c71cd205bc054897911b62bba4bcc3db013209bc59b48db801239a40a386210ce22c0c40481810082015446d80a3066239aa46dc621163d2026004814515811dd605f80ea8c4300240a285770ad618841624623848a02b4144462187d2098405982cd0511158e02c819116e90fa67598009828200242bb856b01fe0e7608b82c486d70984143400996d219c42e48b5500122cfc1b5839d016a0fa40258031006600bc5a7823f15321fd21f4cb3d16260ea45a4439d80122cfc5b48b5516820dae2df826f1cf63a841fd8ae2801317142e48b5506922da433885c300122c645748a75160d00265b48b550012188c1b582d70c4202d42b18573073a012c1d484e107d1197e0eb81f88c3f03cc06943e985ae3a1a1b5c5c50b920d243388b03161a19c457f8adb0662197c58580a307d205f41b585c10b7e2c1402280830c3e1bec3258e770935197e2e085bf089a39ca311cb6916aa17142e483490ce2002474d82d70c42188c32f85c10b7e1a4e043808b0945197e33885c50b920d2431185c70b8216fc0258eab0b8216fc221849a8c472bcc4d082d716422bc4198897880132da42df826f1cf60022310c5c3006200bc5a78a99101100265b4826f16aa17142e4834902fa19c4581836b0b7e3a84048808b012a0fec46d8af30eea26640178b090c42188c37e86eb0cbe1a4c00485370ce21dd427484f716a20e3c0254b519d1a0e245a8855116b13a361f283dd16a12d565b4826101663a3414447758b8a171c26185c3008a2c145aa8b5115ce0b5c25387749d1b17242e28e8c9bb3016c6ec4b498a8e2d225a0cb3d162615245a04b478066012a571cb47089a2b8a4bcc5c312f139de25281a89ce7176c4e94b6580b617242e18e73045529d616b8ea49333171c2e085bf0b8a170c56e8b210152113404c83f509862c6c25389cb13320c1453a4aa1812a3a4a54fc6250105238e08282ca91b717242e385c3048605ac54f82d71542238c22688db15e1238e2e085c311c52a862e085c315ba2a84590814b089a201a54fc5c115fe2a7c56d8b0b02960cc4226880c96132c2458d8aeb16ca028c73b4b0987ba020c05380a515b92bce2e285c70986170457f8adb16162c24198844d094e272a4d0c44d13422bca755c4c709353a1622184c696eb02ec1f98098943f10ec50f4b699d0a15dc2b5810505852b8e5a38ae30b8e17042e284c31d562d02579cb750b8e17142618b690b82170c16b89a11332129c5794eb584ca0a22748c331034921964338865060a21da581ce9116062bfa759c1451d093ac63438685066d3abe31c869084b7096c59e4e9b9d362c324d0c5c10b7e170c16b85db13410a0e14181a89d5b29f4538847f14b53aae2538a708d3b1bf434e4ea980b6097c04c43c380ba0f0a753c0ad013126ae2e083c780ba0f1a4d3c5bf0b86269c29389aa84b7094412d8af69d4b0cc44bc4ea18b7e3a82751c08b012e0a1a750c26f0a753a6e74d8b089d3f149c4d3812310b93a76041861f0df6185c0304e9b8a922bfa74cc08b05112d7e1fc853a96b7170c02d826b045e007c2e083f9078d189e3138082843f021c04982868013095416b8009043d2cde59b8b5b07ca2d7a74bc61f0105236e19882d711b52c0e748824f16050ede1aa83b69d2b0b5c1874e93812614ea374c6ff0dd2157a748c25504962c4a747c3e516a939760418e5d035139de1f380828763002c04183b10c0539c604b841e8d1b1bac3464e6183b2090a34bc67b0d2d18fe33c86c50c7d2b5e01b823715a307640fa4acf8c42020a350c2d701061a84092467180b619c2563c8b5066d2b16215847b08a12ad6131832c84a7024c129421184222ace32d86f495533934062816e915f0c1419946718b8622ba337c4270865198638282ad8dfe19c2141c62f0c9d094e0438288843b02dc144414195ae05045548115159d0506567814102362b5a0e7c261051105065678ac5028205dc55a82ad15a105060a08acd0b92171c06a8169159e0b343378a99157a2b1c02b821d15a2094c1588261156639dc0208e7115960dac3188255039e1982129cacf020a3a1210ec141159a17242e380d502d22b3c166866f15322af456380ad05560ab41318ac915660a0c02181cd1ce208cc3188acb06d61b6c129821c8cdf16fc2e188011022218c404828f060a19ba0a0c5c90b8e03540b48ac5159e0b340a085c31cc2200440888090662078c568820b05562b22730cacf059a050413b8e6112693a262c3847d1c65398606e89be957b015c056823b1cc122d63788680915f077c133822e911b08ec143465b8dc6196a309c6130d611afe40480dd1325168e2c385a28ccf1c1419fc6ff0d7d0ce613b83328283170c457888d0282224c2df88cb060a066c19a8e890cfd0506457833f02822b4419c8ace8283)) (q (ReplayFast.packedGroup 6 0x5dc1854f45852a3d0e17a82ea8d3f1a3434f4f4186ae0efa79fc59b0bd93cf622f8e4a9e770bdc6ed4f39889a04a279bc17b018603b279ac35f0afd3cce054804a9e6300ec27241bd837a169a797c0c51c953cb61fc835f07813c8e0d78f229d770bcc75d4f2b8412005c04c41538d7a054a794c5c305e6175a793c5990bd53c962c485a09c1317f47044f018aaa155c7804f2388ea130a77ec59b06323bf2768c1891da13c862df8b3d04e214da3b2c4cf0ec93a3e27184e1007e3a3a78fc2fd00e2090a3e6c36d06ea008239cc7cd0a121ce278ec5951e3717ec2db47658a2a1382396c76501ba1cb278cc05d00b211c42344ef18122021402e80571de13c5e0e2834c979f11dc1ea4bcb979e2f2c0a58b789e1311b47844f158dde38fc7454f138cda1be42d24f1180ae003402d801703f20912787c05700b6090a782c2fb00ae01647824f0d8bee14ea785c6ef1c7e3a02784c05d00b2123c2344f078a1a1682782c475037e05aa781c42708693c0621a82a31dff19b43594efd8bee17ba77dcb1904893be61218ef7811e02141444ef5801a005c0fc4ef3899a002a778c41f07a93bbe23e84509ddb06dc1a34eeb80ae016423a81b902d53ba630984349dcf023c0428286972305345c84ee584ce077c1044ee384c21b82770c03900ed07960f281e70afd3b7e2e785cb0b8a0a6c2bf81e71c1d3b762c685de9db702dc76cc18901313b5e05b818b8316026276ac25f050d1c0638086ec9da7184437a46678cce114231ec63d0c3a017a768c05b04d20262767c0cf1c953b3626f81f89d9700fc0104ec98bea17aa763c4d51d8b16742bf4ec387da13ac1c44ec1812e022c1048ebf8022012a145c0ad00ed0a16145808905093af671286809d770c4475cc29505d125a623b807102dd21f64b4850d10f93ade75b834c96bb0c045ae4eb794ea131a759ce831d5712ac752c6c50e153a7e35687069d3b17ec2eb453d87f614f274dc0af08390dfe16985b886f30de4009837e9d2f02bc03b4e9380720f34747c35706f53a3623e84aa88af120c22b4e87884a1aac2194e7b860a0b7273bc13502d939d62bc84e309c200fc1ac837a8ce719cc7128e8a9c3b387421a4e73837e0d1a736c30105d539ae355847f1cd31b2c2544e2189a60082229c47d08a5387635886f70b493866028805516aa109c71a86c09c27161c2d24e1188de37fe2c185d69bef134c26880209beb10d421980d506c605bc1ec819b07fa12ba6f8c2f50bad06f645a8334835f06f40d780989bdb03740aa4de786020cd26f2ce6f0c810b7e14782de9b9707641144b9d80a2013c0d0815296eb2b145ac86c096bb066c1a34b598de216925aac42708a92d4600781f4969f11bc23542bd857a06925a4c03900e92d161e183c706ae37ca5a0c6190d212cfe128825d17392cde020843b071a381c0764b298046010404e8b1f0da22c863028616963f053c02f430b849e0cc41854b198b0607e236bc0270dad2c4e23a816e961b00bc03a4b0b831a032c09e4b0988be1892583c08b011214ea262c443097f13142e684be960b02cc581c0351bc92bfe050802700c12bce09e8e6701a21192578c0330756012a577c44b09392ba61f984a08d43014c12a86a095c70d6c1bd4adb87e60e9c20f4ac1884e113a54cc0bb05111b9e1f0869a8327064c04c46cf80761b9c367433d867a175a53cc32d05ee29e2092c2d702fa049253cc2951c1d29d6131819716e926860cb89a0934f0d3c1c3464d834e0af602f86190c990ade15e82b70afd26861388dfe9333136c2bf42d9851e0b624bcc0b51be11dd600f81f88e0718bc46d46ff887603b237ec69b1cd91bee138853c8de7384c0fa46eb869e0e22373c01b01cd1b8e06181730c3618bc315435b86b60d642bf46db8be637b2164c6c509510b06160857105911b660098df48daf013c74e43b780aa0eda1c6c3e707191b562e18e108da305d43ba46cf807607d2092c051024907fe02181fe80c3013c030412780a2049a094c05102510e260228388876701541d94387808a0e1a1c5c04507150806021820081db010407640ef808203ba02fc04f00bd018e02780628d8f1bcc36b46b98de61ae2321c6ff0c8518a637586288d371bec74b46018df61802343c6fb0d351a1634386848cef1a1c33b466d8d0e19b232ec6870cb9192634386488d8b1b4436746bb8da21aea358c6d10d61191e36886468d4f1b8c36c46998dc61a622afc7030abd19ee33d86c68d1719ec35344cd8d8a1332328c6db0ca1180e37e86028c171bf4345455f8dce157a266c6d50999002e305800a8c07180c00546018c02002a46dc0c3008239d20b3c17302cd202602d8e208cf3016c70e46378b023862318c5811bed16f62c085bc877f01741df407780ae01da271c58309c50f0602e83c0878b01741e2422f80b608ba114c05b045108ae02d822a844f016c113422d80b608b22f8c5bf0be117b62df85ec85d7170c17545eb8b7e17aa2f7c5bf0bdd16d62c085b488cf170423344698b8211a2235c5c108d511962e0846480eb015c03a407380ae01ca270c58309c1139e2c184e689cb160c27245b78b0216da2ddc5810b7516e62c085b885e3170c17842ed8b860bb2174c5c305d1189602c8dca827f016409f413d80b204f20a1c059028518860198de687d302d459443b58bea) (q (ReplayFast.packedGroup 6 0x16c176505f85ee0a6c82ec021026240aa14dc29b053a008282dc05900ae05b2713c2ed05d6016c2b88e26a0b30c4c1a35005a00a0f5a82bc25f0451389e2fb83131c4e0bb476fc26b0bd9178e09a9045077a178c76f802090130ba4404857ea0ab17dc18985eea0a70d5c1e050518b06170c14d84d30afd413e23d8e691b912a960208aa4a09b144c2dd42c988fe0b247b041bb83760d22825c47f138541267a885dea04b0c4481250478126065c71350458b063cea821c12108a940be2cb829505ee40ba7eecfdd0549410609a903f852a0c8c175503d852a0c8c174503b8a2e0b442238630a073241c80787f4a06f217481b8f52a05f0ba433c902e9f1716647c550199d760c4480c503788fe210281ac357078940ce35c86c0a02b17cc80a50319d06296a800c47d200140be1688f9ea05b167426b857ea05315e42b79028a057383c1758269045140a610285009cdb0a5418f82e89c87390c0908e6ca04f16042e182950b2e15fa7decfbd045140961668f9ea04710ac480460f8c1e1682810c6cd0b45405e1399016a03f17541ec4e4788ee391a80ec15f04893ef62698fbc9e77170c79d501b8ac2159427e4fd1852a3aec1888597059e19e41614fa988fe1772768c4251fb9379e0cd8de69c43139c27183771c411aee36286bb0d62163c212847f1fa1019e17b846f077604d47d484670af215f436a82eb09ca0f340b58ed100ce06d40b550198cf23e7a80bc19b066d40562c985eaa027385c4ad4fa988e20bdc7d44f3586ba3cd274ec2f31d394046179829506220baa807c0dd1fbf3c047ef500d87e20f02805c3231edb166c2f744379eda10da763c5c3052a3b1a70cc0dd1c3137c62e18df0a013165428050078bba15042545005878e0fc41ec5003803a0f1a800c47f14b12d662c38b589fff0be474e4ffd8be63e8a7b2cf6509cd3fee12f822e9ff3006c00e822f012e0f1a7f4c093012a3fa27fbc269031e0cb2734c33f1cd10b7e09082de9feb0dc45654411882202627f9c5810bf2175a563cac70b493fc60d580989beb11dc37786f70d561b146fa4fef8bea3c9a7f6c5990a013fae0f381d909c53fa6117801f078d3f9e28585a09fcb0dc43b24fe3858a3f860c680cb027d3f7e2d28f7d8dde38fc3558f7c9fbb3bfc21a4fdb9b9238b67168e3c9fb302e420f4f5b9eb6169a7eac513099e3f52769c5131da53d4e2c68f529faf0c841624fd58b2a13f27e9c527149d3f46219843d072212a27e7c42716aa38b42194fcb9f962a1a7e6cebd066d3f2e23e8a7a9f9322d42d04e1d884a38727e3c01303f13f162b085d69f8706141a44fc18502091a74ec5811d39108621085a69f7f12bc2a783369f7b07642724eb388fe0c140d08eb29f77037471e4fb98d621bdc2d14e1d81ba38727dbc37109c938762c58e1c86e70dcc1ec4fb586ee07cc2724edd8a4e3b727d9c37707b13ec628285271ca9078e18281e29f5f097c14442678742047a0efc1df04ce08ba7d5c5010a353e8e2c985ee9efb10d47b6c55d05453d7e23f8e549d2b2bb42538b6a8c9b027432646a182fa1a8258fc0a3163d2cde0c18b3680c3095474a4025804a018279cc17f1e713b6e050805e96b7098c76d44578856115a1dbc3e5076d0e36022838c95b311c47d54ad583223df2569c0231ed92b2e23b8f5e8da301043684ac980a2015456a8ad300a62b2c3388ac916b62b642b9856b1f453eb62e085c3028600747338095078e063c0044f9d8bee3e7279ec1911e793e1627a8f848b6b17cc2da4f33805e3cca584c191161138be2f98e2e844f099c1134fab826a11a27d4c13508ce15f47074fa780a2014c16f4fa587f609ac04c4fa389de14043e5415582aa03743cf4fa196aa1e7a309c6131b993e7e14a82c29f3b0c6479f4f9b8036003c0fc4f998afa0b1a54dc03315353e5e2fa85ee972300ec0734b8b97162e446464a958b22162c2c78a949f2b141c2858a8c9f2728542938a109f23167426784fc9f1f02cc1444a0f9c1e08c436a489b9f1e283c286889a9f1f143c28588c09417283c2828a0a9e7b034479e4f8d805e0ea47994b0d81522c327c5c57f06b63e2626b80209cab161c72a85dc8cf3077c33c4537805a0e5c1b445358a6a025c29b4f87836e0bec2fb83469f0b15b42b285730af207847c1c26104113e0623b816e9ed7008c04e8f6a9eff055c03a4dd18bba37442d241ff8cae07fa7bec461027d3dee0ba80a301e13de60fa84e4857b027415e4f778b0638227bac4310afd2e2e0a7814917153dce19b84af0d8a1a0a37fc1830dfd3dc60c1862a82c305842eb4f6f8c32017a7b6c14f013a017a7b5c14f0c9903be70280ee867b0cf454c4ed3899e138233dced30aa5122e245867b0c690d063428332867b0d0419e4f6985ee04fa720c5a11c820a8a380c7010b4516d62c985b49e2704d414a82ea83ab3c4c74541d383aa074c2af40038d2a2c047028b2b000603b27b3c4cf09c53d9629185211ec7133c2724f618b0e17727afc07107b13d761828e429eb71bbc71f82a09e2b3c542d346378b2618da7a6c2f71e993d662128e3a9e37165c1678f1a9eaf09dc19b4f55859217827a9c5270bb90b26164870a9ea30ccc7a7c6850e1925a617e89689e9b11c409a81689e9711c42eb4f499dfe3a2a7a3c4cf09fd1b2625486b50d913bee2e98efa8617) (ReplayFast.packedGroup 6 0x42b274dc3cb1d352ade8458e12830b08840334163830a016405c8ab682c3058c0b0433b83120cea87bc3e506aa0e1a590cb210da143b6876867ea1eb111c36d4ed19da23a2a0eac58b03a943ce7a790a2a1e3029c19b50ef85ee0baa876c2ad21d52b160918ac4a1d70a3c16d50e9884a10f2873c57b0ada0b1a2afc28f0abd3ba677485a0a1173a1c3774b1f80462c7a82cc5f720b1027e038908a804b027c0124fa38be63e8a532c47114c939962e18e64a1b7165c2fc82d121b5182602086088007010400150e582ea42aa7e6cfcd1d15438e140827f0131434e2fa846d21a5389e18983490502389a7d1c5930bd609c47d150e18662363a86fc5990a6617b286ec0dd1d15436e22285b8a1b300f41bd413f8bda09ac76f82ed019e04fa86bc3bb08c943561a28ed784ca3b5a18ec31d06360262869c48f0985416617990589d7b3af485150d1834212aa867c247048a09fc1174fc180ca3f02866c05700ba0f5a865c05900ba11aa864c0f3058d41b617b805900b602340478a7920d9431e0548076a18b139c27184d106f524a61828928a18715ec2b682c4857b008c0bb82bca18313ec2bf50bf85f606fc58950bd89a607c42714feb9fd608ba85ac0210262418a54ac1310c3f038c30f4937952a24da4c5c28f2169254e4a98e81131542ee02c805b1c1d42e62e7816ea15b017485650b7832e0baa85ac30505b529960998a64a167097c1154aa98bae2aa40b550b1894211a276dc0271db540960ec822c83b715ec0ed9024a15f063c7254b5180362d4254ec16b02de016473280c5153a00f400490ad86ae00821e2c3c509a20d5c27250ab817e03b2854c269045d399600f801b0b82392c7328095214f26ac00450a586ba0efa334c669054118fe136820880c30304092863f00c104ae0958169030e034a851c305066936661de83d099fb33f46cc83311ab5422623890889acf359c850cd810bb63612844c42f02664224762846aa11311c48448467078204cc701509f825e119a84ec0f50331426e2b784fea133167484a857ea12f0b1c066857e865b0224043832ca12b0a5c14c8020a12709bc1044dd38b0e374a6e8c5871ba115562aa8432a12304cc2354661860a178433082dc93a711ec4e9508f82260592846c071179d3fc60dc84be93af359c6a0833119b527464e8847d13ad031e06380c90afd06d60da8ff0a11711dc1eb508988e21192843c2d105853c2e78585a2a10b0c1476e4a65885e119a49bc58914c9220e49b82771105420e21683c0a0e309942f643b9877237ea5a2c3d507732d141dc8e009f7b35046bc85491b0939f625e84c7092606ba711c3f920e12b662c78e7d0bb9123617b813505d60c7c190848c8ccf163c241842b0cce17721bfc5f9088a0dfa246c2f71f7a019c09a8e2301320eec2468ad8864f0bdc193812d05d53a162078e84a047109c8114edf864a3b7c174440b8826102c04c4f8989aa3e22840c4271c87120c7214e7d9cfa10fa83fc55d08a141f62138e438dde1bb419f8dcf1c8611425acce8316b21c1a83dc135202106ee0dd8098a06710ac8198450a0f30c0483bc58f0856120c33385e0a0eb17cc7d1906b093941ce0368f80a0e3017404c506f824205a2755ceab0bc1412e23e904a80cf019c48e4ebd9d7a0a8a835c5f31c5e0fec7d1505f81f604040b45033a06610fa82bc3f70939411e1fc8f35078d10462048410a08b035421c504188f612aa812c4e1007e07d2404c5c3101116d622385b49fa30bdc82045b58a3216d26e9cdd30b492dd62c58b749f670fec24e4e6b87ee0f0a438ce6b1c2d16f622382d30b79089623f8f5280cf019c7e882248dcb1b14372422580ce3ecc11245e584ee21c2112d0250bca04d417b8295044940be3e684e0a0570b442dd45e5a04a179448d45e785560ba22f2c8ff05ee0a541128121053a3ef44838927122e179c36085e50d5a13841b1866ea04b23fc0338285208a16b42d788f310ea09dc6a04fb3864640ba7c5c01f20d53cc616885b69ddf022c2504e278626389a762c3f7078137f60ec9056969f180434483688d9b1b342d246d58022007c1bd4225844a1b5427146798b06133c762406780ce23fa2f3c4271ddd179626984d120bd178e23b806d1f650a7623b801300da0ddc80242258af6134c8154067a08a11dc17b8225026a019c2f285e705d60bb42be857b053a016c23585e300da0ddc798816c8bcb0bdc112813500ce37f423b84a101220eec1fd85e5169e0dbc1b883770ade15e42be842f0042383c33c8feb0a0214826fec08d208d17961f9829b87760f42033c06715b1089682284770b06170c112836f06e20ddc812906f1bfa3bc414d905f0bca006c7f58f8b0a4141be17b847720b64094112837706de417c2cd906a8bcb0bdc14d905f05d21794835506d80b2418a835c01b08624142834c29b05d14096834822506e20ddc1b782f7052a3aec7de8679204a167482f85211fd541a62ff90449f7b016400b902a9ef339441ea42259f7a3de4822847705ee4014834805700da15c42f2822505d141a623b900520d2015c036905120bd3ef67bc90450bfe11dc802805700da3aec112cfbd044a417a834c2f70af215f421884e502621b527bcc01f002613447bc4e69958a11ec734506787ee0fe480a50658a16250a831c2eb05da016c14d506180b2)))) (q (q (ReplayFast.packedGroup 6 0x3f944b345df86920be446b4585929e46743b08585126a071416684c30bbe39cc0a08b8e8bbf0c5c18a840a8b0b16144b8919d0b1e436c4b78fc90dda373c37c868511ae177c182892d1be2160c4b345df8b0a25c42ef91998a860cca7e4c58512e2163c4a7919d233212f42078fc8a333110c7e4cfe712853c9e71e895a8b0b46742c28f27088a25ba7b6c50d11013c9e77e859b126a17bc2f5830104e20cac4ad87611b9a1be434283350336130c205894e9bcf41942a98b8f233224d22c2c5851dfa24d25c7c9671eee235a2c2cf6d233a12f42608b8f0ec2467c2c2901512dd16163b0919d171e130425e919f0bd616147938de722c63f228cfc3f51db1379e8ce8de709814676239894ea33710944ad519984ee22020a0c8010b8617047d68141125a048c4af519786523cfa1dcc069077146562898f1a8873037421c415181ba05428c9c5271525464623783bd06de0f5a8c7c3f5083d27060bc81770e01204e4e080dd10251c2601e837c89e7149c76e870909e5463616282c704da4562758c2771d61462e13b8d449daf3b5c2f7518986263b5c82a4127808a049a8c3c95b126a24b48c2c3051d05460e1d08378a3030e9420b4481884a162c77443ff87fe1204810507f8b32124c29885ea9daf17dc1a383451dae17b216dc2ad067e41fc16d4143827a050c0c88464a2ff006c00f86d51c420df22aac5550b4945f62fe8f28a2f716642f74f95807600dc0b64a8b810a02340e44a0b89c21344802463d9f962a2a306cf9514151246248909e824f3b0c1f6860c804f009c04e814b0c7a049a8bcc2e51e7908462868f0704ee08428bbc4470b2e16ea7ebc0f5052a3f5a559c50d1e0e2acc10a51758b9a0f628b9c2fd02d145c61ec83d506ae0f1a8b7c58b14b53da67b482e8831701741fb818aa2db103c6f9516b85e60d1a8b4c5270ccd415e0c89056a2cf0a5476751658ade15f41624e738bfa0bec73951638a0a25b28b0c0dd1e9210e2721c42b1c850d0637c82770681457e0718968a2bb065c250515b815e01ca8abc57b0ada0b0a76cc2711db142e60519156943f0bec1a4444d889a287a76ac5cd21713a5e1e58e9700264032373c0a50dcd02b65bc80ad04663b52770c3cd1dc137ae0eb8eca8d0f12d46f543b38d0e0eca8acc1e10411455e1288b2a8dd70f7c1c886ea9caf02ec72b50f787e612d424e50c1878e0f0423784669c0f08bc7a1822881db03b470390f6a05b13e48605029852e40a48164e5784ca395a89fd13f0dfd455613285388007000c1c351538d16101a8a8cb2b0d1a0da28a7c391134d45360f2822e871710ec1c5514b83024472766c1d71d9914de15c857f06b60334218438986aa0e221a8c3510a6d03be0778694a23b014c12a8b2a9d970d6c7654b7b87ee44725bccb7b023a2de2884c3c92211452633990eaa28f0bf4032816e9797195c5e5509f88e2427a8a2c47707a13b0e1a78ec2a287160c32f5141817e1822815c0532055039e01e80e681e303c4001913f800e0e1a0d9c1b3098144f6067813c9e63165c798513b85a20b02381c7030c3544e60599137806a012a747c3971b51391674783789717004400f837c8e73068472247378e72143439b42ed80ba016c02c82ed05e217542be846a970f2e2c5c3513588ea0ed2899c4791df942c6048808d00ba0164858502b84aa182275ec28f1d791f1e21584508e731f1c39c850320553bc67788371219944c614a90ba85df016c02c829505dd1f1e3e385031f221f4c048808f0a76140c897c2d10c6d44b6236846aa057165c042800d0096111c815512b8296069a894c0911e7302342504eaf80b6016417a82ec871b0e347578f38a24f0a24120480f90263b7440741bb85fa06ea1dac5bf0769449617a9125044641a2892c0210276418a891c245015a01d2149c2e70afd035e14980d70545448651f80dd1085447e08182c48eeb00fc3ba837ca21f160c2c085228fe3053c3f850d58b0600cc0fc81d903ee174c7998621048506ee87181baa0b70f2c057910e8f4b06fc2604201849a0802396c0d50ba2174c2c0905b0e5a1e92835c1c3098d4166189906b1ffa38bc17985f720b120261738b091011416686a9058a23b0d7422e83c6a237031c01050b78afe0ad42804ed787f63b5a63ec191216d05fe0bd817f18f9446614882a2a227007c00b801105ee41a253ad01514ea38ba7b0c47d1ec1386e2c5847b1c35431e2ea82428d3f0d441d9869f06d12a3601790c69183429c1ab80088caf444c4608a8c804b195c30c8024a22f03140648466a22b174c2e88168a227053c5464ca380a60144651462782ee02943134c838a6a14e41fd85ee97af09ac1174b8f897a02e42604b8796f62f340a58bd6951b2e3c0a48b869183053464148bd917a2a3446048bd8a1a141445e4a8d8a122a32331c6510cc5444617d816aa21f0fc420d4e5d849e397260dc177183544361aa83e50711442e0438095083544261f89052a20f0aec1588342970b014c0288b84850705d4141862aa20b00cc27081f8a20702d41d4841f1e66105c1f883d6a20317e426350ff899e144c27141cf8166073a7a8cedd04ee3d427c2cf851dc6139287ec46d091e119a7dcc5970b6d3b162128fb908690d7e2bc846708d60d7c76241b1836243ee18b83428e131a9c38450f9859a06dc1a1508b807e) (q (ReplayFast.packedGroup 6 0x425a313c2f9219d177e007908880c305f403045bd8b922a722d7c00d20d915662378d988a9f161c49b452b88e63a12294c9f5140611fc4fe448b891642aa055c0ab1691113e0558f7e8853118482b41dd80760772210c09d22550f6e10482490c110eb61c98ec2853715bc7cc427588e6103c1b883d0833b0fa46bc40d98952113c1fe83af2289001e4b3800703360362003c19d000d03664b3895511ae466c1d6896f01b225944aa83db0536169c37786ab126a067400381a1100210d406a8969129d06761ed83ad084225ba003c00712da03644b284af0806253c7f28942800f0a6c49a80d912ca153c214819d04ea068c003427581b2259414d8935075a25bc1ed854f129e06844008f250dea184413a852b0aa6259c1fe840311ae3fd44a1442981b2259414d8935075a25bc4aa83db0a9e253c0d088011e4a1bdc36286f50d4e162420085290952235c1f582fd00e213c42ac8df4800f1d743af8b2b0d1a18a41d6896f07b603644b2829b126a255479286f70d8a16bc0038943080612bc4a788d70342200417e807112b603862128df4800f0eb44b783db01b2259414d893512aa16241c7854f034216f41b480070852038477445bd875a25bc4aa83db1e4a1bbc355802b1e4d16be1d6896f07b6255479286ef0d56404a2a7c0d912ca0a6c49a83ad12de0f6c79286f70d8a12bc2c4854f158d141e0d08f7287b7468c1d6c3db0be625c44b383ad12861464313896d0a6a220429385090b5e36221d6c5f312e20a6c49a80d912ca16f44b685350a0e149c2c6895b08fe0eb433d8dc68b5f16c42d78dc48b7b03644b284030be625c4769836310e10f6e1ed894e8b6b11fc7aa43db92ce0f6c2c085b51bc2235a2dac29b126a03644b285bf0ad617044b882d112be16dc23e867a87b7259c14d893501b2259440081a11e621464440894304ee100c7b9429b81b225944ad829b12e211fc1ed896f129e3f2472a85638a8240821edc95b053625c434c85bd12850a6e4a7829b12de16043b08967168a11dc237880112be0f6c2b1892c87b7256c06c8965053625bc0918e69080616d44a1431b8c9e18bc368429b9f3a256c06c89650536250c8328403129e259c70d858311ae257c2378e0a8537256c2c5831b156e0f6c298896d22c63c9437786ab067e25542128ee91c2e00ac4a7838f12b603644b289670d3e0a6c6e4895e86370c6c132894f01b225942fb895b0bbe11e423d85ef12be15842378b459c16235a2efc0d912ca256c2c58e790336177a55bc6270a7127062fb82f31c4d22be2fb8ed690e32554438895a8dbb07645eb440988fa3d5214dc46f1fca0dc429c84090535189e4b38fe5129d14be2a483368a5b145c78e43ad92b625c41d6896f01b225946e686f70d8a12a406c89651b9a1bb435a8dd10a5e149c2968b590eba1d7c4aa8425156e39e421e86270d171a5c37543ad8d16250c1d689350b7b16f428c8966875b1a2c4a1895b12e222bc382870b0d561b1436e83fd075922be4b880d912ca089481d896c875b111c4aa8e1706c60eb433d89668dbb036425489648d1703644ad896512e2100c719896f0d321b74345870a8dbb24d44b880d912ca0894741918712da0c042ca82d11f3e3f5c10384a11102022c1f98277051234fa34cc0d912ca0b4c34c870b044a25b478e851312cd1a6606c89650d171aec4aa467b81b2259428185190a2622044a1896d04ee100c7a985270dba154a2c2c20503d1158e167905881b3036486d896e897706e423a8445220112e62c78305115e3d3c2f043998bfa11d417d8eb71ce50e0623983b48283166c81f829506463f8a06cc8d701b205044b8848f12be256c215858b0bea16fc23c8f6d0b421bbc19f845112ce253c2c184731be237844968123100105067b6814083a711d4714414181b211e4380830103a624b418289350bfa05040df8a1f05f606fc23a80d9171e235c4a785c104fe01c45a2856302d505060a08b8e83a7036423c8e550a4e25b438083010b46170c14a81d312ce235c33c8b091e85074e14a82f705d604d40e9895e86cf109c7818451067b035483741d39c86256a06cc94f01b2152c2a7854107fa235c4b385850bea25c42fc896f0b0e17f449a85cf0b9a1714252875d0ebe1d844408f071baa395437c8301060a0c1c1f08685125a0cdc14a819b014a189c7a182e9097e1a2c1118407071e074c26786791f6a0344010835906ba0f420e9c54b0a8214d4290811d1b1103664b385850bea25c42fc896f0b0e17f449a80d91fca25b48b18527110209dc33d8f0681b3235c2c285f512e217e44b78587128641944aa80d91fce200437786f50df21aac308868503a612e425d8acb12d20d8c82240d98b0a17e44b79065128617d44b885871fce1bd437c86110d0a03640e9c5850bea25c42fc896f0b0e17f449a85cf0b9a172c2e2888104ee2b1c2a988af0666066c292892d0602176c25f90a1052a33f4174825f067903664a185850bf225bc2fa89710b0e3f9c37786ab20ca17f449a84b90976256c2128e171d8a0d9c1b280d9233a27040cf89430bf225bc2fa89710b0e3f9c37a86110d32196c37690650b9a17143ae875f07320e046f3852f0a860ec40e982171101467667c8cef0876041c6154b8fa33a2e3a8d1cf6d12dd46861b187648f4b11d43d245858b0a256a7e4d06522c6) (ReplayFast.packedGroup 6 0x47c76c85310676354c6a68b371ab1033e1b583570066075c72883a10746018c39b831b0cbe0db484a81f509f2450c13982430ce2032410381d7019e381a1c4cc3f1a76329469e838d1a850cee507833a86d70e8c2a5806286af0e8c031854b0066075c8a1865f0746018c39b831b09f217241338e51074201242ce836d212a173c2ea81f505fa0be45ad835702fb0aac0be8c0c82ff099c0bf4357858a047c4d084bd0312072218dc1d71f2207e2159c5510a8a357a133c3a300c61cdc0eb803304cd09b6262912d0945099e0fc80f30f9905fe1d08e5118e505f604083a11ca205fc67b408180f601241d08e51033630646cb8c73197a05240be8bbd0102355c19880a304730c6c0d2417d829202740a6c0230e06017a067c2ab1af101ee0eb80630e6e00cc0fc87cd019e034426e814d00f60e84728914302fa05fe08b8d7882fb2bac08f82b30afd05360cd807b00c61cdc1d08033029a0c040b8d14303ae07e408f84dd06e224cc3e682b301a215fc2e09035001105360cd807b074239446cb80cb8556099a03dc0630e6e075c01980ca80c7394403d8063029a31d2065c0cb1c4d053672882b11af9020611d836a80c700cc0eb81f906ae09bc0eb909309f213a427d823904da0e3c031807b01020f7c019914306da0dc40b8805b0ce224cc6ea80c90a6e2f246388c4b18420e2405386910c3205345bf823715190536011814d00bd05c61b681d706ae424c274823904da0e3c031807b01020f7c0b8805900ae0244750817d179231c46258c2116fe0e240538023029a3dbc348417d806600540eb909309d2450c15882b9205a10c42258d7707be0e24348869d076d05c61b6835703ae424c27c823904da01ec0408033228624cc3e6817105760334004909882e30db484984f909d209bc1ef8045071e2b0c6388c4b1876375406480550712029c1258c2116022cac0b8817f02fa0fec25185e918c50d5e11c807b0066075c70d8209011e07e43e680f31896152463f426d84da0d5c0eb80331c36082404b81f906e20f02136c3570066075c856805d22860fe475090951b8e0dc432f414b82960fe44d54239874201ec11c8cff01fe31e211cc0631dc6386c0cd803303ae07e41b680b306d608e41308f8f059a099c15d80f3068e380c786408198d60ac46b9407b874239446de83a103ae00cc03d8f831dca082431f9093011e07e43e680bd010236cc6a88d2d1b220f8c053818b830240aa040c0810c5606046cd408187be18bc0208d5d1a6a366c053914a80f702041d0838f09d2081c13683bf0c6a1a5c03d838b19fe3704058818a877f386c27c83a10066450c0eb88db03f22dbc0648cbe84db0e846d7414b80ba0fe41df89331ba903261b680590f9a034484c408180c60e841c780332286032404086711dca386c27c8c130da218d434b8daf09d2016c03d838b06ae42645bd8dc081030e3c1d080c902961b8470d84e9014a05d40cd80e900c600cc32f836d06e2047c1558c13017e1b4431a869704da02041fc85c1077d09b603d8d2d1b22369c1ee902a80f70f7c03d414b874203240528175033603a40318033012e09b44608c13010202fc6dc8daf1a6a366c1f2902a819339441d08dbc8103075c8568299228607e408f84dd06e20acc2bf842f2069018e7288063022235f2031c0631c5238cc1d08daf017a05d405280c5053200cc0eb83df01022dbc06440819dca328c1ed406383ae422c71983a11ca20e3c0198e2700b2023c37084e900c636b46db83e50295018e031804d00b204447198e29074202947218d7280c7023c37084e900ae01647198e2907420e3c0408063029701ec34a8e0511b632fa03dc3891b71018e03d8bb9196a052c37180629c8705d41ef8609018632fa064c0c90cf207e2719c0f90222315a714c10b074233fa713c7cd03f1386e7c8865e9beb00cc0fc465f8066197a642c2f51d7130a654c8097156d02e62fa8f97098202e425e4b919722039c2724c1b806e07e2245c43b091509f6198827c983330640bd81750302321260ccc1902e605f46144c19983630626f3cf6905e137560108209085e19e26e3c3f921263d04217902c9b3310bc0694aff96822bfa5c7c05b1f492e160438095083d27ee23e847b13f52d6e018911a96b336fc2a38d56968b05940b78471215d2b1e029824b16552ade05d841e953b464c54b4a7f8b36123c7cb4a038652437a4b3c12112cd27f603485d522e127860c88e6693a311e44e885ef13c127d6728910292e302c45a3496f8a2a3d9a4b6cd091a82082c68c4967a1da0cd245ac335116a168a4b2c2091dca09841204963994e0b5c6914663a2ca09b414d427d82ee028c13e86630351257e7a48f0292b7068485149558af64632499c57b053240ba3ffc9630ffe068449946bf8d7e001a12ac25904aa342a4a7cf2d08c9250e0a490a2854b3bfc15249378ae215a42bb857d2299050e0a1846a926b3f2c53f442182e6108205cc0b9233d0e2e1f5838a925b163c7d445df8036177a440c2fb1f8121c62bc909a8b7b170c2de47a58bfa1e92400c2d122ed1d861ef914e8677098c19d475f87e23a6a0d8c2cd036116be00c85ae8a9f167c2a7475d8bea41fa353c04f17091a660c68e5e8d1b393406285c91f5a171c02c801d214e2d6c0b782631d4d04fe192813e8cf70bdc85a46298532))) (q (ReplayFast.packedGroup 6 0x1840eb80cb0c7e06a20f1c50d2315062e6a78d5b1aaa113465341578226018e0a580e900c2075c15982090c7e02240318af1023a06a2031c14b03ae0184159863f2126018c6ce8181071e424c6d88da506763052031c15703ae0acc7c1863f00c608240a585d90492062c6a78d8f030218ac319834b061a0cc46b8811719e1062e05f8c0682af075c1598f831dca18fc84980631e7e00cc10480890296166c0fa85cf048601842fa85f1031607e404b8093011e020409281e311b6055c0c0862b017a02fc6fb8021179a11841b0415797fa32bc3688ce702ae07220f1c06103ae0acc31f838f0c5a182c0f18d8b17fa0d3c015836883c718d434b8633069618b434e862f00c2052c0eb82b31f063b94104863f0066018c2ec90930b3617c40478093012e0204092844b07da09240c0830d061e078c1d6821312c60edc2308d548427052c0c082b300c6166c2df803303ae07e431f8ee501d201040308331042606a4693819d014e4472109c0332286045c154899919fd078e6a583311ad2045c674417d85ea0ba2031c18b03ae0acc8498ee5006608240fc80970126023c31f8f83029603a403081eb02fa018c40081a9022e0aa488285791bee02f4069812103c6357c6ce8d371b6234040c0805301460cc41ed828307d612942508dc283c707f40f1417d8316075c1598f83029601841c783a902fa424c31f8ee51b7e357c6ce8c151a6e36c41ef80a7030202fc02983da82fb18fc772817d04260fb40c08357181a355c69980bf00a60f6c13d827911250d5e2a48bed1a960cee05f802b069e18ac185c62d0c160da2109cd970a9235220bec17d1b51062e0eb82b321263b94019820903f2025c049863f1f06052c074806103d607f41668f9d068606a408c81c50a060ea428c84a103162a742a785a10dea196c10985491b52365c6dd85db087629a2109cd4f1a92356c10985db087622c20c5cdbf1abe367460a8d371b86029c05f83e1031505c61a78170857f2e8c6688b2917d90ace0eb803316e6032a10ac215087636ec6e1827d8a92356a10acda91b6205f62a48d4e829701840eb814b02fa03240eb8033041203cc0fc808f1bee44120bec14b02fa20040eb863f1f0601840f581fd0352045c166811d042a09f46168c630662312a13ec061029605f40eb8f830c7e06a408e909318f6151c6244215842a276c448850d18f1085644989dd0b122aca0f1ca9d0a9e078c55985271195078e5598891111621fc0f188c68353430c882417d8296032a0b8c04507da2c420a5c2b30296012457883a903ae424c7c1833a8297052c0eb82b30412025c049808f212618fc7c1804915e2140c019914301fe0ac415f82b9220e03cc0fc8df70a3205fc04085f113ae05c42a785a10dda373c35a81a902fa109421589bc835327244e289c30a4e3d820bec43f2096274a0b8c4a50be217fc54e89d11b85052e0eb82b30412025c049808f212618fc7c1804915e20ea4019914303f2136c0a580ff05620afc15c910702fe020426289d713a90206040849c82970acc01981d702e207e428c82090492424c31f8f8300922bc41d4850303d607f40be819b023e0b34624814b18c2028c0bb827d0352085432986590cba0d2c71f86f906160c3474085a31105052e198814b18bd05f615981d721263e0c1d4817d022e30ac6128549185d05f6629817d187d05c60eb82b304120924849863f1dca3e0c1d4810b01f204446288c27008a0d5c0b88c77188e30e462f83ed0146014c0bb8e5c86af313c1988c3e82e30f7c0228171014a05dc0d486530c960d2c34d830d00a61f2c2938c3c867731cc63d854918910ace019808284cf077c121417f8b8205fa0d2c5f521bd05fe2bf8125885e04920bec54918b105c6620814b8a923192092c42d0041033e6c285491a81032e03081d7019300cc0fc84cf2209020e0eb8b7280f72ca45f4406383ae18fc7728033190a07d2030c1d70746018c0308e5121263e0c1d0807b16b1020625185f50bd901ee1d082b280c3099c02483a300c61cdc1d0838f03ae00cc103831b0cbe0db41b887cd212a052c0fa80c9047608dc58680e300f6018422780cb02e101860718147017a00cc39b831b040e167427480cf058a045c60c80830bb2049404080a500c218ac317864f034a43846a7406198b630d460e80611789049660c804507be04940be8b01221a307c5e38c5d00c230da0bec64f067602940d28c4906623182092c62b0c6a1a5c8868d311b2a32ec0308c0a81073064731808302fe18ec327817d198e339c0928c8c8677309461180a7158d05fe580862f221a18ac6374083983202040be864f0c9618bc3158c5b186a3074041812482fb02940d384a719fa0692040c551199d01ee0eb83a300c61cdc32f87cd06e2032458680e300660e840248267063607d411b820700f60204067c2ab023e3b640c481b70a6229e2040c1d70746018c39b865f0f9a00cc1b6909506e2032458680e304ce01ec0bf81471ca2167418d81f5046e02f4103814b09d20e3c1628117183218ac31686350c721a5c067910d19de020460240cf9972364c0928d2e81930e8c13383a11ca20dac064811102f90326067836b06ae075c1d180630e6e197c3e680bd00660c6c103836d06e2052c84a84f90b3a13a41338049074239448a182c513422cbc0648b5b02fe) (q (ReplayFast.packedGroup 6 0x31e467f8bc11652304a030c1d700063ccc019804b016a0224370800509ee03248a180850b3a13e40458ea1008225c4030806319b2314c5948baa80c725c40318cdf072a335a031cf3300c60e5462b8b29175d018e6288b2917510186001803300960224370800509ee01ec030811300c62fe2030c0330006012c04486e1000a13dc0308d8280f700cc02580b517ee044c6bc4063872a2fd2030c3951ae1010615c817f0a6d001603080050222044c6b8400580c2000c7998005176e04745d4400580f6018403180050066000c02580890dc202140eb831b09ea167404d89712286013c0208bd319ea2b9c05f83e30c1205ec0c081831912338c0618cf2808301ec0308063008200cc001804b01121b8418d8ecd000a026c0ba8b2918122ffc1f186d680f7018403180330006012c05a89711e662ed46d48cef02262ca4602406180c600cc0018f3300960224370831b1d9a02d44b8807b0102018408e8cf7177a2ca460640618066000c02580890dc20c6c7998971016a0014766806300f602045d5806115d600cc001804b01121b8404281d70636450c4b8809b016a167427a80051d9a018c03d8081009e01845ea8cfb017e0fb4304817b030604a464580c319f10186027800312e200cc02580b501363ccc04183ed00c1020e0ba8609017e2fda040c1110226067203dc063000a00cc001804b01121b84274809b0c4225c4799807b0102020c37586951c0a02f40888113175902f65bc86d10a922e4a041c08100063ccc5d8811d174d02060eb8003006625c4025809b01121b84274800500c60f7c042831b09ea16748a1804f0102020c089811d017a2b945e880bf0c1205ec0c08183190e338467580c3856a42dc8bc817f1e7a1a4c170903c817b0f7c0ba8609017e2fca041c3df19d205d430480bf180204446b4407b80f6044c6af8cd11746352c0ba804f00ff0e440b8407b80f62de45c68b9f017a1b4203dc3df009e02046668be702ea4502031c0330006012c04486e103ae0c6c27480b50c4225c4799806300f601fc6128b7d188e312408981f91786137c0a78c431db62d04375407f8066000c02580890dc2075c18d806300f613a405a8f3303f2137c03f8c7717020204633407f8066000c02580890dc20c6c03f811d00f602d42a48c5280ff01ec0198003009602d463d854918e501ee00186210562041c6a08d850a920672031c06318d204746284063800618844b88f33057603e4158810713ae301c5db8d8f19e2053c15e4005800618844b88f33000a01ec03182bb020e363c1278d4e80f701ec1288bbb1b6233d45948113181101ee6a78ccf1742044c03d406398da09446224005953601fc01980030096022437081d7063613a405a89711e66018c00280610106340408981f917b2137c05f8ced017a18aa041c0031e6625c4019804b016a075c03080890dc213a4041811102263612041c1f909be020c59486d1176602f6345863481072de4601808195fe1baa030cdbf19f62efc0898b29181d001612880630066000c02580890dc202140eb831b00c208d433884f50b3a02d404580870c4225c4799914301020ad485b817f000a0afc5ad808306b2099c1e9832305ca128c0c540058066000c025808503ae0224370831b00c219c427a859d228642dc15a817f0556094403180e9046a13a405a808b010e18844b88f33022607e426f851308922c4c6f98625214a099c16a83230946001405f8388800b2fac5f38bef07220012040c25104ba2cfc6658d491652044c5f24063800601fc310806304ba094404082bb020e3522040c0330006012c04486e103ae0c6c31089711e6631246128b7d022607e45e185130046053c22484a50c99018e001862100c631341588d4680c7093c0318107023a3162031cc7b05763672030c0030c4225c4799808100c2018c15881071b090206040825704a233145cb8d231652044c5ee40818102092c69b8b9b1992044c5948be08103357c5d28cd302262ca45f84063800618840308c3d04963132030c0030c42097412b825118660aec69040038066075c065800304922dcc3704005830610ec077838a8007032c0eb803300062dcc7724003819600cc0eb8b730196052c03081830752018c088815702160e3c0eb80331f060824849808f000a030c1f080810876000c05381a8810302f40538080817b0f840c180bd01da32da061cd7f1a7e35bc1f781830876000c0518cf6800b030c0ad8159048607d2001c0f1000a000a094c17503023392076c549194d030e06286d9004102f60288aa4810701742bf835d16b5018603080cb00c604440ab803303ae020c8498d8480c3032c01981d716e60182040c0a5199d018601981d7029603a4065863f00c60444861810b1f06055c1048663012e024c0478ee50a4a0ea40309143017a16fc2cd85f116b602041b0844b08c2084c0748c19018502f60ab80630222052c07480cb03ae082433180970126023c31f8ee51f060ea40858061006602f407684bf0946112c2308c190426030e69f8cbd0082014406188db0c5a18bc31c8129042a0fb485c8cf6842b34ac16b8d8c842718fc0748c1907c61524653805101860f6c0d4c0a519a103b6250827d1af502f608880e92186042c292838f06c2008405e80c5183209b4250821504fa36ac0768db48197018c088814b01d2) (ReplayFast.packedGroup 6 0xf0413c801d027922b61918a7e9133166c0c5419d892a1d740d2840b033a0262449c133004122464c589431d15223e3fa80dd120d222e02d80571df1222679982469107132427242359e0619bc06a823490ff016c02b824490fb0dc4555916c9043167c29048099e662c141234803891e3fba3f2c36f0ab11f8607c80b704291f6e2908d828f4b09147fd82468e6b2b2c856908c84cf024c133469d9e121a7209bc015026d197600b873483a717f40e9421388e2084a2efc01d0bbd16f62e385bc892b17d424a42e389a21972064c2e3019105160b98acd02ea051455c413f812604fa39ac01122fd1b9e0bc86e68e673abc89247039ad635cc1c88d7c807b004c037803d20091bae20f83d28dc706fc23a90bf018a444211ac36304691b5e2e7823e8d3b123c3ae85f51fde14cc791428b84760a2a0f4c22303d1078e2cc81e2826f0bd400e800f20d2418c110813701311a6e17e869a8ce311b4338469b81f2091c03590c48ce315b433846958b060e02349c10f022a0d1a348ce010bd51a2e8b382ca8ce315e4247894f0315197e17e8dfe8cbb0dbc27042619dca098232cce1710dd08f62c18371070208f48b641c7a1c6071c17c8348819b033416246538542001a01dc037007605ba326c2f903a106ce0d984930171192e2cd83330bda09bc165433b81e6038c19d463b88ea17f470f4505824a1192014c50d00521414462463381122d22130c20904c208fa20ec089012e1072014c029099e1674281860909c5188e6fb84e08c27134c10491568c170b3418b80f581ea0b02304c0031e8d16263ed900f113114fe2bd853e83b715ec0ed453f8ada14fa2aac7370a06152e273836f1c41076e0ed84e28a7f0b1c162809b0c7d07260458095039112562cd832b092a17ba29bc46d0bad144677286e1047d143e8b291588a1706b41a344fb810e3bba27ac03902dd13767438704897f238c161411b8236040c163446b8942064423544bd900606844bf444f847e306c121444d8a22230a21cc00f00d62d12217c0e521290fb60cb809887b73bf41fd8f9c877f0fec132809886370a541888fe3202105c616681708387070c76c41b3888617d40d9840d0635078e23681e2875b0c448b540298a1a22b4014850d077e167c4548e1d10f9052e14c90c88053167c01488bc817317d405c40298052167c39b850d1136052c461827b834a09ea0a5c14b0052167c44d81a9859a110c1b4414b8a1a22b4447850d115214341d68dcd03522224180829505ee052c84088b284f717d423a844304f606cc20643ad860a06a2014c02907b50cee0998d9883770fec0dd41d58a6614c404c41d186320cea014c3ad0b3e21f428688ad0a1a222414787350e6614146e681d50dde38fc74088a90052373437786ab0b16109406d8e170dd20d4c0e88ef2875b14341d683ed062210bc80843ed875a1434447850d08720fb4461443985ee0c8c81f842f829604844598b7511590fb614a850d0352384c18086ef029643bc19f88b3024222b480087c68353384c37c86850352374a1f1c06f07b10b262a5853f05910f7618b8098876f109406e8fdc875b0eb41db43db8a1a22da1dfc50d0fc10ede28688a8875b167c286887d201e1f820b1c47702c50e6623984c6871b14a423e848313ed0e2e17e838980e211dc0b543878bfa06fc50f436b8bfa3c5a1b4c1bf1e0a0e643d2423588ee08d21aec1e504590d5e7f082ca86970c4c179859b1dfa3e744048eba836712540d9415382a6115219dc59b059a22ba199cc830bd90c6e8358098817302e42f5430f8b323e242bf430d9c96444216bc0d50579069619481a4857f425416342bd92d2405c07c421585fa085215dc623047d0ae62bc850085673c8c0d78099015e2c4a152c3130bee41547d985ec84f711d413d428385ea40fa13ec1a11ead09ee2fa8e7c84f3123c87e908308d109b606e8ed084d32bcc2344267812a442c791416380e225a4565809f02c605b212bc333043609cc78f424b845e2f5c13485ec846b0bf4038809f02da0ebc82141b18126021c14381b0842b01c4122421385ee39da0f1c48f1e1202e40c541a98a8e0cca0cec1c321a5062e2478ec88303123c77e417186323e1a05bc0b71f5d05662fe81c5068d055e6b88d1909de36120a5c2f71e2504a61ef8386823f0e7c27240f985fa01c412340f18c26385a077c2f3062641848c440ed824639a2065c52309fd0326134893681873b947cf40bd870636ca04dc4d303ae138a041c47707b10206422883d0906215a03dcb2919b1018e44d8b3880830e4c74740059b4636bc1c88dbc8007000c019804b0116001404486e109ee010416886370a75018621c80dd0549010601981d72286000c02580890dc20014310808b1d4213dc064859d06c625c40f5806100822b8c15482b5068626b4146806300f625140f1887880f727ac14682a10cd619b435886f90aa9018e49e89f3113214347ad404180c200cc0eb91430006012c04280890dc2001427c80b501163a840fc84f70192167402081f512e23ccc1b7909500422d6c84c817f12d2034403d811d00c62e1c3ed850d104101ee08f8449208e37ea030c0610066075c8a180030096021404486e1000a13e40458ea109ee03242ce804103ea25c4799811105520474765857f15c603444b48b8700c6143c28587e480c7))))) (q (q (q (ReplayFast.packedGroup 6 0x1b8e06e8a3a8d371bbc37c8e3f055a1a14448458588e225c20b1c2fd02c5135e26b85848a7f171c4e940eb9f5a03aa0e3c085038d0e4e267853e824f0e4c093434b8696404221cc2fd087116d62c785b4804f05cc013469985f20bbc0e8468b85e644c40e84505808e28ba27ad00f142d127e86e8a1686eb148c59c435b96ba3a320f4c271069102ae08e870280cb016402e846880830bec0204047808e133c47f84e506c602ac4b780290b0607a403282fd0d32286a032c6d50b3a1e9401c8a2d129e08fc03282891d6a081c28042b985fa22ca0f4c047099e139401485c3052a19e421183631599052e58382b882570bdc81e40b7a15a1412023caeb11fe0bf405b80ab03d204ac1ba820309ca134c2bd82fd13ee166c023835b1bee038c079814b05960ca4854823f093e0a221bac0b706ea0db405581e911fe2bac17e812b13ee42542cd820309ea134c6fb80f305960ca48548245047e019414444f5816e0dd41b680ab11fe00a42d3812b13ee42541b1859b0b7e1bbc35585830afe108c561412b83d22bac47f82fd016e04ac055859f0bfe1f3427289f7040615cc32f835b89ca134c2b6857b0af20bf40238df701e6187c165815f215209120f4c8ff15d602dc3e684e50af20bbc14a8047152a37da05bc59f1eca2bac47f81e9025602ac2c1859f0daa02dc17e85210dc61a6c7fd8244816f0bf42cd85bf052a0c8c81e835b15c6061486c806b0666091c05b8ed484c338345c741e98b3e04ac055802915d617fc47f82fd1166169c37786ab03d20d8c7b241e9943619bc513412b95d611d409585bf0bea197c47f412b89ea2bac23a80ab03d223fc17e87cd13ee080c27284d30ada15ec2bc82fd008e37dc07180f302561a2a101c20304c11f361b180291536169a0f4c4f515d602ac2d788ff05ee11d40dc80d303d213946fb80e5118d07a614a83750f9a37dc10181e881a70bdc14a813101c603cc20a80d289eb167c7b28aeb08ea167c47f82fd037213d429090c489eb039427a48c785ee45cc0b7813100d637da263c8c7098d24e62cd829506463cfc325833301e609ac6f340c38b360bd419180c320791a662d386ef0d56385c4a3900f1045157e212855e8d170b2c8548ab5047d18ce4098938823f025c72440ab815625bc08f454f89a213920b8c6990d15047e08f8171005223fc319831114662aac1b1854f0b422a6e37786ab15352aae16684e709ca3e142b684d30296189c02b8aaa946718cc188831511fe047c05582fb146608fc1d18fea8c670b3408f90f90c6605c42a780290b421bbc35583631537286c70b8a22823f02ac4b78b11023d28ce17c8ab9047d25562bc857312a927ae2fb86139dfa0f6c4f5849c861b3aec8088ee5156d047e055811f12de3e742cd85f7059a320c047826f22ae0b0c0a584e5052e1f3208fc0ab12de28cc16680ab023e23fc13f861315e5047e166834302060c34861811e946702ac4b782cd005214d450d800714662a6c06e8d851627149c4314b1186320c04014854f0b421bb46e78a331dba28da57fc26122ad2bce272839f09c52bae0148ae79436001c54d8ae581ba20aa55cc4e509a642a2055c59f015623fc55c8f649537286c54d8006959b169c3778ac78d562b0e2198a1a95730a0489b40c7818e2e4255bcfe1058118ce27284e71f0a455a055c5830156133c31982fb11fe08fc12384e500d628b62ce86d506f60d64763882183be2f5c28046338156133c2c188ff05f208fc12384e500721b541bd863306b23b1a3edc3190389161614b8584878b0f1400446e38a423d9401c90c481570b342cf80ab089200a43ed430d8a7e138a0a1c1bf08ea1b8c18640ab8156208427340ab81560bec1b540ab8bfa050c16680aa86d70b341b5414386c600a40a18a2d038a0c6449341439c2a160c2cf853708da0bcc29090c509c639d40098142838b07141668342945b168c37786ab145906b60d690fa81570be412380ab06992ace18c859b115d2aae2698df700d6189a552c0dd15373c047be85a094f33ccc582824094d7175412342039dca080c15d435786ae3d0a319c6270c6608ba2f3cee50bcd28b650d866f11f514de2fe8536893f01948a3849f0485287e54c84632119283e20883d894132aac4bf49fb9bee05fa4fbc05b00ae0214047912693d7166c049832b06650d7e25a840b06523e5a0a1c35f028604f404a83c0861f16fc18749db86de3d92145c037051507962df81e50495275e21384251075274e7bc83d68917060c245419d9e12067445846e5880612a4372855293a3266427249c9802201ca4e2cfa30a7106ce22181b2904b100c41249bd9bb207ec2f649ab8932427a4ccc35b1ee909a61fc82688d3f100c34f498b9d3e3c0a4bfc5d507b20f5c5c280b515c107260e48fd892e33c64092846692c73f4c52a48c38afa230a020c5c11e95001600280411b420e546cf494fa24608fa4a1ca2d13d524f62fc85b88a6f170429b4935950e11fc53348db953a361a31ecfcb0c7a24d423d8a6a9183171c2e080091182236a375c05700ba021404886ea926f3a8c55b4933803a0df2471ce5b1dc60d1246dc3d9078514a61188dfc871b0e3429489fb1411231e1f984c0918b10ec6ba48c38af60d8213cc46d04f122de2898f1c916717042388dfe916312542cd846d115a123c0c5826907f2) (q (ReplayFast.packedGroup 6 0xf2c5698b948147028c74841ab887606660998d188327046468c41898a8a347a0c3cef503b905160898d18825b04b468c4133820e30c2096c0a9172a02c466180b31a1a044c0838bdb18622c8458f41258c322b4a085ce5316a210c2034c51300d103ae2c18dda81c705b410d82de81370a3c2d38f151eb60b5c37c4021824a424401040958b2e421a03fc0f90dba3c7a034c5970b02170476984cf06ee29342bf817f013621c2000c5731f6a000427083711e661724025913901122d9412140018b8e000403484df046e038a034c5c90ae613941b88808800315cc2e4800109ca2c1411f40018b8e137c0718001000615dc2b5811701fe0b1a000c0c5012a01a41f4800100062da2000c5c709be0f4455e8fad1592042c59e800104b603ac58b8b1b15ba051458a8af709de029403f40eb81d62cf2085c2711c4503ae578854916c502562e384df0b820254075801d078e0fa41e840eb8b8e137c86680c50972042c07585730aea181c1b040eb89be04b404a80870126171c8668fad0266061c0758193213903ae7d6818703323ccc7f280eb1e41061e2e085bf093504ce0438af1073104b60c481870ad615dc1ce410b89be171c071c3e907b103162c182fd00e20b640718969071203140858f3b1bc20ae44b590af1cca024c04a88c1045e2c1a085c0e312d20bf41c480c500b20b64038810b042a3c7c0f981f109721cd41299191153239b4725410b82161714071896905fa0e24062805900e2160c09684b906de464404f8f3505ce3fa4767412d81c625a417e8389018a016416c80f902660a746fb84e506de0084111812c826703e412f82fd01c60e2408585c505b2160c09a8a1f2299042e2e280e312d20bf41c480c500b2160c2b7856d1f6a042c2a584e50b520dc41b790990a4104b61298e4a8217042c071896905fa0e24062805900e212e41b79191013e04b47f48e4a825b038c4b482fd0712031402c84b905c616a4038919103e2042c2b68fb50ae215bc16c8583044204b45ac83730bfe0c3c290410b8ada3ed42b880e312d20bf41c480c500b20b6403882151e3e07c425c82530e6a464454c893d1c95038e16c807108ee0bf40d5810b0bc62b2c5e7843d06de038c0b687e103e212e4098813308223fe404b821d1e3d038e0858acb06de11dc21e80e30b79042e33281b900e211dc17e810b02da11dc77882d900e21f844fa8e51097204cc505466585c60dbc26883e909c916f616c84b90fc110464a7919111250b6620882d909be0fa4565441185b2104423b85831c1601c417e821501f2097c4a381b712d20e240628a9b1bee13941b8836f0b7a00847ff90290a410b6616c841180ba02140488f05211a027c1b8841e85b306dc57942d783d61a1416b42578822035474586651c7e39bc33f825705b1104623b807105fa25a40b6819b12cd0b6e23e812305b50dce20883730e6920666c388c518b10fce4f6893f01ba20621f6c3f307d91fde3fb88d8807700ec0fa4b6f843e3f0a4edc59f13b6011a5afcde51bd92d7617d85830b7e17dc6ed4b5b8b2a41325acc22104460a74205873496573eec4fc4b1183d63d921d6c5970bf60b3c1d68e3695b31654595492da1e64612477cb1111dd24a63ae8495034a0262368c6850cda19dc44844dd925224ba25cc1f303e20082100c0bf1ee1073623f84b8804b0734012820b040109162e7828504a63aa412244ab807e00e43d2422b80ce08aa21ec05700ba0f521c2c06720490c2e212858d08fe24b426e8ad90e0a1c1c38586ab0d721b1471e843d095600ac368838506152d262fe8b458b06375a347c0b501520f4a302c6050d1e10ec1f5913e8fcf09dc3f34b41812e3a6259fcf35201924ce0078932927b098c0be48db8b2e24f205dc0bb1c8d18f629a849b0c7a236a59bcd1307d6346a1c6c49b0a6a3e4c1c68d869657144c2db4b1184ee21ca583ca991e3d135e11184d680130c040044ac395861e92579c2e322be2b8a4e2c9c520292bae31f90931c5d1f3623e87cc95c742f401081f30a952096412881a8c4f00440f9806f0c4d2b3628c8f1a9587134c0f884e48ac7158c7af4ab98b8211bc7ff48ad8bea1254456893889e716342794ab78b022ada066c0cd0afd2ade2df85f31bc1081610281248e7303747818e310e7103661b180d8885b0ef42164ab59cb61b841378e2e900314644004ab388fe2aae2548ea51ea50afe0198107057d25ae23b8aa8921338dc2fd8aab068d216e42d890912d52aae081913a949b0dbc1bb9094921303745264559a15a0f52216c42d0ab211bc57484648637218406e8a52861b0c44186859d06351fde48480dd0fed2a8617c8ab28a1f165c2c0850f0581142e1ed849d1df90c5e17d83170a150eb614a8311223e0eb254dc2fb036e22ca26ec4dd12592a5614a82f51dbe0c8c1994037806e456a4e9c59b13a524d649a8a969477015c02c82fb08ee05b2519c22322250d7e24a859b06bd28b62bb85691bc127de006801906fa433207ac32b01e9274e1918f9e92e300d41be437388ee01b41b94497892e435a4a7d0031c9506ee2fb82fb06260c9c76f9055037617b20eec33d03b9251e5508e5716be4232463c56b1f8922ce0729072867b007c7e342679d160cf4875424b8322099a0ecc1d90495209e3fa8aa5120d1f3623f883a89eb011c41384f51295) (ReplayFast.packedGroup 6 0x14cc24785f522f61d742cc8f090b8209e459f818f0ba60aca050c045091e1a7440185331e1217d48bd846d08d2063c01385990eba028404c9147081623fa013c045091e078c784846d222e032c0138465021e045407e80e50299043e2678b90804f011406584cf08da123c88b8b91008a078c08790d32212110c82d80cb0b061d742cc85c102762cfc2098026827711b406585f50b82160c2be90fd02b6175a065c13b008a200c299848f0bea45ec0f1859903023c2423685c1092a402c4948145081602bc20686711162045407e80e5029a1194806801f045e032c806801f056a01cc77d8b3e829b081414d4145891e17d4022917b0eba200c78481c321a504ee022844503c501162cd813b21a6062c1fa80450a72062a09dca7f1132123c2fa900b092a3c2423681b904d2070a09bc4731be104ce00b800d1e1e07d2097c29506ad04b62c6904882530684475410d88c6189207cc1a321e212ba037c58308de45f48088ebb062204ec09c822100de03de399836f085901be009837700de3ed45718a0f099e1482078c0c5052a1232071c26f0581038617c8f1103a103065258029018229840708006801700ac1a9860300162d3c266862d0706038a070c91d01aa3874070885881c7080422040e18052162c2d082fd00e203844b481b9150103067ef848112b102ee2138234813f00a42d3407f88ee0bf403880e3042901d60148dd30b461be4342919880e723bc03a828500e6146c6a2811d1ab901ce274807f00ea247c2d386ef120621cc0f788d30e8a1d1c48780731fbe07b42c58425053e036c37483531de501fe47781f7050a341408e8d0680eb00a448f4073923e03c44874027804e11dc86683d7077a01cc24c8461013205ac0b285cf0b36280c19485ed04de01d407d80e5212a192a03ac42f058501ce23b8027219a01cc233816b0ade173c2f785eb04e20cac04c407388ee0f5c1de8027219a04bc04c859b00e6173c19485f104de22cc84a84be804f11dc013819b00ea02ec03f82fd00e2027c3f0845d08c63e542c2816d03ae03dc086829a817711dc86685670b8217cc0b081b507ae11747d140a1808a06ba03fc027014101d62cd8477219a26ac04c80270b8201d42e585cf0be602ec0628071013e2b2c3f08f9b030e084c0b68461065217c472b807e8177009c0cd80a1924a21d447980290b4e3ac437c4075935611dc8668099065217b41378074813b0b4487a4075822e03fc1604073865217ba022c48f031609c47cb4027836e17dc23b90cd004e01146ee849705f601cc23b90cd05f617dc46380bb0bee0a1c18e907080e70c641a440458bee085407c809f159622046f1825f13562b82013cb5d05f617dc23b81f700e2027c6f18a2d118e0eec4d581bb21c6076412140238046064c6614023804e01cc01140279a260e3c0138d1506aa01140398d17094e02941f384070d4a01d4580812880e701cc689807583560112039c1991ca23444022809d172a3ccc0a28bdb017e009c68a83e7071e028468940459a32346c02280750047008c03940759a3601140968686804705145ed814f004501ce7998b94808b0e841d383ab1a22345c6898d1d008a324c0c88737025a15442a28d0d077e347a022c737004e345468b80a5028a2f6c015835507ca011402a812d018205240118b950aa215140398d0d1a3e340c13289a106a2343c34486a10c02342c0e58233045101ce09685510a8a343468f82651119017e235849a804f017c5ca8193198605145ed814f00463464013821a80bf344c0c98cc300ea0f2c68b814517b6017c6888073192601440b9813703120534099805d025a092404c81971a1e09541278d0d046627241144189828a2f6c0c98cc300e6324c0b98051029a04cc03a83cb1a2e0f3c02f8d1100ba04b4565816905ee04dc1248099032e343c12e82551bb2347a09bc39107be0d3c02280a500564542039c14d00ea0f3c68c8af915f601cc0ae85d7096e10a2039c133025a01740a681910132118456a89e1001e01cc09b83250945053603a83cb1a2e017c688839107be064c66180a51a36129c20386a516020532099c0750796345c02f8d1107220f7c0c98cc3014a05145ed83f70776346c0c48179094e069c203814702921a8c64986051fc230c203ac193198604cc68b80a500ea0fdc68d818902f2129c0d38147161901d603a81931a3205145868a8d031a12c48b984611cd506365468b0d00ea064c0a2842922e611c41e140758326330c0998d17014a04b468d8179094e06240d3814700e90626689805f1a22193c5808d1b029b06ac3b0413384363462092c39107be028637f843b0c6a1a5c4d3405f9a3205145ed805f172a0284011814f0232330a050c1251a31017e02f8d191d260e7c1cd8d171a3a0fe40c4405f879a414a011cd191a2e05145ed81191986041c6188d130046345402f81751ed5017e68b80a1094a129c68d8429192605140a68bda80470f7c050802306aa017c1d98616824b0f2410d409d828a2f6c87281250c59009e1d783c9079607746888b950c36187430c804f013a18bc3288027031a324a013c14517b60ff40608421004e413c79b8132831b06340c8846121ed06366898045028a2f6c0968d1b166e05e40d58acf21560924618818d15c1086e1f8812d074e106a03ac07500260f020eec14517b6))) (q (ReplayFast.packedGroup 6 0x1f44237815d00fa0bd47f9816103ce1cac3df81a1173a190432486471b9e1b4c34185dd0a5e12b20f3c58d0f961f4402680690f89058623787d102ba01f417a8ff30f7e11fc3d6415d8fa201e486d815c82bf170c2bf82eb1e6a0344218415d82ba0a7c033415d82c2057c0ae829f03ce0b44028805500a632ac6928ff71aca0c143a741e7853e1cf20afc15d02be11e414f81e682c30a7c39f415f80a6057c0b082d11a51079e02880530e7e1cf43a786610b1e1d020b0c15d053e1d3c3a1847f0e81057e0af829f0b0239fc11c84630b2e0d720afc29f02be376414f815f044e0574028804f04560e14116808903ce40243e5816103f60aa415984ef1d2e2e0a0fdc1fb2166089c0288cb1193232a46478743050e082c23f873a856742cc1138051055213bc64a854919210aa611681e703f601440278b89195a3b842ed84e50f9105866608c9709de32ca0afc05100a61a9c650875f193a05840af8c9e82c30a7c2c087430d4e2b240288053094e0584640415f80a2014c2d88c9a82bb057414f805100a6057c1688c9a82bf17cc2c989bc82bb17cc2c9829f137a0aa42f985bf0b0205740af85d68553013c02982d117310a7e3cb80c50f890a1e3c087b1060a1dc213ccfa70ecd08e67f48ff91c9501e603c87d1015b111471b407d9f5a2b2203cc04d04f20a1c056829f0ef60bcc0e88279050e02b43eb87af050e09e405682a900aa01443dd87a316aa0cfc36586c30c920cbc03c807d009e163c7ed904120661d8c6f68238853f01540288279050e02b43dd87a316aa1b0c33b829e855309e414380ad0f7611ec3d7429f9f4e1d8a09dc6731f4d02b60268051009e0b4c09d87590f3602b482c87731f4e19d43238ded0f6a1e445ae8722815b38dc3cd84470f121ea416985fb0b02013c02987bd093611fc35d87910cea1c2c7d38e830ee60c041798f3b068a1a4c39180dd015a2f7a09dce37088e0b4c2fd858100a2013c14986c30c9219dc14f8fa7055204ec3cc8ded0f1e3cec38f413b809a0b4c2fd8e37088e0a4c36186771f4e0aa482c82f3067e1b2c028813b0f4e0d6c83b413b88f610ac02682d30bf638dc22382930d8619dc7d382a920b20bcc32486c10d72014402a804f1f9e37b41b182b30f9638ec38b878d20f204ea159c5811da61ca479d8794853f0a4c36086b90eae1d4c3aa847b1eb20a7c3ad42a985261b0435c876f0ee21dac23d8f590eee0a7e56c87ca8527014402a8b551b921e62143c2790f821ecc3d5842b00a2015422a80070d8619dc7d383ad134509e63e883ad04f21cf455c876c84f317ec2c0879f0082001c028804f1f4e19d43238ded04f10a1627b909284f31c6455c870e84e338f43b840738b3e01ca134c31507b9087610e800684c33984123425f854e001a12ec1e5064617b212dce590095095669d8d630662335a129ca3300cd09265488a35018a2492121caad155e175a10dc08108fe086a11ac0891ce108ce42f80dd14a101160228852845f149c0d7830a8453166c17a903f064640f4805819104c217b210ece8b1345086e23d884e842b023c199421384ee23ca0f7ca7503c7094c72b41dd8a3218da094ca4902521faa0ecce81134505260ec814914ee048c73485410ccd07660a481d903da2a4475989d9157224720a4c149100207640a48fe5071e07b45498527061607b4529414983da11fc0a48403035e12a43658e3f03ba001c86e8e8103d643fc52741dd9c7e001c86e8a52829307640a4830503da11fc2c785d903ba1c142ee89b3142646547c941dd83b2052418281ed1c7e0cfc56281dd21ba26bc4f689f3157223d20eec33f158a07640a481ed05aa077426e414983da11fc2c78e830e0a1c2c71f82ad05b61b1486885b51d56100c0a4892f03bb251449f8ab91199052687581491d1507660ee8eb303b107760f781dd03c608062238e3683c73acc4db41dd941a11fc20184a90d9638fc24f894a83b307bc0a381d9137646540ee41d983de07640f18acd1d6626e20f1c1ef04260804741870d0d0a078c4ad89b484030c1456689b483df07b40f7820103b22a4c50e821388fe163c10286cb0e0a401a102c6ab2342385a100c1ed08fe12944a184a90d9638fc4a890dd143907be51881ed88fe0b242b141d9871e149c11287070de207641858a1d071e149c1858801142d078e5668a1683bb07740f189e7044a1c1471f893b21ba278a0f1c1dd08fe100c0d784a90d9638fc4a690dd1431077641481af102907662c782c90b41072e17e901c838f100c55541c38652192a0dac4750cbd06be2018ab280bf0fec02f40a382ee028a05bc56d016d06ae14c861e810f17f404341a38b863a72055c58313a100160558004833b160c4fd41998746202205bc56512a9019603280b6832f0e8c53c41938552179a043c087038d06361668d8283170b4c222836883132d1c272413b85a604ea0c3c0c51419060644b8a0d113e21e443480c50b1100062e2800082e70bdc85d905c82db2a945244165859e2a820adc5131e6102ee355833f0175053e289912e829b17cc2c98a94828b0db43b2413b8bf63bb2087c5831c150396584829281970b8c57140a197ee16cc606404581ba2922013c027033a0112013c045100614cc3ae8f090d3a009c2be8491016a0262013c0451e121a740f1835f0142011434e80271006) (q (ReplayFast.packedGroup 6 0x38fc01481a5008e07ac7408985154a20120d2c007050e1e84149829f1326069448382a988e600047bb41a5834a027c4df86ef1c7e1be434282ad1122295214fc29304f2027c14386f90d0a292414f897b110a2634201827d0b1607b436689752266265214fc09f050e0a4c52486f90d0a0a7c152c27d11550a7e1438907050e1e841498a49053e29540a48a3c853f19344df4293906e0a1e267827f03d613941bb836304f2276c003809f0dde1aac0148aa5050d0696013875d0d2a12540d2892905fe102c4fe4287899e160c2198e170846275c39085c1213109fe003809f0dde38fc74086bf054d09e628a84cf09c20d8c0038143013e1bbc71f81eb054215747f28ac6844f07cc7da804683ff029412e40c78b06031a026c22703fd002e026800a84e301348a0425d809a1bf2093c04d024d094e02686e6849701341d84239809a3dea113c04d0c0508160268a9e83f70fec2f4915c83cf146c100851c83cb00041e241b18a320dc4270856d0b75051605a8e51168e3d920a0d0db02ca06c4285413184ee21ea080ca41201e211a03fca7d000e245c0fd81e5026201fc113823913ca0bd4023888b03e607c40a0859b064640f414a82290cf6088411b85cd028a082406180fb859603ec080816e8283079c17a859b0646050409785a703261bbc5228205144508e611382f5018a08e47f2859b064640f4772812e8473001c0628238844f001c11380c50139089e003804703d6089c2d286ef1c7e3a044c342278b16288a0f3c50d03cd0276425900f148901fe04e800722de089c03f818103d645bc125422d8b421bbc71f8e810459092e01485a10dde38fc740899c830317d42c185bf0286011c2bd856d09a209d4823869080ff25f40c0828f0a1a3c1c72086ef01aa38fc15682a103d6011c03f83f2844f160c17a91350bea16fc2cd849506460a541418f3f025e189481688ac826329f448b81fb03ca001c5068131049628944cd89cd148229641368227108d092e3db85f505ea28941c084730ad2158476f81b2826328340f28007139a289452c824b05ea1edc6e686f70df21b14342825d064640f414a828304a60884098425d94da211c0d08fbe8497266c520900f108e2894113c029013507960f282f90f6e07420f2c699000e07941138807018a261a0f2c0070d3228040f281eb1d0219b437c824b11422d740f3424b8a1a169a0f2c5f70b060be44b781430af215b40f2823f04fe0c64199423993da0fcc7ef422d900e089e807898e841701fc30a82bc83f729f404e8a7a82630c9c098837283cf1f7c80788a6813b027450041bb8bca23b2058cd83037602c466f8f33175e041c0898c5716522fe20ddcf33175e012c0188bf90376337c6c181071652315a0ddc1191b0505761308df482ab146c7db852082a711bc2eb41439f6e011a03cc5f70bda0754290406fa0aa0a941798c7c80a706fc23a85fd2222092c0a1405180e242fa027c043042d0136029804d0f8a1f5470986ef009e1e5a026c0790dde0ab403787c50b0601e43778643009a1d2c17a8051076a1efc5ce872b018a1e5a09dc295207a04ac17885cf161245ea03ec4cf0a66081c7f640559ca60f1a026c053009a027a028c33f00a21ee4237879680a3014402a8fa0809f1e7c02a8051067e2d543dc82ad0c86013c003806f1bda03c4395404d809a1e12037c153000d013600386ef0f8a160c19f82ad1f4e04ec0aa82f30e9601343df853700f901362ec833f00a6167c026805100aa114c3cb806f0f71055615681539f4e1de209dcde90ef2160c02682f3052a3aec80883110faa17dc7ce859b1dfa3b7c64184cf0e9606ec0724079813e014e0f380530e62089c02981530e862e74323868304f9014e003815d02a61f44029815500f205840fd80dd1c3204ec3b941fb8f3629243bf82930d7a2e720aec05302a61f440aa815d00a20154391871b16aa1b0c33b8fa70e2605862f9822882a7436c3e8405382aa05740288055009e014c3de872f0f4e2d5436186490459014e0a98053044e055452487b300a201540278b550d8619246f6800680a70554029807d80a201543dc84570f59014e3e286c30cee1f442fc815d00fa01e402880530f0a39ec3bc82f5168a1e5a0a9c15d0e5601e40aa805100aa013c0b087bd0f0e06840a9842b0f6105860aa805100aa05845ce86411c56114c3dc416182aa01e40288055009e1d443c184530d8619240b04155800e055411c80790f0e09e40fd87c3173a19143d386ad01ba38f43d841fb841605543be82f50fa2057403e81fa8473082c3e8858102ba01f401385930be608e44d182f5207e40f419182952016117c072822104ba025427c8332847309e4105807904721da43b78b9d01ba1914356827084731f442f98581047109e610581550fa216040ae872f0e2617cc11cc2f51be208ae81f845b2015082e105822782ba1caa105c20b00a2013c1158027000e089c524422b82aa014402787a7045619d4323822d9bda1d9a115c15504f1082e0aa820b0fa201440298b9d0c8239bc7d382dd06021d9c5ce86490da63ff423c90d08417057403c8051009e082c38a422796be3e9a105c7511f4e19d432381619bda1dfa0aac07902c20574028804f00a61cac3bc87851cf619d43238155000d05860b0879683f711b47f941e780f21e120b0c0790f0a) (ReplayFast.packedGroup 6 0xc8c14a82f50186064c25f40b99c7e3f7c05c81eb0382132435f885d0296210205cce810d7d026e02a8859000e403c020809f0df21a140058a49137e09f4454408f800e05b4428408d8076038a039c4a9011a2b0202ac07300aa031402381eb013e1bbc71f808f1fa2032a047c07300aa031402381eb013e1bbc71f80cb064601cc02a80c5008e07c417e800b0b3604ac14a832702be030c0c28237127208242e680fa80e728bc020805500e63f4404f86ef149602ec53b4073805228bc00389a50136276202ac91d0016019c04f86ef000e023c71f88e51d0207ac01d8923120e1bb4488817b0992052a005c59b00aa002c17e8eeb00e609ec05c8569092a11d42fa80270366110c49c9197065209bc0e18b3102e2417a05cc055001616fc23a85f51bbd01ce02a800b05fa00a42df84750bea197c2cf8a0d00e6148c89a811d16d901ce23a838f0b7e17d432f80731672360c6f083790172402c25a8702817311d40dc8495071e0bf40138f3302d501ce2df84750bea197c291400b80aa17d4013809f0dde0cfc005900b05ee40fc23c81210b7e01cc47d80eb122901ce81184508017001c039809f0dda1ad437786ab1c7e01542fa8027011e02e447289070e923a2c06d8427037214ac01d891111f2248c0d2858b029638ec265800a8173009c48b4073808201ca02ac0c100aa17d402080b90b7e03845a282ff201611e401d809f0dda1ad40148103028a233446a8f59119d01562fa859b008202e42df80e1168a0bfc19181bd004e060402a8274828b2a943f987ed1eb21fa2081c0b9120d030606080e1817223fa065c287000d02e62cd80290b3e038c0af8ae70206148405c859f028902e685e8473092a17d421e80cb053203cc32581c30c7e038424980b90236130a081c027047a0602071c0c1145d03862fa80270a7202641dc85ea814711cc4fb840f08790236200869e80f301e471b85bf011a040c18c8f9d01c6143a046ce370b66028a03cc0791e3613dc7ce40799c6e0b3c18c8103058101060208079011a0be42fb859b06323e740af80e10665010603c808d0082043c2598efc8383167c023815582aa138a020c079008217dc01d8612834b245c3378906811b01e447f81c1011a05ee0bd84e2811b01e426783db06323e7404681a4838307ac345807911fe2d7413f416b82d63cbc0b741bd8bde0fec2f640878476141203cc079010e069602089ea80f3021c03c408da2aa0712043c319123a021c046864c810f16642fb85ed123a0be478881d50b3217dc2f6853122f60104043849c831b17dc1a28ee7115d038613281e880f33e741ed91550fb5010602080e1123a010602082f306260bb40e8404180820c6401d808f00f2043a047c09f0dde38fc02381eb11ae3a0446f4041804e167c02084490bee3f94166859b06323e74199826f0582040c1ed9155068501062fb818d0a06010428a83190b4e1bbc71f82cd0b363e74199826f22ae0b0c0a1828d03d6194a03cc5d50bee166c199808f03a101060c685f70b0601042cf81a506260bb4794859b0bde126422d8079038227020d2c59f034a14820ccc59f007614820c6c029031905fe413800682f7167c01d81548103086c04087cd1085059e0098e5305c643120a5c5910abd04ee08e82be8253076400340ab83323ccc56140a385a618da03ec177049e028c3288204807701f40a5847302be001c2ce829f0b86160c26782950afe04a47c5813b05ee06e420a803b015504ee003815f005204ec55287f48277057c483412981e240e203ec15f11fe167414f815f02f609e400385c30b06133c14a857f0846027c37c86850dde1aac0b3832300fa04ec0338dcb09ca0d8c21982b311d604a47ab41678b86160c267857f0846167c2ff8f3b1c7e167c0b383631eca07ac44782a682f70b3480c41678d5610cc4808a4903da242a0afc59d099e089c14f82ef0b060a540bd817f05ea170c2bf842304f2001c04f86f90d0a1bbc3558029029603140b38b49070211cc13382ad02be0c04190831f0452189420581bd1c1e0d8c56b8df282bf0bbc17a85c3052a15fc0af8f4302fa04bc0688ad71bd60f5a156c863154a2952133c0c5052a170c2c1857f0846027c37c86850dde1aac01484e501560d8c0688f45060206f4114843314a908a63808483148a2a9440683390fbd06f62198267106105ee0f884d682cf167c22480c5052a0bd404f80290452059c0bd81bd04ce20c441d87cd20f9099e5528a3c837b05b441e417b9086403c51f41678936170c06280c70b060a542bf842305aa027c37686b50dde0cfc014858b04ce29f4156843f1b02304422880bf02f604841668f450c56204c180862d037a18e40b342ad88f60ab2133c0c50052099c23f82ad82da086a133c58b0b86160c14a857f0846027c37686b51b9e10fc2f080e906020b2c7a180d1000602aa114c0c505ea170c2c182950afe0c8c81f822902be034431285cd13322e141e8414b808e000c2ce829f052a052c19184be8297011c2ce84cf053e160c14a85c304f215fc0a58b46801338fc74580d508ee0ab417d8b49217e06fc1e6800904cd0a7e0038293034a031414f809f0dde38fc74084cf03d613941b186ab120e385c48842b38cb221b214fc1a5052603144724293800e027c3778e3f008e07ac143ce8113110696003809f0dde)))) (q (q (ReplayFast.packedGroup 6 0x38429180e1002e01242c185650ac216041d5851b0a020ac459840178b061604018801700c6226c5b64063a21e005e024803116e2005c58e806307520192031c03100922dc400b8b1d0a8e2db2018c0310092160c2c08063203601a445e8049002e2ddc591854916cd01a605a84b515b5018e1d5910e806300c40248017023a045c03e8b71163a2afc5b58aed017e09441f7823908762d4a018c049006201a42c1858100c60e9c04c8b6c80c7018c018c069016a0ea41f480170ba2160c2e98f330096091c0188095023a045c03e8aa7011e2bb204ac0170ba6091c2e885830b962cc41218aa302322b7c047c16f0fe101a62c18581012a01a404780490b0616045ab8099a03622f204ac049012a406c04c8b71157e2dac5b6843b09d6298a04cc09501320e8408e8049002e2cec55d8b35165a2ce45928b0f04a2060c0538126813317442e585810892046426140958b061604034808f8756148a034c049002e2dc458e80658a922d82024c0bb00ca041408e806900920ea41d18b5300fa2afc5b08b4b16d602fc09240498282140c0248583000603aa034c0bb0ba601242c181f700662c6400b8261020a02a477a80030ac215a407d4049817604740348049011e1cb406a80650176005c2c185d30b022db41d483a316c22d4c5a5891f048e08fc0548117020a09ac5768abf02ea02fc0928b6b1342029427b851080d3012405d80170b02140c58e8af500d2083c1558117059a03d444a406995fa2db42b285610b022d4c27f810280cb005c2e990d5111201a4024c0bb022e01941fd800b002e174c024813301463ce2024c065011e035404a80bb059a0124082811d0a4a11e40148e5507f6002c2b0856913420b2c13780990322445431980f5802e2d0c58e833115d902560328479001614942c1803f012a374422640958176005c2c18581023a2c745b6851f1e66435427484f7154e2bd40128afc811f025404780ba812b047405d40658176019403ec11d011d019603285d10ba603540b78f33017604741c78065028e005c03e8b1d15da2dac5b080a702f20f8474a81a722a6195203ec3a901290196032807d07520e9c04a407d8176047405d80f50016149400b808f163a2bb45b58b61014e0f8474a8a49000e0374393885700fa374a047c1111561019607a800b017617442c1803f018204745b58b61011e3a545a58a49000e00d4499837d01ce007c558806501ba0202047c58316c23a541cb808e81eb02ec2e885cb023a1302060c0b5231d02ee0608b2d017600fc07a8395164d03d605d85830b020dd205dc0bb01ea2ce2031c5810b06018a051c5d30b0616040518eeb09ea1f4a075c5650ac21604075410389da2a4a07dc9a1059503062c1858101762ce429183a5166102ee00b854d161d005e08180bb0b06160429180bb0256005c5ab86211e6603040f180fa825702ec2c185810256147c306814196da047459c412ba03602ec88741038176160c2c0889a81f700fc2e8858316ce0e445a683791266197401a8558802f003402d801700ae3bec77340bb81c203d416680ba814b2afc5768b6115fa2d0c5a98ab1014a09641ef82708177073c07d800b017503ee07d858101c2160c28d8b410aca158429d850081f709942b0856501c2160c2c08faa81eb0eac59840e18b0616040708a9081d713fc45e40e180522ce408e809481830b3459c40bb8b02160c548409580522db2034c5830b02247a02fc11302323ccc5e5403f8176436c506809500be23dc05d82d1007e025402f89ef00d20e3405d8095140a27fc4a0878b028205844d889810e72257c4f3881d01aa082a034c0bb05a200fc04a805f13fe27bc4a08a050f1607c403486370282058457584df1362260407a90750e72257c19489e7103a03540b1406980be00fc05d82d10719017e05d859721fe144c304403f817600fc50685f302b600fc50680bb0be6017c15c889d012a28144a089ef01b2053440e89b1130203740d082771f99017e05d803f141a17cc04a82d115b223da01fc0bb05a202ec50680c11da643fc28984cf15b200fc2e690b100d21b5470a8e751c8a3f5402f80648183284404ac9e90176283404a800701c2207c47c82f90bf603042c080010552054c5038a0113e211f406e898b1ea5025607080c111f213a405d8007103e26cc0618983052a22747a8830102fa3b9404a40e191f2061c4f440c1942a030407088e70182038405d84e9029a25cc4978a0d137e27e476880dd101603144d640e18176227428484e904ee27a4070867f0d6e1b7c47c814d156e0ce47ab830102ee38bc7fe852508f2154c05290db097a27e4181859101d6068450340eb8ff6206c40b84011da21094138843e81c323e44f480bb09d2053400380bb156e38fc40f898321ba27c2060c0bb0b2613a406082fb059e0c6406c818c818302ec27480c101b317cc2c9816506320852060c0d90baa176406040d9919a02ec0d180bb00aa27e446e826d0fd1030e84286d10e19030605d82cf0b2e285418c818c8177284c47c8007141a27a404f86ef0d56031440f8b2b13e102e6213847d01b219ba04dc2a90bfa0ae40da83870516079202ac9070f420592005c09b00160154046d00f000d002e04f86f90d0a002c02089bf00aa0a94524405580aa001c41b80550052209c02a859b013e1bb4377808d0172) (q (ReplayFast.packedGroup 6 0x12940058029007614d436780e5000e258c552804911fd010600480290b461bbc71f80e3009e0aa4020404f81c60254004800b0052168c0af85350df21a1437a8611094a167c02789bf12c620dc527879d04ee01d47ab8e550aa60c1c0cd819f04a611e41fe83e10d46131451e84070a4202f2027c0e30012057c0148007009e2a94408404f800e002401485a30df21a1437a86110cb61294005809504ee01d47ab804f06120c1c807885d10822c4c7d88553091207fa020c04703d6286c12f8ae5000d002607180950012010401e804703d600a42d186f50cb626ec13b8218808323fc004c05d007e051c07180c5009211d401485a30dde129404a859f0082028c47280071e16002458840418062051c01485a30df21a143768dcf0dde0cfc35580410426241c47983371eba066c47282f706cd0106018806d0bb6121424380290b461be434286f50c221d2410988f30aa60cdc183804080db00a42c382130c1e23ca02ec14701c603140248031001609d47f283af00ba120c488405d8052168c377833f1ba22b044b1404981c6026c13a837122da103c02e844310fa3fc4078806d08ba11840d580d31bee012204dc0e30b3e026c7b2837708da170400580950076148427181db0af215b4865854b067603cc05b82cd01ea0c0416580c30112012a04dc0e3094a112c01485a30dda1ad400580950b3e00ec290853501361b3c0728963000e03bc07a85db028903d601485a30dda373c075880e81df0b3405840eb80520d042d140e59caa37146c48db3182e0fac084848b18fd026e0f5809b01a700a40038f0b11c9025604a800b1195025645588a3011a22fc04a80c50fc5026e23881350135025604a81ed10dd025604a87e3011a22aa04ac8bf1176025401e8874812b025406288a2814b03141494095812a21aa04dc2f71f2a1bca04ac8bb013e1bbc19f800b012a16bc17b829501e2026c7f2837104ea103c2f180d316a2029431140d389ca153c2698172814b0ebc01882950b86394c08586f303ea2b4426d812120a20ba45aa8535055e029470088a512c6206204dc03b1176167c290816700160254078829505ee16bc2e18475005206e406988b30a9610c45688df700c60ba415780b0812b219c43b886500e9021e79985d514d61e940598ebe80d717d479f40539e0a09a201ec1bf0bfa11d417d818b00a600f451882cd06d60c5c043809480a706a42fe8f0508ea3ddc06282b90146014c04d806b059a096a070cf4d0061034606e914880ff11cc03f40cd85ea04fa00bc0170199030e00b9158817f005c29b40bb802e18ea054c0170695029e00b8e0a814b005c15b40a3802e45f204ec0172059026600b8628812b005c554408f802e3b1a040c0171be101fe00b8e0880fb005c0f04071802e175a031c0170afd018635581a480a311bc0184041880a097201ec01708ea06fc2fe82f9008201446f08071071614dc01e8e6503f21e9202ad1811add00c653b89170062031451340318062015486d806112310156030803100aa17e453d405580c200c402a804100c628a202ac06100c6267c0308961109a0154745866b14ba1ac471e8a4680c7436c018406190960234522404983d6050a018c04900620184498880d12ee26fc06e8ed113850186030804900c61ff44958957029201fc20181310a0d018e024806100c6201c040883b00fa0732040c04900c2018c53e808100162132040c04900c2018c030807f080629f43ef8277108e053c392803110920b4441d83831a7607bc6b740638342018c03f84030a0e12bc13b86cb1c7e221c86e88a680c70684031808f0102267a047c3051d7a023c45a8054811f00a453d406383422674496828f060a030c75e866901ba07ac52c90ff1485018653680070092268c422806114de0a3c52b8a4922c20d8c031406189d200c44e58007108a01244d1806114fa053c04a8a7280c30a3c061869b14de027c53990ff1da607ac1b1806114910126024884a80fb09dc3ef404980fa29c4024808f14fa29dc48b8099060229ec00b829502fa088c7a18fe105de0bd42e18597025e0b140c990ff0cf23b4c0688eca8133068419a867d1b9e40c2047c0170b360c8c02482950b8602645398e2f1ffa023c4894099809201f442581a114f6005c2ec807f0806166c19182950b8600c47178ffd08f212b43698685066e06ec047c28302fa04bc0a684f901c901f601889ce809300c40248a71139e176403f809f0dee1b1420184af0342212a024ca7114fa07b452d403180fa00c44684041802e04da018c031059a0c32018c049011e0aa44a4803114f6012415484f503d6010453e8587005208b2047c08f12b901260248a70812b29bc01d8a6c811f00c40808a7a809301f4024408183da265a03ec031013a29ea024c03114f601040248a7c8063001c86d83ad006201f442289a304da295a03ed0db040200fc78d8503059e020403e8a7c81030f6c77e8f9d063237e423c8525068609cc372407d840200fc86d83ad006201f43658e3f0102071c0478849232a211a047c6ab1c7e037486e8e3d132d02062ec808108fe43744cb407da1b61764100803f08063ab42544031840200fc0188a4880cb166c077406381ba38f41db86a903d6220c0a5405581ba291a024c1ed12ad00c61698a41147222dc5218055035e29f200bc5830b02) (ReplayFast.packedGroup 6 0x173c008c0110079014e2ca85b709fa173c0088f88806f077c1038775006e3c6c7dc85cf057500de0ef8036807b0df41ac8597171613540478821006f1dd40cb402b875a009a007c08b15dd000601b80ad007a000403f802b000d000600780ad000100f600780ad006e01bc03f8000806f15ac1bf8026801f03542fe8475217e06fc17d803d02d2014c26180af006e02ec726800f00ee103c799405381aa009c02984b50975014e0df847505f605a40c885fd098e014c1a4868d0175014e85f81d3015e17f423a81bf098e014a01fc391007d01761ca803e809f100c01f404d870600fa024c44b086100c622e8030808f0ef4018404588b200c2021c5c10061004600884aa8083465406c403b8752030201bc18f16dd005e14c8016805b0b34484402b81ba01ca014c045000d009e0238041006200a40358027005600ec0248043006e17fc237802d01020c14027403b806e0124020803108da018c02e804f052a010c01683011e8a05f409c822108161f94399837707c500b60368067005201ac013802b00c200ec71286ad0d8e001c04680d7086e0a8c153911906c6156c2ab81eb005a139c7b18503012a01d427984f11ea204b4126834f009901760038027005600a4035806d00ce023436886b31c7a0172020c0470136013c03380490086001c2138041013a38d401dc02900d61a0401d409d80820bd414a830105d6048402e80270056120c71687c680770ce401d409b813601b4013802b005201ac182804904ae001a04dc067004e00ac014806b060a048c0688006800300043fb409580022a4a046c001063501d60008a9c80e7000450e406f800220b2036c00110c101ae00089dc80cf0004529406380021f4a030c0010f9d01760008a66809f00044d4402b80022a5a014c001008e00a40158a868053000401b80288057000402482a9152100a6430802b1352009c0148a968093000451a402b800240440908311052a00ac018804705f2009c54b82cd02b2299c49a863d0b1e167416280e9206500ae0008a91000200ac51a40418002031418d402b808e00ac013901102723aec111831105f202fc16680f703e63ed41bb8f6315fd00ae000804705f2009c4d4803710c202fc015403b80022322013c001006e01044ee803b135202a4000804300822774087803b1352166c17980270bee0a54115806e8077000401d404380022a42020c001000e01041918295008e3d0c090803710c2009c54381a114a6054432386830085011e0008924804f00040208037124a0c8c03584950bea009c14a859b0b7e3d0c066812f0c4a0274199404384fa2322020c001135200ee003803714a60c6c7688a66806f0004124402b80022a5c54380298292299a010c2e51fed0076001813a802b170c14a806280173ccc310815c80131b8c41f400584ee23c2000c0e30076001400480011d763b9418880e3059a455c160800b0a5203fc1a1400b8b3e055427a4005802a002c0028a4914aa07b451e401581c6000404f86ef0012001c0148aa51c7e20ac7ef86bf1d0207ac81c82f90c4e21fc01d81c11bee0b3407980b6801300041668001000a038c0058009002a01240154015803a003c00a801b08e229942ef802107ee0314250821f035900ae004809f0dde38fc0718037008600c40058005013e1bdc36286ef067e1aac0718907124e2d442138587008e050c26480b90dd2001c14789a28013002c002809f0dde1aac00080e3008200c40248043014a241c00489270cde0354015804f03d6011c0a1829d147637da027c09f0dde1aac33786f70d8a0cfc71f812908fa01ca024c001000a038c0338ebb0622031487c8231008d010e01f800b0062001404f86ef1c7e038c02181eb02523a2449380c512a5010e2cf809f0dde038c0238f65018a0d8c03040418002002c00280e300760104493809f0dda373c48d8923044a2442020d07b014900de062804703d6032a004c9071fbe001a000c00b000a00044ef89d503da271a000c59f000e002400580050bfe027c37c868501c6025419c8301006e0104000804310aa2a2434d89a305ea057c14a8f431c222a0c090803122d2297a021c005013e1be434280951eae002c0718009006e1bb46e781a110c6057c81b4041905609f451540378b3e17fc01482b9018a00c451b8a2b08fa158c5114009800a038c00488ff000e23cc01b8fe51246010447280672071010604f86ed1b9e421201bc9070b3e001c0028fdf01b6037c479809f0df21a1437b86c5123603e43a688ff00121bbc35580e30052025401f803703d63d941b18a4d034a10cc2e084230cf214840bf833b0a9500de014891b07fe161c3558e3f05421574148843301d60d9418383090496010c10840098016249a002c00b000a249c004800501c6002c0628a55011a218a004c00b146e001602088ff0082038c004887d009e11cc07180490062010400480290b461bbc355859f007e394c01d8521120e19bc1b19005006e0012027c04101c6012401485a30dde1aac2cf805d1eca0d8c0d240498082002407184a5001600a42cf844b08da013c27a804900da3d941bb803b0a6a148432e84e303b615e42b690cb033a03cc1c9807501ca04546e240758052001c552896280db013c02ec0410012038c43e84f4809f010400480e3009e066443e88fe809f112c020800901c6))) (q (ReplayFast.packedGroup 6 0x5632b80268027005400080970072041c08c8f33022602dc00985c3052a3f5c05082c7058a108c33181fd1d823b9431f83011e56006c00f80b300920904070803300a200f41b189710cba1554035802900e210cc17086af00be196c3ec80e3042d00f605a868f203e043470740338482000404b80248027000408380971e66046400a8039006602b416291651d8215dc14b80bf1f0625940448093007a44dc0258013046a00b401b806d07a6020c89e90c0806700540008097014e035c019841f0002025c7998107016e44dc27291750a3a037a019c001002a025c08380b7014e44dc27280d7083200b428e86fb0162151403040158002025c01c8033020e012c00180b7007e0b0400a80a6807f198c370829a8077335c66e843b184d00de12a803f00c500be034803b014500ae11a841702323ccc0898e5112fe3e02012c417005a008e02788fc8017147404f400180560004043809b00e617340058023019e27d401640238002026c03c808700e6033405986211e660342005c00b016602ba005c001013613dc011808700e6173c03c80c709d23504799800b175a00946844001966602a40008d8109f600f4022807b1f7a02a427d803d22522ba41f68195017d0006000802f008602a401b8a6308f202e41318d711ace10ec5428c5501fe2a3c66d80d9094e1074016402f818600b46b8805d007e360c5828d68800300dc53180a9008601d477280411a82000400182410dae00bc026808e80eb35040548041004625b410680331b0601364bc8fbc808702a429a4041919611fc45c4037815214d46c28d7102ae149c0208d830152010c0548037007201ca021c077009a29a201bc5cf1dca24840218ee3006d0106281804080c7358469c833119a9011601e853c805302040148839106a3d440314031803e006c024804500620f52020c03900e9009e027882480231b640208708800b0044013400180020012071c0010fcd037e7dc802681b743fc01340d98362009a06bc001023d0086000802081ab000477b40d380020722068c001048903360008b408197271401340c796b6009a062caeb004d030e0008c2881832b6401340bf8a1e009a05ec0010ffd02ee0008a8a817300047c740af80023ad2056d13b004d02ae00081ce81531b6c01340a780020cb2052d067004d028e80a80268143409c013409f8c6e009a04ece2f004d026e3188026812f111c0134095888a009a047cdef004d02362f98026810f16540134081800226fa03fc001136d01ee000828880f3145c01340778a32009a03ac5bb004d01ce2dc802680db0004474406b8b5a009a033cab5004d0196014883280c700a43ee405585a2009a021c001040500e62cb8026805b009c01684471af100d6041803512662e2c8568bce805b00b47998baa805b35e408381130232314c03d8bf68017002c0fb402b91b6009a014c001004e26fc86d8a49115609dc0148801149500a60278506800f436c0134001804e0b3c01380290402001c027802704020eb402a8f1b0b2e00a4015800100d638dc0508b2f01fa02dc0634007804e001c1d680ad1492268c10e895f0cd6010c3588435084a28840288fff121900a6013802b015a0804000803900d6001c2fd806305f20eb40328a63046600a42c7847f009e3d5403a830111c600b2032c02700ee02b40358855004e00ac100806300ee0eb402a82f9000200e403585fb009e01d459788e31bfe00b4180806700ca20e40368051105d019e027807300ce1024028882280ef009c10080ad000e0374524804f1c6e018c78d85ab05f200ac000806b0bf60eb402a8b2f00ea136c47180990c1604f402f4075804e0be40558f1a80c7009c00383ad00ea0374031407580d61fac0138039015a2924480890b02922382031c027015a000401c806b0fd61fcc3f687ef045e1fe2015c00103ce018a004c03f17e90006013852d0056015445b80010012013c0568a808013009c78e8e3702260282000c027000e00ac45b803900d6000442d800900ea03745248149132101d6013806b116e2162004c009000d019601c806b2242001a02ac0271c6e046401380ad1ca2009c20b806b0bf602d420f809700ca0d3402a8f1a80cb0be45044055804e188405a841f07e2105c7c6853f126e021c7ff404189b2031a01cc039123a01dc0134039804e010401c806511c900e601c89110082009a01cc027007222dc02a8041000e09b44824055804e38dc03a803903ba013c076863721b6013402a805113ea35ba02ac0270c6e436c02a4039807201ac42c4039804e01ac01c871d02ca1faa01cc027116e01ac42e80270c6e01d403c81dd009e436c0358e3700da01346b7918100721fd203cc06b108101d6013807500ef0be42fd807906320d1a03ac02721b6246a035c1b700d501ce2c6858f14c501ae01382fb0bf60d34039806b0c4101ce01382fb0bf60d34039828100d60d1c71b81131e66012c037816f08720b940e54073804e17ec17d8347069a098c727406f9e66423a036c04f08f6164402686c921d1019e23f806680d708040134067809e2aaa031cf1b004d01866b68d7f007e35d2029c0270b2a144c7a3403d812638e201cc051014d00de22781d70dad00461bc89f70b2a24cc02980610b72004417e80e7007a00e401b85010af6439c08d8b0b17962162030c93300a6) (q (ReplayFast.packedGroup 4 0x2002c0091716000c04f8005013a0a14160400580060c8c00487751716027c00280a317ae065c48e40058012003c001800706460cac005837903f62bbc02880051239003e004800301162c0c04f400d8012003400c837d001e015c02d80590012000c04f80070b7e00e477880d508ee431c00880bb17961c42007c019001a0dec004c0070012021404886eb083e00b402787928013000c00b8323000202340838f33006600240608029004e090448e40098002041c00180170656027c003800b016e006c05184e515e2003c001801b01463ccc0008007013e00bc016811300120464083803900ce007416388c3008e10a403780148037000c0008107016e002c00b83290312022c29c40178002000c2df8039002e041c056916500fa031200bc0010006027c04e84f7020e0b02004c00917e5000e00180950001004e00d8039013218fc00b40038026000401d803d0006041c08c802b1e6600cc037802d006a01648c18029004a008401b807e804b0904012403d812e000201dc001012e004c0008003007a01a408980b501a6107c1fa803b017a030c01f8bfb0a862f8a01fc06501ba216201dc001020e00ec530403d802600b4001804f1501000e06d800300a500ce05580b904c602b2014c03900020cf400e40278072077c16380c90581) (ReplayFast.packedGroup 2 0x550002025c001809f000e02342df80390002002400280c109b2004c00580c5003e01f436a802f1e66012402883d500620294065400b8006274c04f8009000a137c0068007007200040178107005a0b1c0138a4d032e008a002c005020e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22618 : (runProg 6 (evenMask 217) (s22618,get4 s22618 0) p22618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h56 h64 h68 h76 h84 h90 h91 h99 h106 h107 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s22618 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4948 u53 53) u90 90) u117 117),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z940,(R (R Z5683 u53 53) u117 117),Z940,Z940⟩,⟨(R u56 Z2038 56),(R Z7148 u44 44),(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3317⟩,⟨⟨(R u7 Z316 7),(R (R (R (R Z5084 u53 53) u84 84) u90 90) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1222,(R (R (R Z5839 u50 50) u53 53) u117 117),Z1222,Z1222⟩,⟨Z2409,Z7295,Z2409,Z2409⟩,Z3616⟩,⟨⟨(R u76 Z578 76),(R (R (R Z5268 u22 22) u106 106) u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1553,(R Z6456 u28 28),Z1553,Z1553⟩,⟨(R Z2665 u99 99),(R Z7485 u44 44),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3880⟩,⟨⟨(R u7 Z722 7),Z5527,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1770,Z6916,Z1770,Z1770⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7763 u28 28) u44 44),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4435 u107 107)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z5000,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1051,(R (R Z5718 u38 38) u107 107),Z1051,Z1051⟩,⟨(R Z2082 u120 120),Z7186,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3384⟩,⟨⟨(R u7 Z338 7),(R (R Z5140 u38 38) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6060,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2452 u107 107),Z7340,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3666⟩,⟨⟨Z599,(R (R Z5302 u22 22) u50 50),Z599,Z599⟩,⟨(R u91 Z1591 91),Z6524,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7634,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z4088 u107 107)⟩,⟨⟨Z774,Z5565,Z774,Z774⟩,⟨(R u68 Z1859 68),(R Z6985 u99 99),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7808 u44 44),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,(R (R (R Z4576 u53 53) u106 106) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5025 u53 53) u107 107) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1125 u118 118),(R (R Z5762 u50 50) u106 106),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2213 u44 44),Z7239,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3451⟩,⟨⟨(R u1 Z392 1),(R (R Z5181 u50 50) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1388 91),(R Z6220 u44 44),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2503,Z7396,Z2503,Z2503⟩,Z3737⟩,⟨⟨Z649,(R Z5358 u90 90),Z649,Z649⟩,⟨Z1650,Z6584,Z1650,Z1650⟩,⟨(R u56 (R u54 Z2881 54) 56),(R (R Z7693 u28 28) u44 44),(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩,(R (R Z4219 u22 22) u107 107)⟩,⟨⟨(R u76 Z801 76),(R Z5616 u106 106),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1920 u117 117),(R Z7032 u44 44),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7849 u44 44),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4667⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5052 u53 53) u117 117),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u71 Z1161 71),(R (R (R (R Z5803 u50 50) u53 53) u107 107) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2336,(R Z7261 u44 44),Z2336,Z2336⟩,Z3522⟩,⟨⟨(R Z461 u12 12),(R (R Z5225 u22 22) u106 106),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1476,(R Z6312 u28 28),Z1476,Z1476⟩,⟨(R Z2607 u118 118),Z7453,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3829⟩,⟨⟨Z692,(R Z5395 u90 90),Z692,Z692⟩,⟨(R Z1706 u99 99),(R Z6674 u44 44),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u121 Z2949 121),(R Z7733 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R (R Z4300 u53 53) u90 90) u117 117)⟩,⟨⟨(R u65 Z851 65),Z5652,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1986 7),Z7117,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3234 u61 61) u64 64),(R (R Z4915 u50 50) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4975 u53 53) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z966 u67 67) u84 84),Z5692,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2057,(R Z7157 u99 99),Z2057,Z2057⟩,Z3324⟩,⟨⟨(R u71 Z321 71),(R (R Z5109 u50 50) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5849 u53 53) u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2418,(R Z7300 u99 99),Z2418,Z2418⟩,Z3632⟩,⟨⟨(R u76 Z582 76),(R (R Z5275 u22 22) u106 106),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1563,Z6476,Z1563,Z1563⟩,⟨(R u56 Z2673 56),(R (R Z7527 u28 28) u44 44),(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3884⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5538 u38 38) u53 53) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1788,(R Z6925 u99 99),Z1788,Z1788⟩,⟨(R u57 Z3020 57),(R Z7768 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4483⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5007 u38 38),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1072 u117 117),(R Z5730 u38 38),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2091 57),Z7193,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3415⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R (R Z5151 u50 50) u84 84) u106 106),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u91 Z1369 91),Z6108,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7352,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3707⟩,⟨⟨Z625,(R Z5328 u90 90),Z625,Z625⟩,⟨(R u91 Z1597 91),(R (R Z6544 u28 28) u99 99),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u56 Z2831 56),(R Z7649 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩,(R Z4099 u50 50)⟩,⟨⟨(R Z783 u12 12),(R (R Z5582 u53 53) u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u68 Z1863 68),(R (R Z6994 u28 28) u99 99),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z3102,(R (R Z7823 u44 44) u99 99),Z3102,Z3102⟩,(R Z4591 u107 107)⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),Z5031,(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,⟨Z1129,(R (R (R Z5770 u53 53) u106 106) u117 117),Z1129,Z1129⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z7244 u44 44),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3458⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5188 u53 53) u84 84) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1392 91),Z6244,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2507,Z7433,Z2507,Z2507⟩,Z3758⟩,⟨⟨Z653,(R (R Z5365 u38 38) u90 90),Z653,Z653⟩,⟨Z1656,Z6596,Z1656,Z1656⟩,⟨(R u56 Z2888 56),(R Z7701 u44 44),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R (R (R Z4237 u22 22) u53 53) u117 117)⟩,⟨⟨Z808,(R Z5624 u107 107),Z808,Z808⟩,⟨Z1951,Z7051,Z1951,Z1951⟩,(R u126 Z3199 126),(R Z4691 u50 50)⟩⟩,⟨⟨⟨Z289,(R (R Z5061 u22 22) u84 84),Z289,Z289⟩,⟨(R u71 Z1169 71),(R (R (R Z5813 u53 53) u107 107) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2345,(R (R Z7274 u44 44) u99 99),Z2345,Z2345⟩,Z3566⟩,⟨⟨Z493,(R (R Z5236 u22 22) u38 38),Z493,Z493⟩,⟨Z1495,Z6328,Z1495,Z1495⟩,⟨Z2613,(R Z7464 u44 44),Z2613,Z2613⟩,Z3835⟩,⟨⟨Z701,(R (R Z5406 u50 50) u90 90),Z701,Z701⟩,⟨(R (R Z1735 u38 38) u50 50),Z6688,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R u121 Z2953 121),(R (R Z7744 u28 28) u44 44),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4371⟩,⟨⟨Z859,(R (R (R Z5659 u38 38) u53 53) u117 117),Z859,Z859⟩,⟨(R u7 Z1993 7),(R Z7121 u99 99),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3257,(R Z4925 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4987 u53 53) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z992 u28 28),(R (R Z5698 u53 53) u117 117),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2069,(R Z7167 u44 44),Z2069,Z2069⟩,Z3335⟩,⟨⟨(R u71 Z326 71),(R Z5122 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1244 57),(R (R (R Z5858 u50 50) u53 53) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2431,Z7321,Z2431,Z2431⟩,Z3644⟩,⟨⟨(R u76 (R u68 Z586 68) 76),(R (R (R (R Z5281 u22 22) u53 53) u107 107) u117 117),(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨(R u91 Z1580 91),(R Z6496 u28 28),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2686,(R Z7589 u28 28),Z2686,Z2686⟩,(R Z4056 u22 22)⟩,⟨⟨(R u71 Z746 71),(R (R Z5545 u50 50) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1819,(R Z6942 u44 44),Z1819,Z1819⟩,⟨(R u57 Z3032 57),(R Z7780 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4523 u38 38)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5012 u106 106) u107 107),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1103,(R (R Z5741 u38 38) u50 50),Z1103,Z1103⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z7217 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3427⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R Z5164 u84 84) u107 107),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u91 Z1375 91),(R Z6154 u44 44),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2481,Z7369,Z2481,Z2481⟩,Z3713⟩,⟨⟨Z631,(R Z5344 u90 90),Z631,Z631⟩,⟨Z1614,(R (R Z6554 u28 28) u44 44),Z1614,Z1614⟩,⟨Z2868,(R Z7674 u44 44),Z2868,Z2868⟩,(R (R Z4123 u22 22) u84 84)⟩,⟨⟨(R u76 Z790 76),Z5593,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1893 u38 38),(R Z7012 u44 44),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3116,(R (R Z7829 u44 44) u99 99),Z3116,Z3116⟩,(R Z4619 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5036 u50 50),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5782 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7250 u28 28) u99 99),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3472⟩,⟨⟨(R u65 Z431 65),(R (R Z5200 u22 22) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 (R u76 Z1430 76) 91),Z6260,(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨(R u121 Z2541 121),(R Z7440 u44 44),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3763⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5371 u38 38) u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),(R Z6636 u99 99),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 Z2897 56),(R Z7716 u99 99),(R u56 Z2897 56),(R u56 Z2897 56)⟩,(R Z4263 u90 90)⟩,⟨⟨(R u1 Z821 1),Z5630,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1971 u118 118),Z7074,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u126 Z3205 126),(R (R Z4715 u53 53) u117 117)⟩⟩,⟨⟨⟨Z293,(R (R Z5065 u22 22) u84 84),Z293,Z293⟩,⟨(R u71 Z1175 71),(R (R Z5819 u53 53) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 Z2384 126),Z7281,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3591⟩,⟨⟨(R Z519 u27 27),(R Z5242 u22 22),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1499,Z6340,Z1499,Z1499⟩,⟨Z2634,(R (R Z7470 u44 44) u99 99),Z2634,Z2634⟩,Z3860⟩,⟨⟨Z705,(R (R (R Z5414 u53 53) u90 90) u117 117),Z705,Z705⟩,⟨Z1750,(R Z6698 u44 44),Z1750,Z1750⟩,⟨(R u121 Z2957 121),(R (R (R Z7750 u28 28) u44 44) u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4387 u107 107)⟩,⟨⟨Z897,(R (R (R Z5668 u53 53) u106 106) u117 117),Z897,Z897⟩,⟨(R u71 Z2007 71),Z7127,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3263,(R (R Z4931 u22 22) u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4994,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z996 u4 4) u28 28),(R (R Z5712 u38 38) u106 106),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨Z2078,Z7173,Z2078,Z2078⟩,Z3373⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5128 u84 84) u106 106),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6032,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2443,Z7331,Z2443,Z2443⟩,Z3656⟩,⟨⟨(R u76 (R u68 Z590 68) 76),(R Z5290 u22 22),(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨(R u91 Z1586 91),Z6512,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2706,(R (R Z7593 u28 28) u44 44),Z2706,Z2706⟩,(R Z4079 u38 38)⟩,⟨⟨Z754,Z5559,Z754,Z754⟩,⟨(R (R Z1843 u4 4) u44 44),(R Z6972 u28 28),(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨(R u121 Z3055 121),(R Z7791 u44 44),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4555 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5020 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1113,(R (R Z5753 u106 106) u107 107),Z1113,Z1113⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7233,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3443⟩,⟨⟨(R u71 Z369 71),(R Z5173 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u91 Z1381 91),Z6192,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2497,Z7383,Z2497,Z2497⟩,Z3719⟩,⟨⟨Z641,(R Z5351 u90 90),Z641,Z641⟩,⟨Z1638,(R Z6562 u28 28),Z1638,Z1638⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7689 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R Z4184 u84 84)⟩,⟨⟨(R u76 Z797 76),(R Z5603 u38 38),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1898,(R Z7020 u99 99),Z1898,Z1898⟩,⟨Z3120,(R Z7838 u44 44),Z3120,Z3120⟩,(R (R Z4635 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5043 u50 50) u53 53) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5790 u50 50) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2322,(R Z7256 u28 28),Z2322,Z2322⟩,Z3509⟩,⟨⟨Z447,(R (R Z5206 u22 22) u90 90),Z447,Z447⟩,⟨(R (R Z1469 u30 30) u61 61),Z6292,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2589,(R Z7448 u28 28),Z2589,Z2589⟩,Z3789⟩,⟨⟨Z683,(R (R (R Z5384 u50 50) u90 90) u107 107),Z683,Z683⟩,⟨(R u65 Z1694 65),(R Z6648 u99 99),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2945 57),Z7724,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4283 u90 90)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5639 u50 50) u53 53) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1976 u118 118),Z7081,(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3211,(R (R Z4904 u22 22) u84 84)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R Z5076 u84 84) u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u56 Z1201 56),(R (R Z5828 u53 53) u117 117),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2401,(R Z7288 u44 44),Z2401,Z2401⟩,Z3611⟩,⟨⟨(R u76 (R u68 Z574 68) 76),(R (R (R Z5254 u22 22) u53 53) u117 117),(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨(R u126 Z1541 126),(R Z6410 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2652,Z7480,Z2652,Z2652⟩,Z3864⟩,⟨⟨(R u7 Z714 7),(R (R Z5517 u53 53) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1759 u106 106),(R Z6891 u28 28),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u121 Z2961 121),(R (R Z7759 u28 28) u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4407 u53 53) u117 117)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5676 u53 53) u107 107) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2019 71),(R Z7135 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3302 126),(R Z4936 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4967,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z954 91),Z5686,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u56 Z2047 56),Z7151,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3319⟩,⟨⟨(R u7 Z317 7),(R (R Z5086 u84 84) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1229 u84 84),(R (R Z5843 u53 53) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2413,(R Z7297 u28 28),Z2413,Z2413⟩,Z3618⟩,⟨⟨(R u76 Z579 76),(R (R (R Z5271 u22 22) u50 50) u106 106),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1555,Z6460,Z1555,Z1555⟩,⟨Z2666,(R Z7491 u28 28),Z2666,Z2666⟩,Z3881⟩,⟨⟨(R u7 Z723 7),(R (R Z5528 u53 53) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1773,Z6919,Z1773,Z1773⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7764 u28 28) u44 44),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4439⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5003 u38 38) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1054,(R (R (R (R Z5721 u38 38) u53 53) u107 107) u117 117),Z1054,Z1054⟩,⟨Z2083,Z7190,Z2083,Z2083⟩,Z3385⟩,⟨⟨(R u7 Z342 7),(R (R (R (R Z5144 u38 38) u53 53) u84 84) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z6062 u28 28),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2453 u107 107),Z7341,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3689⟩,⟨⟨Z609,(R (R (R Z5303 u22 22) u53 53) u117 117),Z609,Z609⟩,⟨(R u91 Z1592 91),Z6526,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7639 u44 44),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z4091⟩,⟨⟨Z778,(R (R Z5568 u53 53) u117 117),Z778,Z778⟩,⟨(R u68 Z1860 68),(R Z6988 u44 44),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7813 u44 44),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4583 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5028 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1126 u118 118),(R Z5763 u106 106),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u76 Z2286 76),Z7240,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3452⟩,⟨⟨(R u1 Z398 1),(R (R Z5182 u50 50) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1389 91),Z6228,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2504,(R Z7413 u28 28),Z2504,Z2504⟩,Z3741⟩,⟨⟨Z650,(R (R (R Z5359 u53 53) u90 90) u117 117),Z650,Z650⟩,⟨Z1653,(R Z6586 u44 44),Z1653,Z1653⟩,⟨(R u56 (R u54 Z2882 54) 56),(R Z7694 u28 28),(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩,(R Z4227 u22 22)⟩,⟨⟨(R u76 Z802 76),(R Z5617 u107 107),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1921 u117 117),Z7042,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7850 u44 44),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4671⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z5053 u53 53) u117 117),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u71 Z1163 71),(R (R (R Z5807 u53 53) u107 107) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2339,Z7263,Z2339,Z2339⟩,Z3548⟩,⟨⟨(R u76 Z467 76),(R Z5227 u22 22),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1484,Z6316,Z1484,Z1484⟩,⟨(R Z2608 u118 118),(R Z7454 u99 99),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3830⟩,⟨⟨Z693,(R (R Z5397 u50 50) u90 90),Z693,Z693⟩,⟨Z1712,(R Z6676 u44 44),Z1712,Z1712⟩,⟨(R u121 Z2950 121),(R (R Z7734 u28 28) u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4307 u90 90)⟩,⟨⟨(R u65 Z853 65),(R (R Z5653 u38 38) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1987 7),(R Z7118 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3243,(R (R (R Z4917 u53 53) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4979,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z971,(R Z5693 u50 50),Z971,Z971⟩,⟨Z2058,(R Z7159 u44 44),Z2058,Z2058⟩,Z3325⟩,⟨⟨(R u71 Z322 71),(R Z5110 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5852,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2423,Z7302,Z2423,Z2423⟩,Z3633⟩,⟨⟨(R u76 (R u68 Z583 68) 76),(R (R Z5276 u22 22) u106 106),(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨(R Z1574 u27 27),Z6484,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u56 Z2683 56),(R Z7568 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3885⟩,⟨⟨(R u71 Z740 71),(R Z5541 u38 38),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1790,(R Z6928 u44 44),Z1790,Z1790⟩,⟨(R u57 Z3021 57),(R Z7772 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4496⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5008 u38 38) u53 53) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1073 u117 117),(R (R (R Z5734 u38 38) u53 53) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u57 Z2095 57),Z7197,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3422⟩,⟨⟨(R u71 Z362 71),(R (R (R (R Z5153 u53 53) u84 84) u106 106) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1372 91),Z6112,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7356 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3708⟩,⟨⟨Z626,(R Z5332 u90 90),Z626,Z626⟩,⟨(R u91 Z1598 91),(R Z6548 u28 28),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u56 Z2832 56),(R Z7668 u99 99),(R u56 Z2832 56),(R u56 Z2832 56)⟩,(R (R Z4107 u53 53) u117 117)⟩,⟨⟨(R u76 Z785 76),(R (R Z5583 u53 53) u117 117),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u68 Z1864 68),(R Z6996 u28 28),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z3105,(R Z7824 u99 99),Z3105,Z3105⟩,(R Z4595 u107 107)⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R Z5032 u53 53) u117 117),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R u7 Z1132 7),(R (R (R (R Z5775 u50 50) u53 53) u106 106) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2295,Z7246,Z2295,Z2295⟩,Z3469⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5189 u53 53) u84 84) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1393 91),Z6248,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u57 Z2522 57),Z7435,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3759⟩,⟨⟨Z654,(R (R (R Z5367 u38 38) u50 50) u90 90),Z654,Z654⟩,⟨Z1657,(R Z6614 u44 44),Z1657,Z1657⟩,⟨(R u56 (R u54 Z2890 54) 56),(R Z7708 u44 44),(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩,(R (R (R Z4239 u22 22) u53 53) u117 117)⟩,⟨⟨Z811,Z5625,Z811,Z811⟩,⟨Z1954,(R Z7058 u28 28),Z1954,Z1954⟩,(R u126 Z3200 126),(R (R Z4695 u53 53) u117 117)⟩⟩,⟨⟨⟨Z290,(R (R (R Z5062 u22 22) u38 38) u84 84),Z290,Z290⟩,⟨(R u71 Z1171 71),(R Z5816 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2346,(R Z7276 u99 99),Z2346,Z2346⟩,Z3569⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R Z5237 u22 22) u106 106),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1496,Z6332,Z1496,Z1496⟩,⟨Z2619,Z7465,Z2619,Z2619⟩,Z3854⟩,⟨⟨Z702,(R (R Z5407 u50 50) u90 90),Z702,Z702⟩,⟨Z1739,(R Z6690 u44 44),Z1739,Z1739⟩,⟨(R u121 Z2954 121),(R Z7746 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4375⟩,⟨⟨Z864,(R Z5661 u38 38),Z864,Z864⟩,⟨(R u7 Z1995 7),Z7123,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3258,(R (R Z4927 u22 22) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4990,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z993 u4 4),(R (R Z5703 u53 53) u117 117),(R Z993 u4 4),(R Z993 u4 4)⟩,⟨Z2071,(R Z7168 u44 44),Z2071,Z2071⟩,Z3337⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5123 u53 53) u84 84) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1245 57),(R (R Z5864 u53 53) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2435,(R Z7322 u28 28),Z2435,Z2435⟩,Z3645⟩,⟨⟨(R u76 (R u68 Z587 68) 76),(R Z5285 u22 22),(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨Z1583,Z6500,Z1583,Z1583⟩,⟨Z2694,(R (R Z7590 u28 28) u99 99),Z2694,Z2694⟩,Z4067⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5547 u53 53) u106 106) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1821,Z6945,Z1821,Z1821⟩,⟨(R u121 Z3045 121),Z7782,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4528 u38 38)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5015 u50 50) u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1105,(R (R (R Z5743 u38 38) u53 53) u117 117),Z1105,Z1105⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7227,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3428⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R Z5166 u50 50) u84 84),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u91 Z1376 91),Z6172,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2484,(R Z7380 u99 99),Z2484,Z2484⟩,Z3715⟩,⟨⟨Z632,(R (R Z5346 u50 50) u90 90),Z632,Z632⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z6556 u28 28) u44 44),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2869,(R Z7678 u44 44),Z2869,Z2869⟩,(R (R Z4165 u50 50) u84 84)⟩,⟨⟨(R u76 Z791 76),(R (R Z5594 u53 53) u117 117),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R Z1894 u38 38) u53 53),Z7015,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨Z3117,(R Z7832 u99 99),Z3117,Z3117⟩,Z4623⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5037,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5784 u53 53) u106 106) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7252 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3473⟩,⟨⟨Z436,(R (R (R Z5202 u22 22) u50 50) u90 90),Z436,Z436⟩,⟨(R u76 Z1439 76),(R Z6268 u99 99),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2542 121),Z7443,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3764⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5372 u38 38) u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1669 1),(R (R Z6638 u44 44) u99 99),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R u56 Z2903 56) u64 64),Z7718,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩,(R Z4267 u90 90)⟩,⟨⟨(R u1 Z825 1),Z5631,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1973 u118 118),(R Z7075 u99 99),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u126 Z3206 126),(R (R Z4716 u53 53) u117 117)⟩⟩,⟨⟨⟨Z294,(R (R (R Z5067 u22 22) u50 50) u84 84),Z294,Z294⟩,⟨Z1182,Z5821,Z1182,Z1182⟩,⟨(R u126 Z2388 126),(R Z7283 u44 44),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3593⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R (R (R Z5243 u22 22) u53 53) u117 117),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u126 Z1530 126),Z6348,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2635,(R Z7471 u99 99),Z2635,Z2635⟩,Z3861⟩,⟨⟨(R u7 Z707 7),Z5509,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1751,(R Z6700 u44 44),Z1751,Z1751⟩,⟨(R u121 Z2958 121),(R (R Z7752 u28 28) u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4391⟩,⟨⟨Z909,(R Z5670 u106 106),Z909,Z909⟩,⟨(R u71 Z2012 71),(R Z7129 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3291 126),(R Z4932 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4995,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R (R (R (R Z5713 u38 38) u53 53) u106 106) u117 117),Z1023,Z1023⟩,⟨(R Z2079 u120 120),Z7179,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3375⟩,⟨⟨Z334,(R (R Z5132 u50 50) u84 84),Z334,Z334⟩,⟨(R u121 Z1279 121),Z6040,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2448 u107 107),(R Z7333 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3661⟩,⟨⟨(R u76 Z591 76),(R (R (R Z5294 u22 22) u53 53) u117 117),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1588,Z6516,Z1588,Z1588⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7594 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R Z4083 u106 106)⟩,⟨⟨Z758,(R Z5560 u50 50),Z758,Z758⟩,⟨Z1855,Z6981,Z1855,Z1855⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z7792 u44 44),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩,(R Z4559 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5021 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,(R (R (R Z5755 u50 50) u106 106) u107 107),Z1114,Z1114⟩,⟨Z2207,Z7236,Z2207,Z2207⟩,Z3445⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5174 u53 53) u84 84) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1384 91),(R Z6194 u28 28),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2499,(R Z7384 u44 44),Z2499,Z2499⟩,Z3722⟩,⟨⟨Z644,(R (R Z5352 u38 38) u90 90),Z644,Z644⟩,⟨Z1640,(R Z6566 u28 28),Z1640,Z1640⟩,⟨(R (R Z2875 u117 117) u120 120),(R (R Z7690 u28 28) u99 99),(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩,(R Z4187 u84 84)⟩,⟨⟨Z798,(R (R (R Z5604 u38 38) u53 53) u117 117),Z798,Z798⟩,⟨Z1899,(R Z7021 u99 99),Z1899,Z1899⟩,⟨Z3121,(R Z7843 u44 44),Z3121,Z3121⟩,Z4643⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5046 u50 50),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5792 u53 53) u107 107) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2325,(R Z7258 u99 99),Z2325,Z2325⟩,Z3512⟩,⟨⟨Z450,(R Z5222 u22 22),Z450,Z450⟩,⟨(R (R Z1470 u30 30) u61 61),Z6304,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2590,(R (R Z7449 u28 28) u44 44),Z2590,Z2590⟩,Z3823⟩,⟨⟨Z684,(R (R (R (R Z5386 u53 53) u90 90) u107 107) u117 117),Z684,Z684⟩,⟨(R u65 Z1695 65),(R Z6652 u99 99),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2946 57),(R Z7727 u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4291 u50 50) u90 90)⟩,⟨⟨(R u65 Z845 65),Z5645,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1977,(R Z7097 u28 28),Z1977,Z1977⟩,Z3231,(R Z4909 u84 84)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5080 u84 84) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u56 Z1202 56),(R (R Z5833 u53 53) u117 117),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2402,(R Z7289 u44 44),Z2402,Z2402⟩,Z3613⟩,⟨⟨(R u76 Z575 76),(R (R Z5260 u22 22) u38 38),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u126 Z1542 126),(R Z6412 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2657,Z7482,Z2657,Z2657⟩,Z3866⟩,⟨⟨(R u7 Z716 7),(R Z5522 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1760 u106 106),(R Z6897 u44 44),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 Z2962 121),(R Z7760 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4415⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5679 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),(R Z7136 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3303 126),(R Z4940 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4968 u38 38),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u91 Z958 91),Z5688,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u56 Z2049 56),(R Z7153 u99 99),(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z3320⟩,⟨⟨(R u71 Z318 71),(R (R Z5105 u84 84) u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5846,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2415,Z7298,Z2415,Z2415⟩,Z3619⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R (R Z5272 u22 22) u106 106),(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨Z1557,(R Z6468 u99 99),Z1557,Z1557⟩,⟨(R u56 Z2671 56),(R Z7512 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3882⟩,⟨⟨(R u71 Z733 71),(R (R Z5532 u38 38) u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1779,Z6920,Z1779,Z1779⟩,⟨Z3018,(R (R Z7765 u28 28) u44 44),Z3018,Z3018⟩,(R (R Z4455 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5005 u38 38),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1060,(R (R Z5726 u38 38) u50 50),Z1060,Z1060⟩,⟨(R u57 Z2086 57),Z7191,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3386⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5148 u84 84) u106 106) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z6064 u28 28),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2454,(R Z7343 u28 28),Z2454,Z2454⟩,Z3691⟩,⟨⟨Z620,(R (R (R Z5308 u22 22) u53 53) u117 117),Z620,Z620⟩,⟨Z1594,(R Z6538 u28 28),Z1594,Z1594⟩,⟨Z2825,(R Z7646 u28 28),Z2825,Z2825⟩,Z4092⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5573 u50 50) u53 53) u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1861,Z6991,Z1861,Z1861⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7814 u44 44),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4584 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5029,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1127 u118 118),(R (R (R Z5764 u53 53) u106 106) u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u76 Z2287 76),(R Z7241 u99 99),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3454⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5183 u53 53) u84 84) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1390 91),Z6236,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2505,Z7423,Z2505,Z2505⟩,Z3756⟩,⟨⟨Z651,(R Z5361 u90 90),Z651,Z651⟩,⟨Z1654,(R Z6588 u44 44),Z1654,Z1654⟩,⟨(R u56 Z2884 56),(R Z7695 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩,(R (R Z4229 u22 22) u50 50)⟩,⟨⟨(R u76 Z803 76),(R Z5620 u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1922 u117 117),(R Z7046 u99 99),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 Z3195 126),(R Z7851 u44 44),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R (R Z4679 u50 50) u53 53) u117 117)⟩⟩,⟨⟨⟨Z287,(R (R Z5059 u22 22) u84 84),Z287,Z287⟩,⟨(R u71 Z1165 71),(R Z5810 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2342,Z7264,Z2342,Z2342⟩,Z3563⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5231 u22 22) u53 53) u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1487,Z6320,Z1487,Z1487⟩,⟨(R Z2611 u118 118),Z7456,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3831⟩,⟨⟨Z699,(R (R (R Z5399 u53 53) u90 90) u117 117),Z699,Z699⟩,⟨Z1714,Z6680,Z1714,Z1714⟩,⟨(R u121 Z2951 121),(R Z7735 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4308 u90 90)⟩,⟨⟨(R u65 Z854 65),(R Z5655 u38 38),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1990 7),Z7119,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3244,(R Z4919 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4983,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z977,(R (R (R Z5694 u50 50) u53 53) u117 117),Z977,Z977⟩,⟨Z2061,(R Z7163 u44 44),Z2061,Z2061⟩,Z3328⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5111 u53 53) u84 84) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1235,(R Z5855 u50 50),Z1235,Z1235⟩,⟨Z2429,(R Z7303 u44 44),Z2429,Z2429⟩,Z3635⟩,⟨⟨(R u76 Z584 76),(R (R Z5278 u22 22) u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1578 u27 27),Z6492,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u56 Z2684 56),(R Z7578 u28 28),(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3886⟩,⟨⟨(R u71 Z742 71),(R (R Z5542 u106 106) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1791,Z6935,Z1791,Z1791⟩,⟨(R u57 Z3029 57),(R Z7777 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4511⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5010 u38 38),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1074 u117 117),(R Z5736 u38 38),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u121 Z2126 121),Z7200,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3424⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5159 u50 50) u84 84) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1373 91),(R Z6130 u28 28),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7363 u99 99),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3710⟩,⟨⟨Z628,(R (R (R Z5336 u53 53) u90 90) u117 117),Z628,Z628⟩,⟨Z1603,(R Z6550 u28 28),Z1603,Z1603⟩,⟨(R u56 Z2833 56),(R Z7671 u99 99),(R u56 Z2833 56),(R u56 Z2833 56)⟩,Z4116⟩,⟨⟨Z787,(R Z5587 u38 38),Z787,Z787⟩,⟨(R Z1865 u99 99),(R (R Z6997 u28 28) u44 44),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z3114,(R Z7825 u99 99),Z3114,Z3114⟩,(R (R (R Z4607 u53 53) u107 107) u117 117)⟩⟩,⟨⟨⟨Z194,Z5034,Z194,Z194⟩,⟨(R u7 Z1135 7),(R (R Z5778 u50 50) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2310,Z7247,Z2310,Z2310⟩,Z3470⟩,⟨⟨(R u65 Z428 65),(R (R Z5196 u22 22) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 (R u76 Z1426 76) 91),Z6252,(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R (R Z2530 u50 50) u53 53),Z7436,(R (R Z2530 u50 50) u53 53),(R (R Z2530 u50 50) u53 53)⟩,Z3760⟩,⟨⟨Z657,(R (R Z5368 u38 38) u90 90),Z657,Z657⟩,⟨Z1658,Z6622,Z1658,Z1658⟩,⟨(R u56 (R u54 Z2891 54) 56),(R Z7713 u99 99),(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩,(R (R (R Z4240 u22 22) u53 53) u117 117)⟩,⟨⟨(R u1 Z814 1),(R Z5626 u50 50),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1957,(R Z7064 u44 44),Z1957,Z1957⟩,(R u126 Z3202 126),Z4704⟩⟩,⟨⟨⟨Z291,(R (R (R Z5063 u22 22) u84 84) u106 106),Z291,Z291⟩,⟨(R u71 Z1172 71),(R Z5817 u50 50),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 Z2377 126),(R Z7277 u99 99),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3570⟩,⟨⟨(R Z515 u12 12),(R Z5239 u22 22),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1497,(R Z6334 u44 44),Z1497,Z1497⟩,⟨Z2623,Z7467,Z2623,Z2623⟩,Z3858⟩,⟨⟨Z703,(R (R (R Z5408 u53 53) u90 90) u117 117),Z703,Z703⟩,⟨Z1741,(R Z6694 u44 44),Z1741,Z1741⟩,⟨(R u121 Z2955 121),(R Z7747 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4379 u38 38)⟩,⟨⟨Z866,(R Z5664 u106 106),Z866,Z866⟩,⟨(R u7 Z1996 7),(R Z7124 u44 44),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3259,(R (R Z4928 u22 22) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4991 u38 38),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z994 u4 4) u28 28),(R (R Z5704 u53 53) u117 117),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨Z2074,(R Z7169 u44 44),Z2074,Z2074⟩,Z3341⟩,⟨⟨(R u71 Z331 71),(R Z5125 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5868,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2437,Z7327,Z2437,Z2437⟩,Z3647⟩,⟨⟨(R u76 Z588 76),(R (R Z5286 u22 22) u50 50),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u91 Z1584 91),Z6504,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2695,(R Z7591 u28 28),Z2695,Z2695⟩,Z4071⟩,⟨⟨(R u71 Z749 71),(R Z5550 u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1824,(R Z6961 u28 28),Z1824,Z1824⟩,⟨(R u121 Z3046 121),(R Z7783 u44 44),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4531 u38 38) u50 50)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5016 u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1107,(R (R (R Z5748 u38 38) u53 53) u117 117),Z1107,Z1107⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7231 u99 99),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3430⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R (R Z5168 u53 53) u84 84) u117 117),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u91 Z1378 91),Z6176,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2485,(R Z7381 u99 99),Z2485,Z2485⟩,Z3716⟩,⟨⟨Z635,(R (R (R Z5348 u53 53) u90 90) u117 117),Z635,Z635⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6558 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2872 u117 117) u120 120),(R Z7683 u44 44),(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩,(R (R Z4167 u50 50) u84 84)⟩,⟨⟨(R u76 Z795 76),(R (R Z5598 u38 38) u106 106),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R Z1895 u38 38) u53 53),(R Z7017 u99 99),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨Z3118,Z7834,Z3118,Z3118⟩,(R Z4627 u50 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5038 u53 53) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5785 u53 53) u106 106) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7253 u28 28) u44 44),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3475⟩,⟨⟨Z440,(R (R Z5203 u22 22) u90 90),Z440,Z440⟩,⟨Z1447,Z6272,Z1447,Z1447⟩,⟨(R u121 Z2547 121),(R Z7445 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3773⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R (R Z5378 u53 53) u90 90) u106 106) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),(R Z6644 u99 99),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2940 57),(R Z7719 u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4275 u90 90) u106 106)⟩,⟨⟨(R u1 Z827 1),(R (R Z5634 u53 53) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1974 u118 118),Z7077,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u126 Z3209 126),(R (R Z4719 u53 53) u117 117)⟩⟩,⟨⟨⟨Z295,(R (R (R (R Z5069 u22 22) u53 53) u84 84) u117 117),Z295,Z295⟩,⟨(R u56 Z1191 56),Z5822,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u126 Z2390 126),Z7285,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3595⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R (R Z5248 u22 22) u106 106),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u126 Z1535 126),(R Z6386 u44 44),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2643,(R Z7473 u99 99),Z2643,Z2643⟩,Z3862⟩,⟨⟨(R u7 Z710 7),(R Z5511 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1754,Z6708,Z1754,Z1754⟩,⟨(R u121 Z2959 121),(R (R Z7753 u28 28) u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4393⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5672 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2013 71),(R (R Z7130 u28 28) u99 99),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3293 126),(R (R (R Z4933 u22 22) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4997,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R Z5715 u38 38) u106 106),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R Z2080 u120 120),(R Z7181 u99 99),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3376⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5134 u53 53) u84 84) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1280 121),Z6044,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2449 u107 107),Z7338,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3663⟩,⟨⟨(R u76 (R u68 Z592 68) 76),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨Z1589,(R Z6518 u44 44),Z1589,Z1589⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7595 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R Z4084 u106 106)⟩,⟨⟨Z768,(R (R Z5562 u53 53) u117 117),Z768,Z768⟩,⟨(R u68 Z1857 68),Z6983,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7793 u44 44),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,(R (R (R Z4573 u53 53) u106 106) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5022 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1119,(R (R (R (R Z5757 u53 53) u106 106) u107 107) u117 117),Z1119,Z1119⟩,⟨(R Z2210 u44 44),Z7237,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3446⟩,⟨⟨Z387,(R (R Z5178 u50 50) u84 84),Z387,Z387⟩,⟨(R u91 Z1386 91),(R Z6196 u28 28),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2501,(R Z7388 u44 44),Z2501,Z2501⟩,Z3733⟩,⟨⟨Z646,(R (R Z5353 u90 90) u106 106),Z646,Z646⟩,⟨Z1643,(R Z6568 u28 28),Z1643,Z1643⟩,⟨(R Z2876 u120 120),(R Z7691 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩,(R Z4199 u22 22)⟩,⟨⟨Z799,(R Z5609 u106 106),Z799,Z799⟩,⟨Z1902,(R Z7027 u44 44),Z1902,Z1902⟩,⟨Z3123,(R Z7844 u44 44),Z3123,Z3123⟩,Z4647⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5047 u53 53) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5794 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2332,Z7259,Z2332,Z2332⟩,Z3515⟩,⟨⟨Z459,(R Z5223 u22 22),Z459,Z459⟩,⟨(R (R Z1471 u30 30) u61 61),Z6308,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2596,(R Z7450 u28 28),Z2596,Z2596⟩,Z3826⟩,⟨⟨Z686,(R (R Z5391 u50 50) u90 90),Z686,Z686⟩,⟨(R u65 Z1703 65),(R Z6660 u44 44),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2947 57),(R Z7728 u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4297 u53 53) u90 90) u117 117)⟩,⟨⟨(R u65 Z847 65),(R (R Z5648 u53 53) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1981 7),Z7107,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z3232 u61 61) u64 64),(R (R Z4911 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R (R (R Z5082 u50 50) u84 84) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1203 u22 22),(R (R Z5834 u53 53) u117 117),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2404,Z7290,Z2404,Z2404⟩,Z3614⟩,⟨⟨(R u76 Z576 76),(R (R Z5261 u22 22) u38 38),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u126 Z1546 126),(R Z6434 u44 44),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2660 u99 99),(R Z7483 u44 44),(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3868⟩,⟨⟨(R u7 Z719 7),Z5524,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1762 u106 106),Z6906,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 Z2963 121),(R Z7761 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4419⟩,⟨⟨Z917,Z5680,Z917,Z917⟩,⟨Z2030,(R Z7141 u44 44),Z2030,Z2030⟩,(R u126 Z3306 126),(R Z4944 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4971,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z961 91),(R (R Z5689 u53 53) u117 117),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z2052 u38 38),(R (R Z7154 u44 44) u99 99),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3322⟩,⟨⟨(R u71 Z320 71),(R Z5107 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5848 u53 53) u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2417,Z7299,Z2417,Z2417⟩,Z3620⟩,⟨⟨(R u76 (R u68 Z581 68) 76),(R (R (R (R Z5273 u22 22) u53 53) u106 106) u117 117),(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨Z1562,Z6472,Z1562,Z1562⟩,⟨(R u56 Z2672 56),(R Z7518 u44 44),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3883⟩,⟨⟨(R u71 Z736 71),(R Z5534 u38 38),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1787,(R Z6922 u28 28),Z1787,Z1787⟩,⟨(R u57 Z3019 57),(R Z7767 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4467⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5006 u38 38) u50 50),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1070,(R (R (R Z5728 u38 38) u53 53) u117 117),Z1070,Z1070⟩,⟨(R u57 Z2089 57),(R Z7192 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3390⟩,⟨⟨(R u7 Z344 7),(R (R Z5149 u84 84) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z6086 u44 44),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2463,(R Z7349 u44 44),Z2463,Z2463⟩,Z3696⟩,⟨⟨Z621,(R (R (R Z5309 u22 22) u53 53) u117 117),Z621,Z621⟩,⟨Z1595,(R (R Z6542 u28 28) u99 99),Z1595,Z1595⟩,⟨(R u56 Z2830 56),(R (R Z7648 u28 28) u44 44),(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z4093⟩,⟨⟨(R Z780 u12 12),(R (R Z5577 u53 53) u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u68 Z1862 68),(R Z6993 u28 28),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7821 u99 99),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4587 u106 106)⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),(R Z5030 u50 50),(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨(R Z1128 u118 118),(R Z5766 u106 106),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u76 Z2288 76),Z7243,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3456⟩,⟨⟨(R u65 Z421 65),(R Z5186 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1391 91),Z6240,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2506,(R Z7430 u44 44),Z2506,Z2506⟩,Z3757⟩,⟨⟨Z652,(R (R (R Z5364 u38 38) u90 90) u107 107),Z652,Z652⟩,⟨Z1655,Z6592,Z1655,Z1655⟩,⟨(R u56 Z2885 56),(R Z7696 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R (R Z4231 u22 22) u50 50)⟩,⟨⟨Z804,(R (R (R Z5621 u53 53) u107 107) u117 117),Z804,Z804⟩,⟨(R Z1923 u117 117),Z7047,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z3198 126),Z7852,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R (R Z4680 u50 50) u53 53) u117 117)⟩⟩,⟨⟨⟨Z288,(R (R Z5060 u22 22) u84 84),Z288,Z288⟩,⟨(R u71 Z1167 71),(R (R (R Z5812 u53 53) u107 107) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2344,Z7271,Z2344,Z2344⟩,Z3564⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z5235 u22 22),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1490,(R Z6324 u99 99),Z1490,Z1490⟩,⟨(R Z2612 u118 118),(R Z7457 u44 44),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3833⟩,⟨⟨Z700,(R (R (R (R Z5404 u50 50) u53 53) u90 90) u117 117),Z700,Z700⟩,⟨Z1727,Z6682,Z1727,Z1727⟩,⟨(R u121 Z2952 121),(R (R Z7737 u28 28) u44 44),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4311 u90 90)⟩,⟨⟨(R u65 Z856 65),(R Z5658 u38 38),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1992 7),Z7120,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3247,(R Z4924 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4986,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z983,(R Z5696 u50 50),Z983,Z983⟩,⟨Z2067,Z7166,Z2067,Z2067⟩,Z3333⟩,⟨⟨(R u71 Z325 71),(R (R Z5121 u50 50) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1242 57),(R Z5856 u50 50),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2430,Z7319,Z2430,Z2430⟩,Z3642⟩,⟨⟨(R u76 Z585 76),(R (R (R Z5279 u22 22) u50 50) u107 107),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1579 u27 27),(R Z6494 u28 28),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u56 Z2685 56),(R Z7588 u28 28),(R u56 Z2685 56),(R u56 Z2685 56)⟩,(R Z4055 u22 22)⟩,⟨⟨(R u71 Z745 71),(R Z5543 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1818,(R Z6936 u28 28),Z1818,Z1818⟩,⟨(R u57 Z3030 57),(R (R Z7778 u44 44) u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4519 u38 38) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5011 u38 38),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1075 u117 117),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u121 Z2128 121),Z7201,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3425⟩,⟨⟨(R u71 Z364 71),(R (R (R (R Z5161 u53 53) u84 84) u107 107) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1374 91),(R Z6132 u28 28),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7366 u44 44),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3712⟩,⟨⟨Z629,(R Z5340 u90 90),Z629,Z629⟩,⟨Z1606,(R Z6552 u28 28),Z1606,Z1606⟩,⟨(R u56 Z2834 56),Z7673,(R u56 Z2834 56),(R u56 Z2834 56)⟩,Z4119⟩,⟨⟨Z788,(R Z5588 u106 106),Z788,Z788⟩,⟨Z1871,(R Z6999 u28 28),Z1871,Z1871⟩,⟨Z3115,(R (R Z7828 u44 44) u99 99),Z3115,Z3115⟩,(R Z4615 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5035,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5779 u53 53) u106 106) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7248 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3471⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5199 u22 22) u90 90) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1427 91),(R Z6256 u28 28),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2535 121),(R Z7437 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3762⟩,⟨⟨Z663,(R (R (R (R Z5369 u38 38) u53 53) u90 90) u117 117),Z663,Z663⟩,⟨(R u1 Z1663 1),(R Z6632 u99 99),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 (R u54 Z2894 54) 56),(R (R Z7714 u44 44) u99 99),(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩,(R Z4251 u22 22)⟩,⟨⟨(R u1 Z817 1),(R (R Z5628 u53 53) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1959,(R Z7072 u28 28),Z1959,Z1959⟩,(R u126 Z3203 126),(R (R Z4713 u53 53) u117 117)⟩⟩,⟨⟨⟨Z292,(R (R (R Z5064 u22 22) u84 84) u107 107),Z292,Z292⟩,⟨(R u71 Z1174 71),Z5818,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2382 126),(R Z7279 u44 44),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3589⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R Z5241 u22 22) u50 50),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1498,(R Z6336 u44 44),Z1498,Z1498⟩,⟨Z2632,(R Z7469 u99 99),Z2632,Z2632⟩,Z3859⟩,⟨⟨Z704,(R (R (R Z5413 u53 53) u90 90) u117 117),Z704,Z704⟩,⟨Z1744,(R Z6696 u44 44),Z1744,Z1744⟩,⟨(R u121 Z2956 121),(R (R Z7749 u28 28) u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4383 u106 106)⟩,⟨⟨Z878,(R Z5667 u106 106),Z878,Z878⟩,⟨(R u7 Z1997 7),Z7125,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3260,(R Z4930 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4992 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z995 u4 4) u28 28),(R (R (R Z5711 u38 38) u50 50) u106 106),(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨(R Z2077 u120 120),Z7172,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3372⟩,⟨⟨(R u71 Z332 71),(R (R Z5127 u38 38) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5871 u53 53) u117 117),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2441,Z7329,Z2441,Z2441⟩,Z3651⟩,⟨⟨(R u76 (R u68 Z589 68) 76),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨(R u91 Z1585 91),(R Z6508 u99 99),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2700,(R Z7592 u28 28),Z2700,Z2700⟩,Z4075⟩,⟨⟨(R u71 Z751 71),(R Z5551 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1830,Z6971,Z1830,Z1830⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7787 u44 44),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,(R (R (R Z4539 u38 38) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5017 u53 53) u106 106) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1108,(R (R (R Z5749 u38 38) u53 53) u117 117),Z1108,Z1108⟩,⟨(R (R Z2161 u46 46) u58 58),Z7232,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3441⟩,⟨⟨(R u71 Z368 71),(R (R Z5172 u50 50) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1379 91),Z6188,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2486,(R Z7382 u99 99),Z2486,Z2486⟩,Z3718⟩,⟨⟨Z637,(R Z5350 u90 90),Z637,Z637⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6560 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2873 u117 117) u120 120),(R Z7684 u44 44),(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩,(R (R (R Z4176 u53 53) u84 84) u117 117)⟩,⟨⟨(R u76 Z796 76),(R (R Z5602 u38 38) u50 50),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1897 u53 53),(R (R Z7018 u44 44) u99 99),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3119,Z7835,Z3119,Z3119⟩,(R Z4628 u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5041,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5789 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2321 u61 61),(R Z7255 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3500⟩,⟨⟨Z446,(R (R (R (R Z5204 u22 22) u53 53) u90 90) u117 117),Z446,Z446⟩,⟨Z1461,(R Z6280 u44 44),Z1461,Z1461⟩,⟨(R u121 Z2548 121),(R (R Z7446 u28 28) u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3787⟩,⟨⟨Z680,(R (R Z5382 u90 90) u107 107),Z680,Z680⟩,⟨(R u65 Z1692 65),(R Z6646 u99 99),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2941 57),(R Z7723 u44 44),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4279 u90 90) u107 107)⟩,⟨⟨(R u65 Z840 65),Z5636,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1975 u118 118),(R Z7078 u44 44),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u126 (R Z3210 u118 118) 126),Z4731⟩⟩,⟨⟨⟨Z296,(R (R Z5072 u22 22) u84 84),Z296,Z296⟩,⟨(R u56 Z1200 56),(R (R (R Z5824 u50 50) u53 53) u117 117),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u126 Z2394 126),Z7286,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3596⟩,⟨⟨(R u76 Z573 76),(R Z5253 u22 22),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u126 Z1536 126),Z6408,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2646,(R Z7479 u44 44),Z2646,Z2646⟩,Z3863⟩,⟨⟨(R u7 Z713 7),Z5513,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1757,Z6710,Z1757,Z1757⟩,⟨(R u121 Z2960 121),(R Z7757 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4399 u50 50)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5673 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),(R Z7132 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3294 126),(R Z4935 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4998 u53 53) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1049 u53 53),(R (R Z5717 u38 38) u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z2081 u120 120),Z7182,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3382⟩,⟨⟨(R u7 Z337 7),(R Z5136 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1296,Z6056,Z1296,Z1296⟩,⟨(R Z2450 u107 107),(R Z7339 u44 44),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3665⟩,⟨⟨(R u76 Z595 76),(R (R Z5301 u22 22) u50 50),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u91 Z1590 91),(R Z6520 u44 44),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2716 u84 84),(R Z7596 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩,(R Z4087 u107 107)⟩,⟨⟨Z772,Z5564,Z772,Z772⟩,⟨Z1858,Z6984,Z1858,Z1858⟩,⟨Z3071,(R (R Z7799 u44 44) u99 99),Z3071,Z3071⟩,(R (R (R Z4575 u53 53) u106 106) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5023 u50 50) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1124 u118 118),(R (R Z5760 u106 106) u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2212 u44 44),(R Z7238 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3447⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z5179 u50 50) u53 53) u84 84) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1387 91),(R Z6218 u44 44),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2502,(R Z7393 u44 44),Z2502,Z2502⟩,Z3735⟩,⟨⟨Z647,(R Z5355 u90 90),Z647,Z647⟩,⟨Z1649,Z6580,Z1649,Z1649⟩,⟨(R u56 (R u54 Z2879 54) 56),(R Z7692 u28 28),(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩,(R Z4203 u22 22)⟩,⟨⟨Z800,(R (R (R Z5613 u53 53) u106 106) u117 117),Z800,Z800⟩,⟨Z1919,Z7030,Z1919,Z1919⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7845 u44 44),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R (R Z4659 u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z5050,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u71 Z1158 71),(R (R (R Z5798 u53 53) u107 107) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2334,Z7260,Z2334,Z2334⟩,Z3519⟩,⟨⟨Z460,(R (R Z5224 u22 22) u38 38),Z460,Z460⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6310 u28 28),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2602,(R Z7451 u28 28),Z2602,Z2602⟩,Z3827⟩,⟨⟨Z687,(R (R (R Z5393 u53 53) u90 90) u117 117),Z687,Z687⟩,⟨(R u65 Z1704 65),Z6672,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7729 u44 44),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R (R Z4299 u53 53) u90 90) u117 117)⟩,⟨⟨(R u65 Z849 65),(R (R Z5649 u53 53) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1984 7),Z7115,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z3233 u61 61) u64 64),(R Z4913 u84 84)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5083 u84 84) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1210,Z5837,Z1210,Z1210⟩,⟨Z2407,Z7292,Z2407,Z2407⟩,Z3615⟩,⟨⟨(R u76 (R u68 Z577 68) 76),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨(R Z1547 u90 90),Z6452,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2663 u99 99),(R Z7484 u44 44),(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3875⟩,⟨⟨(R u7 Z720 7),Z5525,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1764 u106 106),Z6915,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 Z2964 121),(R Z7762 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4431 u106 106)⟩,⟨⟨(R Z938 u27 27),Z5682,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2035,(R Z7145 u99 99),Z2035,Z2035⟩,(R Z3315 u120 120),(R (R Z4946 u50 50) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22618 ok22618)
