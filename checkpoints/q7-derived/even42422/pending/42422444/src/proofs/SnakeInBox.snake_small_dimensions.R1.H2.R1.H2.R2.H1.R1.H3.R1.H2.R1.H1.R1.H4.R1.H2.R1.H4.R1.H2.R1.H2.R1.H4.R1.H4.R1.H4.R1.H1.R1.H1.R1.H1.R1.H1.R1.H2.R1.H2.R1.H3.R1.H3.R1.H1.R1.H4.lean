import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s30264 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15033524310) (lf 90117) (lf 90117)) (node (lf 8633913990596238000266) (lf 112162668757044) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1827023) (lf 134702523580428) (lf 1827023) (lf 1827023)) (lf 1153058959936815292)) (node (node (lf 1663115) (lf 105563586281536) (lf 1663115) (lf 1663115)) (node (lf 101717107957927) (lf 119860459126838) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610177917086) (lf 1103509463061299236) (lf 122610177917086) (lf 122610177917086)) (lf 3244331)) (node (node (lf 10134659209) (lf 136351925076026) (lf 10134659209) (lf 10134659209)) (node (lf 864796144299327662) (lf 123158187917376) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 7047274597) (lf 1130531064315183192) (lf 7047274597) (lf 7047274597)) (lf 3391851)) (node (node (lf 158333969637406) (lf 7084369473998944649260) (lf 158333969637406) (lf 158333969637406)) (node (lf 14027399365) (lf 128657491050582) (lf 14027399365) (lf 14027399365)) (node (lf 202317522337872) (lf 7453250302382673575962) (lf 202317522337872) (lf 202317522337872)) (lf 15435874315))) (node (node (node (lf 1335435) (lf 12886179904) (lf 1335435) (lf 1335435)) (node (lf 1062944631225090188) (lf 1026930672914726964) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1008921229322158224) (lf 1103500665894404116) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3293443)) (node (node (lf 385055) (lf 15034171548) (lf 385055) (lf 385055)) (node (lf 12953526455) (lf 1053965470321688630) (lf 12953526455) (lf 12953526455)) (node (lf 7181459523) (lf 1130531060959739942) (lf 7181459523) (lf 7181459523)) (lf 3359031)) (node (node (lf 1269787) (lf 125357748158536) (lf 1269787) (lf 1269787)) (node (lf 6644342851) (lf 119860459274312) (lf 6644342851) (lf 6644342851)) (node (lf 136355080077512) (lf 8560226073697495678984) (lf 136355080077512) (lf 136355080077512)) (lf 3408249)) (node (node (lf 12013887651) (lf 7379562415175108132908) (lf 12013887651) (lf 12013887651)) (node (lf 128107668971721) (lf 1117021365079048298) (lf 128107668971721) (lf 128107668971721)) (node (lf 2056371) (lf 8560172045895129923620) (lf 2056371) (lf 2056371)) (lf 94566456066059))) (node (node (node (lf 4630814725) (lf 112161730035756) (lf 4630814725) (lf 4630814725)) (node (lf 12819226795) (lf 126458870415412) (lf 12819226795) (lf 12819226795)) (node (lf 52232641470487) (lf 1130534358420930582) (lf 52232641470487) (lf 52232641470487)) (lf 3260685)) (node (node (lf 14026940553) (lf 136350985551916) (lf 14026940553) (lf 14026940553)) (node (lf 102816351084699) (lf 918844287629197370) (lf 102816351084699) (lf 102816351084699)) (node (lf 1603336999258325028) (lf 134703329247300) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3522881)) (node (node (lf 8043618171440365453450) (lf 15435874390) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125907571876035) (lf 119860190232648) (lf 125907571876035) (lf 125907571876035)) (node (lf 9224444022773874507946) (lf 8781316788803793485836) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 1277963)) (node (node (lf 1368103) (lf 1035940076024807468) (lf 1368103) (lf 1368103)) (node (lf 8043708269824413548682) (lf 1103463281693196296) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7986798647) (lf 7969903260431649685546) (lf 7986798647) (lf 7986798647)) (lf 100061329932299))) (node (node (node (lf 145136138895364) (lf 100066027814966) (lf 145136138895364) (lf 145136138895364)) (node (lf 3959873587) (lf 981890284097372214) (lf 3959873587) (lf 3959873587)) (node (lf 1126021967331868874) (lf 138000118136864) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3277083)) (node (node (lf 7748434236364146507923) (lf 109963377180726) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356211743) (lf 123157785591866) (lf 35738356211743) (lf 35738356211743)) (node (lf 108203214782563847118798886) (lf 1103496271069052996) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342673)) (node (node (lf 2080595991) (lf 15301853284) (lf 2080595991) (lf 2080595991)) (node (lf 15436677314) (lf 125358956970084) (lf 15436677314) (lf 15436677314)) (node (lf 8523735087) (lf 8560262104693537964044) (lf 8523735087) (lf 8523735087)) (lf 10470014987)) (node (node (lf 90067113590792198824411146) (lf 123156846067756) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062962225558880396) (lf 1130514566271811592) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9445854497302812360888) (lf 7969930296323065118788) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 119859652853767)))) (node (node (node (node (lf 548871) (lf 14630764555) (lf 548871) (lf 548871)) (node (lf 3020251149) (lf 102263037575220) (lf 3020251149) (lf 3020251149)) (node (lf 5436465225) (lf 1103509461450686476) (lf 5436465225) (lf 5436465225)) (lf 1720444884563509310)) (node (node (lf 95118293082253) (lf 123158725361736) (lf 95118293082253) (lf 95118293082253)) (node (lf 101717107859607) (lf 112162400878646) (lf 101717107859607) (lf 101717107859607)) (node (lf 141302345441489) (lf 1130496976098770982) (lf 141302345441489) (lf 141302345441489)) (lf 3457325)) (node (node (lf 14563860617) (lf 12885606464) (lf 14563860617) (lf 14563860617)) (node (lf 860289795624386718) (lf 1117012567241195584) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 66527500755017) (lf 1103512766159634536) (lf 66527500755017) (lf 66527500755017)) (lf 3285391)) (node (node (lf 2885984291) (lf 981884785868062764) (lf 2885984291) (lf 2885984291)) (node (lf 14564335817) (lf 136354475212886) (lf 14564335817) (lf 14564335817)) (node (lf 679987) (lf 104465953177632) (lf 679987) (lf 679987)) (lf 1032203))) (node (node (node (lf 1597603) (lf 1786012) (lf 1597603) (lf 1597603)) (node (lf 1433647) (lf 14631403572) (lf 1433647) (lf 1433647)) (node (lf 5839151171) (lf 1130534358286712852) (lf 5839151171) (lf 5839151171)) (lf 3514795)) (node (node (lf 1302673) (lf 11543150636) (lf 1302673) (lf 1302673)) (node (lf 136352328261814) (lf 1026920779055136822) (lf 136352328261814) (lf 136352328261814)) (node (lf 15369789635) (lf 1103486373719425066) (lf 15369789635) (lf 15369789635)) (lf 3391803)) (node (node (lf 10404224882845061103626) (lf 13422805064) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 15235326147) (lf 1117004871196672072) (lf 15235326147) (lf 15235326147)) (node (lf 1630363545429098570) (lf 666609712812425228) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3506553)) (node (node (lf 29140078338083) (lf 9150449846254446313516) (lf 29140078338083) (lf 29140078338083)) (node (lf 1486230763019452426) (lf 1117018066946818148) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 9224480056518695862450) (lf 855785095410728998) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 13690634247))) (node (node (node (lf 13221568645) (lf 100066027552820) (lf 13221568645) (lf 13221568645)) (node (lf 16040583343) (lf 126452293746740) (lf 16040583343) (lf 16040583343)) (node (lf 8120901719) (lf 1130496975293464602) (lf 8120901719) (lf 8120901719)) (lf 3244303)) (node (node (lf 1812111379) (lf 12885426228) (lf 1812111379) (lf 1812111379)) (node (lf 9224218816401005428890) (lf 9150485882748046737466) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 130307766132901) (lf 134705745166440) (lf 130307766132901) (lf 130307766132901)) (lf 3293509)) (node (node (lf 103914386186381) (lf 15436824678) (lf 103914386186381) (lf 103914386186381)) (node (lf 125907571875973) (lf 8486529204579442917448) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676941) (lf 8559982881516640485388) (lf 15906676941) (lf 15906676941)) (lf 10470121524)) (node (node (lf 10847144912192639614982) (lf 123156845740076) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8634058124478159274122) (lf 134699301470216) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577781943) (lf 972885284000301124) (lf 16577781943) (lf 16577781943)) (lf 900822184887795723))) (node (node (node (lf 9731907717) (lf 864793393506025530) (lf 9731907717) (lf 9731907717)) (node (lf 12550824099) (lf 9150449851752004452406) (lf 12550824099) (lf 12550824099)) (node (lf 9224371956382669815962) (lf 138003205521440) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244321)) (node (node (lf 10537312403) (lf 125356540198966) (lf 10537312403) (lf 10537312403)) (node (lf 69823216672815) (lf 981894682815037504) (lf 69823216672815) (lf 69823216672815)) (node (lf 16040927463) (lf 1103512763743715396) (lf 16040927463) (lf 16040927463)) (lf 3424599)) (node (node (lf 6375596055) (lf 136355146301546) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852101) (lf 14631403646) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411994831) (lf 1044936278552674324) (lf 131407411994831) (lf 131407411994831)) (lf 11543863340)) (node (node (lf 102816082665643) (lf 1116987274044571692) (lf 102816082665643) (lf 102816082665643)) (node (lf 6376005711) (lf 1130522262853320712) (lf 6376005711) (lf 6376005711)) (node (lf 2056427) (lf 8781623070961850581072) (lf 2056427) (lf 2056427)) (lf 105561572507659)))) (node (node (node (node (lf 548883) (lf 15033417739) (lf 548883) (lf 548883)) (node (lf 95119232770189) (lf 1026926274868150324) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085573321) (lf 137998641659924) (lf 123709085573321) (lf 123709085573321)) (lf 17248821441)) (node (node (lf 112710479093893) (lf 1117002669220626504) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015642841239) (lf 1116992771199778870) (lf 105015642841239) (lf 105015642841239)) (node (lf 140752589668560) (lf 1130507971215212582) (lf 140752589668560) (lf 140752589668560)) (lf 3244337)) (node (node (lf 14564139157) (lf 126456722931776) (lf 14564139157) (lf 14564139157)) (node (lf 106115691421881) (lf 123158188245056) (lf 106115691421881) (lf 106115691421881)) (node (lf 8121032777) (lf 7453250292487068925960) (lf 8121032777) (lf 8121032777)) (lf 3441009)) (node (node (lf 3422904355) (lf 7084387488397454164012) (lf 3422904355) (lf 3422904355)) (node (lf 14564270217) (lf 1053968763756265558) (lf 14564270217) (lf 14564270217)) (node (lf 2007251) (lf 1044953867785797664) (lf 2007251) (lf 2007251)) (lf 864785690750451723))) (node (node (node (lf 1409359877) (lf 15704752234) (lf 1409359877) (lf 1409359877)) (node (lf 909359) (lf 14630436916) (lf 909359) (lf 909359)) (node (lf 680005) (lf 1130494776001740822) (lf 680005) (lf 680005)) (lf 3211529)) (node (node (lf 1433739) (lf 109962706092076) (lf 1433739) (lf 1433739)) (node (lf 32439015923739) (lf 1116992771602710582) (lf 32439015923739) (lf 32439015923739)) (node (lf 15504007331) (lf 1103500667370799146) (lf 15504007331) (lf 15504007331)) (lf 3162431)) (node (node (lf 120407060603027) (lf 15302492260) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161633475) (lf 1026930672914841672) (lf 14161633475) (lf 14161633475)) (node (lf 131407546245347) (lf 828743704692031500) (lf 131407546245347) (lf 131407546245347)) (lf 3416479)) (node (node (lf 125905692565667) (lf 981894681472860204) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410416455883) (lf 1117021365481701482) (lf 120410416455883) (lf 120410416455883)) (node (lf 8523817079) (lf 972878685722574886) (lf 8523817079) (lf 8523817079)) (lf 125351036878855))) (node (node (node (lf 11074183301) (lf 13691486260) (lf 11074183301) (lf 11074183301)) (node (lf 532527) (lf 918836590779252790) (lf 532527) (lf 532527)) (node (lf 15101272265) (lf 1130514567479771162) (lf 15101272265) (lf 15101272265)) (lf 3162391)) (node (node (lf 10403094675) (lf 1835060) (lf 10403094675) (lf 10403094675)) (node (lf 12685107357) (lf 1053954475473846330) (lf 12685107357) (lf 12685107357)) (node (lf 9003074085041039229092) (lf 1130511271360757822) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3162443)) (node (node (lf 103364630364300) (lf 15302656100) (lf 103364630364300) (lf 103364630364300)) (node (lf 1026930679425286276) (lf 9150620998433449492552) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1957999) (lf 828753600296828940) (lf 1957999) (lf 1957999)) (lf 102265051504698)) (node (node (lf 127005875364007) (lf 123159933452332) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713566560397) (lf 1103473177297993736) (lf 112713566560397) (lf 112713566560397)) (node (lf 1693419988264484952) (lf 1044949475108126800) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 102260353220619))) (node (node (node (lf 1138699) (lf 1026922980091658298) (lf 1138699) (lf 1138699)) (node (lf 1387137825643986964) (lf 981894682143948854) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1576312102153994270) (lf 1130494776941264932) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3309861)) (node (node (lf 47832447049751) (lf 105565599039546) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115691405495) (lf 112163071639616) (lf 106115691405495) (lf 106115691405495)) (node (lf 15638257831) (lf 1130525565817438282) (lf 15638257831) (lf 15638257831)) (lf 3375461)) (node (node (lf 14966579355) (lf 837764092583641132) (lf 14966579355) (lf 14966579355)) (node (lf 48933166948361) (lf 15034056830) (lf 48933166948361) (lf 48933166948361)) (node (lf 1076488969238724782) (lf 828753600967917590) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 12482723851)) (node (node (lf 129205167038635) (lf 100061329932340) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449862223) (lf 1130531058946473992) (lf 7449862223) (lf 7449862223)) (lf 2056429) (lf 13691347030)))) (node (node (node (node (lf 1204357) (lf 11544002604) (lf 1204357) (lf 1204357)) (node (lf 103915460010125) (lf 112163608395828) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085524113) (lf 1130496974890811412) (lf 123709085524113) (lf 123709085524113)) (lf 3219847)) (node (node (lf 7526974222789667537028) (lf 128656551936106) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9076653869361651925158) (lf 1053962171786805302) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7181475939) (lf 1130517866820010022) (lf 7181475939) (lf 7181475939)) (lf 3391797)) (node (node (lf 118759605059732) (lf 13691846728) (lf 118759605059732) (lf 118759605059732)) (node (lf 140750441922748) (lf 9150639008433912496192) (lf 140750441922748) (lf 140750441922748)) (node (lf 136904835915977) (lf 7674728314962298044424) (lf 136904835915977) (lf 136904835915977)) (lf 3391859)) (node (node (lf 15235063971) (lf 8412553061706957799468) (lf 15235063971) (lf 15235063971)) (node (lf 114912455598217) (lf 126458871365734) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023635) (lf 855785095276511268) (lf 2023635) (lf 2023635)) (lf 119858310512651))) (node (node (node (lf 2483134469) (lf 819749700650844204) (lf 2483134469) (lf 2483134469)) (node (lf 4228243495) (lf 15034171444) (lf 4228243495) (lf 4228243495)) (node (lf 5973254165) (lf 1130507970141470742) (lf 5973254165) (lf 5973254165)) (lf 3326217)) (node (node (lf 1695919) (lf 15033794604) (lf 1695919) (lf 1695919)) (node (lf 1414162721943142426) (lf 1008911882130030650) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 57731139018789) (lf 1130531061228175402) (lf 57731139018789) (lf 57731139018789)) (lf 3350935)) (node (node (lf 120409073868947) (lf 1671294) (lf 120409073868947) (lf 120409073868947)) (node (lf 6778593349) (lf 1026940575230492744) (lf 6778593349) (lf 6778593349)) (node (lf 9224444023324234498250) (lf 7674512144379207122956) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3441023)) (node (node (lf 1026915284114751620) (lf 900814491930394668) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129207314784459) (lf 9150639028225121796196) (lf 129207314784459) (lf 129207314784459)) (node (lf 8523800679) (lf 8560262118987189125158) (lf 8523800679) (lf 8523800679)) (lf 864791188308672519))) (node (node (node (lf 73735) (lf 837769596718497846) (lf 73735) (lf 73735)) (node (lf 3691421747) (lf 8412553067204515938358) (lf 3691421747) (lf 3691421747)) (node (lf 122610245066955) (lf 137999715434528) (lf 122610245066955) (lf 122610245066955)) (lf 3326231)) (node (node (lf 12013723795) (lf 16643981364) (lf 12013723795) (lf 12013723795)) (node (lf 864795044787617948) (lf 1053962172055240762) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1892455) (lf 1130525565012131902) (lf 1892455) (lf 1892455)) (lf 3342667)) (node (node (lf 2214846491) (lf 1835134) (lf 2214846491) (lf 2214846491)) (node (lf 15503794371) (lf 126457528238166) (lf 15503794371) (lf 15503794371)) (node (lf 7449960495) (lf 1044936278015803404) (lf 7449960495) (lf 7449960495)) (lf 14631010315)) (node (node (lf 126456052433063) (lf 119858311184428) (lf 126456052433063) (lf 126456052433063)) (node (lf 130306155323533) (lf 138001058430984) (lf 130306155323533) (lf 130306155323533)) (node (lf 141303956300009) (lf 1071984267011932264) (lf 141303956300009) (lf 141303956300009)) (lf 102263037575179))) (node (node (node (lf 614411) (lf 112163072213056) (lf 614411) (lf 614411)) (node (lf 11437512784544503578662) (lf 8633977046484216512566) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123160269373646) (lf 1130514568150859812) (lf 123160269373646) (lf 123160269373646)) (lf 3260711)) (node (node (lf 84023517546408279781031942) (lf 15033909306) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691372703) (lf 1035940077366984768) (lf 106115691372703) (lf 106115691372703)) (node (lf 16040911015) (lf 1103509466014089296) (lf 16040911015) (lf 16040911015)) (lf 3539301)) (node (node (lf 999903581552459926) (lf 1053936877918650412) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57729796874249) (lf 128656551690346) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944145) (lf 8781532967083465801750) (lf 7449944145) (lf 7449944145)) (lf 1671179)) (node (node (lf 129205167022243) (lf 1116992771199516724) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040730831) (lf 1130484879725854732) (lf 16040730831) (lf 16040730831)) (lf 2105533) (lf 125358016593931))))) (node (node (node (node (node (lf 155653) (lf 8456421387) (lf 155653) (lf 155653)) (node (lf 8633913991695749628042) (lf 119859250151476) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1958095) (lf 1130507969470382092) (lf 1958095) (lf 1958095)) (lf 69826438225983)) (node (node (lf 1155085) (lf 112163609083976) (lf 1155085) (lf 1155085)) (node (lf 101717107957911) (lf 123158994010166) (lf 101717107957911) (lf 101717107957911)) (node (lf 123710025179345) (lf 1103512761596231716) (lf 123710025179345) (lf 123710025179345)) (lf 3260715)) (node (node (lf 12416376981) (lf 12483280954) (lf 12416376981) (lf 12416376981)) (node (lf 864796144299327646) (lf 105561572687936) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 66527500755045) (lf 1103512765085892696) (lf 66527500755045) (lf 66527500755045)) (lf 3441003)) (node (node (lf 19327877153) (lf 7379517379178834346028) (lf 19327877153) (lf 19327877153)) (node (lf 14564270277) (lf 136354072559702) (lf 14564270277) (lf 14564270277)) (node (lf 974947) (lf 1044936278955327514) (lf 974947) (lf 974947)) (lf 15704342539))) (node (node (node (lf 1597579) (lf 13423050824) (lf 1597579) (lf 1597579)) (node (lf 1062952877763674252) (lf 1035937872303685684) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1008921229187940496) (lf 1103509461987557396) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3318163)) (node (node (lf 647215) (lf 1053967667600113764) (lf 647215) (lf 647215)) (node (lf 136902151184567) (lf 1117015865104990262) (lf 136902151184567) (lf 136902151184567)) (node (lf 7181459491) (lf 1103512761730449446) (lf 7181459491) (lf 7181459491)) (lf 3424567)) (node (node (lf 10404224882845061103626) (lf 126457259802696) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1614019) (lf 123158994157640) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 8560262102494514708488) (lf 1925227) (lf 1925227)) (lf 3424633)) (node (node (lf 15235113123) (lf 981890283426283564) (lf 15235113123) (lf 15235113123)) (node (lf 128107132035209) (lf 128657491214442) (lf 128107132035209) (lf 128107132035209)) (node (lf 1859795) (lf 8560262117887677497380) (lf 1859795) (lf 1859795)) (lf 100059182432267))) (node (node (node (lf 9463472261) (lf 119858311430188) (lf 9463472261) (lf 9463472261)) (node (lf 16040452267) (lf 136354475212852) (lf 16040452267) (lf 16040452267)) (node (lf 12618104422856315822162) (lf 137999044313114) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3326221)) (node (node (lf 114358941221000) (lf 11543756844) (lf 114358941221000) (lf 114358941221000)) (node (lf 9224227824150620029098) (lf 981894682412384314) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1603338648727093284) (lf 138002266783818) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3547567)) (node (node (lf 8043618172539877081226) (lf 1032278) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125907840311491) (lf 1053965471529648200) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906726117) (lf 6125012663782550487052) (lf 15906726117) (lf 15906726117)) (lf 1278091)) (node (node (lf 56628540137507) (lf 1053954474534322220) (lf 56628540137507) (lf 56628540137507)) (node (lf 8634004080183119200394) (lf 1103464381204840456) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7986667575) (lf 882809992917844030) (lf 7986667575) (lf 7986667575)) (lf 119858981683211))) (node (node (node (lf 1188989884648439812) (lf 1026920781068402742) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12550856883) (lf 1008911881861595190) (lf 12550856883) (lf 12550856883)) (node (lf 1126021967331868826) (lf 138001460477984) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3326235)) (node (node (lf 1220629) (lf 13691699254) (lf 1220629) (lf 1220629)) (node (lf 69823350956087) (lf 1026922978078392378) (lf 69823350956087) (lf 69823350956087)) (node (lf 131407277777123) (lf 1103500669115629636) (lf 131407277777123) (lf 131407277777123)) (lf 3391829)) (node (node (lf 4228112411) (lf 128658296356966) (lf 4228112411) (lf 4228112411)) (node (lf 15436726472) (lf 126458468597862) (lf 15436726472) (lf 15436726472)) (node (lf 69826438324327) (lf 8781325800401094754324) (lf 69826438324327) (lf 69826438324327)) (lf 10470121598)) (node (node (lf 90068884478223274941366282) (lf 1026915281496997932) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062963875027648652) (lf 1103496267042521096) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 9445854497302812229816) (lf 8560226106682844512324) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 119859652853771)))) (node (node (node (node (lf 155659) (lf 125359358771211) (lf 155659) (lf 155659)) (node (lf 3020201997) (lf 900825483422728244) (lf 3020201997) (lf 3020201997)) (node (lf 184723389923400) (lf 1103512759985618956) (lf 184723389923400) (lf 184723389923400)) (lf 1720444884026638398)) (node (node (lf 112710479126669) (lf 1026930676673052744) (lf 112710479126669) (lf 112710479126669)) (node (lf 135802102669479) (lf 119858981945398) (lf 135802102669479) (lf 135802102669479)) (node (lf 1153045214564909264) (lf 134702523793446) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3522861)) (node (node (lf 14564139159) (lf 14631305280) (lf 14564139159) (lf 14564139159)) (node (lf 1581121) (lf 119859653361728) (lf 1581121) (lf 1581121)) (node (lf 8121032805) (lf 5460866824533992112136) (lf 8121032805) (lf 8121032805)) (lf 3309935)) (node (node (lf 3422855203) (lf 8412535047308448284716) (lf 3422855203) (lf 3422855203)) (node (lf 15638077641) (lf 15033417814) (lf 15638077641) (lf 15638077641)) (node (lf 1666396739890462770) (lf 118759604551712) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 94561490010123))) (node (node (node (lf 873787397950750852) (lf 1835164) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 385067) (lf 15034056756) (lf 385067) (lf 385067)) (node (lf 14698569923) (lf 1130488178931875862) (lf 14698569923) (lf 14698569923)) (lf 3547567)) (node (node (lf 1433745) (lf 100067101294636) (lf 1433745) (lf 1433745)) (node (lf 1531963) (lf 1035927978309894198) (lf 1531963) (lf 1531963)) (node (lf 15369789603) (lf 1130507971483648042) (lf 15369789603) (lf 15369789603)) (lf 3440955)) (node (node (lf 102815008792731) (lf 1671254) (lf 102815008792731) (lf 102815008792731)) (node (lf 1663171) (lf 112163608838216) (lf 1663171) (lf 1663171)) (node (lf 1630363545429098538) (lf 6051198665889813790732) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3539321)) (node (node (lf 55528894275619) (lf 864785694911365164) (lf 55528894275619) (lf 55528894275619)) (node (lf 1486246156383641610) (lf 125359358984292) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 2040053) (lf 882806693175001126) (lf 2040053) (lf 2040053)) (lf 13690634251))) (node (node (node (lf 10000375941) (lf 102265050841140) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664260774) (lf 1117021358502264884) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 66526426882121) (lf 138001058578458) (lf 66526426882121) (lf 66526426882121)) (lf 3260687)) (node (node (lf 1812127763) (lf 13422362676) (lf 1812127763) (lf 1812127763)) (node (lf 9224227823600260169882) (lf 900822188511789114) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 128108474179749) (lf 138004280049768) (lf 128108474179749) (lf 128108474179749)) (lf 3342661)) (node (node (lf 103914386137229) (lf 15705260138) (lf 103914386137229) (lf 103914386137229)) (node (lf 125907840311429) (lf 8634103157169387765832) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676909) (lf 8781343810401557757964) (lf 15906676909) (lf 15906676909)) (lf 100066027552775)) (node (node (lf 10847144912193109417990) (lf 1053936877918928940) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912724082885) (lf 137997836353544) (lf 114912724082885) (lf 114912724082885)) (node (lf 136356019617974) (lf 1044942878038360132) (lf 136356019617974) (lf 136356019617974)) (lf 112162668756999))) (node (node (node (lf 13490004101) (lf 900822190525055034) (lf 13490004101) (lf 13490004101)) (node (lf 12550824083) (lf 864791192469504054) (lf 12550824083) (lf 12550824083)) (node (lf 1826911) (lf 138003608223776) (lf 1826911) (lf 1826911)) (lf 3277089)) (node (node (lf 10537312389) (lf 126456051843126) (lf 10537312389) (lf 10537312389)) (node (lf 69823216672799) (lf 8412616123096857378880) (lf 69823216672799) (lf 69823216672799)) (node (lf 131407277777063) (lf 1130534361507938372) (lf 131407277777063) (lf 131407277777063)) (lf 3211615)) (node (node (lf 6375858207) (lf 15704506474) (lf 6375858207) (lf 6375858207)) (node (lf 57729796874309) (lf 125359359623268) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407411994799) (lf 8560145015501272629268) (lf 131407411994799) (lf 131407411994799)) (lf 425995)) (node (node (lf 129204361732267) (lf 864791188308672564) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449747535) (lf 1103503963624030216) (lf 7449747535) (lf 7449747535)) (node (lf 2056411) (lf 8560289168072744091736) (lf 2056411) (lf 2056411)) (lf 112163608395783)))) (node (node (node (node (lf 548899) (lf 1053967664244621323) (lf 548899) (lf 548899)) (node (lf 130303739125925) (lf 1053947873035026484) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085556937) (lf 1103473178103300116) (lf 123709085556937) (lf 123709085556937)) (lf 141303889002688)) (node (node (lf 112711552835717) (lf 109961632792648) (lf 112711552835717) (lf 112711552835717)) (node (lf 100617327796375) (lf 100064014549046) (lf 100617327796375) (lf 100617327796375)) (node (lf 140752589619408) (lf 1103489671985922086) (lf 140752589619408) (lf 140752589619408)) (lf 3260721)) (node (node (lf 14564139145) (lf 128655746220096) (lf 14564139145) (lf 14564139145)) (node (lf 141300197744825) (lf 8634103152771341254720) (lf 141300197744825) (lf 141300197744825)) (node (lf 13282196222757368004680) (lf 855785093397463048) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3457393)) (node (node (lf 11208532131) (lf 7379535393577343860780) (lf 11208532131) (lf 11208532131)) (node (lf 15638012041) (lf 126452293746774) (lf 15638012041) (lf 15638012041)) (node (lf 2007219) (lf 828753601907441700) (lf 2007219) (lf 2007219)) (lf 112161729118219))) (node (node (node (lf 2483101701) (lf 16644276344) (lf 2483101701) (lf 2483101701)) (node (lf 3154468903) (lf 15033090100) (lf 3154468903) (lf 3154468903)) (node (lf 679957) (lf 1103475377260806166) (lf 679957) (lf 679957)) (lf 3227913)) (node (node (lf 1695883) (lf 13691617324) (lf 1695883) (lf 1695883)) (node (lf 1414164371814629418) (lf 918839889582620730) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15772442819) (lf 1103503965905731626) (lf 15772442819) (lf 15772442819)) (lf 3244351)) (node (node (lf 120409073885339) (lf 15436709990) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235375299) (lf 1053952271081717832) (lf 15235375299) (lf 15235375299)) (node (lf 131407411962027) (lf 7010429357724455305228) (lf 131407411962027) (lf 131407411962027)) (lf 3359103)) (node (node (lf 125905692565637) (lf 1008916279237083180) (lf 125905692565637) (lf 125905692565637)) (node (lf 129206509478091) (lf 128657893867626) (lf 129206509478091) (lf 129206509478091)) (node (lf 8121147495) (lf 999900283486847014) (lf 8121147495) (lf 8121147495)) (lf 125351036878859))) (node (node (node (lf 13221666949) (lf 14631010356) (lf 13221666949) (lf 13221666949)) (node (lf 532525) (lf 837769592020877366) (lf 532525) (lf 532525)) (node (lf 16711950553) (lf 1130525562596212762) (lf 16711950553) (lf 16711950553)) (lf 3227927)) (node (node (lf 12013707411) (lf 15301640244) (lf 12013707411) (lf 12013707411)) (node (lf 12953559213) (lf 112162669314106) (lf 12953559213) (lf 12953559213)) (node (lf 9003056068993060733092) (lf 1130514569895690302) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3195211)) (node (node (lf 846763051944411276) (lf 15436873830) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1026932878448541828) (lf 9150639012831959007304) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449960551) (lf 7453250294686092181516) (lf 7449960551) (lf 7449960551)) (lf 109961632350219)) (node (node (lf 100067236438178) (lf 1026940573351444524) (lf 100067236438178) (lf 100067236438178)) (node (lf 130305886871693) (lf 1130494775062216712) (lf 130305886871693) (lf 130305886871693)) (node (lf 206716307161192) (lf 1044953873154637912) (lf 206716307161192) (lf 206716307161192)) (lf 119859250151435))) (node (node (node (lf 106507) (lf 1053944577855930426) (lf 106507) (lf 106507)) (node (lf 169328347742228) (lf 1008916279908171830) (lf 169328347742228) (lf 169328347742228)) (node (lf 1576329145188204574) (lf 1130496975964553252) (lf 1576329145188204574) (lf 1576329145188204574)) (lf 3162407)) (node (node (lf 10256632915856606773254) (lf 109963645616186) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691405487) (lf 119860459208768) (lf 106115691405487) (lf 106115691405487)) (node (lf 16040911075) (lf 1103509465611436106) (lf 16040911075) (lf 16040911075)) (lf 3391845)) (node (node (lf 12819095703) (lf 900814488306352172) (lf 12819095703) (lf 12819095703)) (node (lf 57729259970569) (lf 1053967670821339236) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407344681134) (lf 1044936278686892054) (lf 131407344681134) (lf 131407344681134)) (lf 12885426187)) (node (node (lf 102816082649251) (lf 119858981683252) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027448523) (lf 1103512759717183496) (lf 14027448523) (lf 14027448523)) (lf 2056381) (lf 14631403527)))) (node (node (node (node (lf 1335429) (lf 1278004) (lf 1335429) (lf 1335429)) (node (lf 130303739076749) (lf 109956934729780) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008921229322191048) (lf 1130507970007253012) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3227907)) (node (node (lf 7527046280383705464964) (lf 13691486334) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9076653869361651925142) (lf 1117012566570106934) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6778806339) (lf 1103500667102363686) (lf 6778806339) (lf 6778806339)) (lf 3424565)) (node (node (lf 972878684649324680) (lf 13422477384) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 140750441922744) (lf 1053947874377547840) (lf 140750441922744) (lf 140750441922744)) (node (lf 136904835899593) (lf 7969876220142187741192) (lf 136904835899593) (lf 136904835899593)) (lf 3424627)) (node (node (lf 11476983971) (lf 8633913990591875072044) (lf 11476983971) (lf 11476983971)) (node (lf 128107668906181) (lf 128657894621290) (lf 128107668906181) (lf 128107668906181)) (node (lf 2023603) (lf 909828290805055524) (lf 2023603) (lf 2023603)) (lf 1026915279751708683))) (node (node (node (lf 4630618117) (lf 837764099160358956) (lf 4630618117) (lf 4630618117)) (node (lf 7449468967) (lf 128657491050548) (lf 7449468967) (lf 7449468967)) (node (lf 565269) (lf 1130514567211335702) (lf 565269) (lf 565269)) (lf 3178765)) (node (node (lf 927837191354318986) (lf 125355869110316) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 11584834533905444192282) (lf 8412580091001303466042) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1603338648727339076) (lf 1130534359763107882) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3375425)) (node (node (lf 6862900449933387776138) (lf 1785942) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 6778560517) (lf 1035947774485250120) (lf 6778560517) (lf 6778560517)) (node (lf 9224444023324234498218) (lf 7969660049559096819724) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3473791)) (node (node (lf 125355399856260) (lf 119860459044908) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410416439491) (lf 1053967665586847844) (lf 120410416439491) (lf 120410416439491)) (node (lf 8523800663) (lf 1044936280029069354) (lf 8523800663) (lf 8523800663)) (lf 864791188308672523))) (node (node (node (lf 188423) (lf 864791194482769974) (lf 188423) (lf 188423)) (node (lf 3959857203) (lf 8633913996089433210934) (lf 3959857203) (lf 3959857203)) (node (lf 122610245066907) (lf 134701314785312) (lf 122610245066907) (lf 122610245066907)) (lf 3162395)) (node (node (lf 14161207443) (lf 1032244) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 119859250708538) (lf 1564735) (lf 1564735)) (node (lf 61029942616103) (lf 1103509464806129726) (lf 61029942616103) (lf 61029942616103)) (lf 3178833)) (node (node (lf 2214846487) (lf 126459138850916) (lf 2214846487) (lf 2214846487)) (node (lf 15503843529) (lf 128656551526486) (lf 15503843529) (lf 15503843529)) (node (lf 8523735143) (lf 7453340366678639755276) (lf 8523735143) (lf 8523735143)) (lf 15033663627)) (node (node (lf 1035927981531652258) (lf 1035951071141085228) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 130305886822541) (lf 1103486371437723656) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303956185273) (lf 7969876249829001691198) (lf 141303956185273) (lf 141303956185273)) (lf 900825483422728203))) (node (node (node (lf 1155211) (lf 119859653607488) (lf 1155211) (lf 1155211)) (node (lf 11437512784544503578646) (lf 9150485880549023481910) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123160269373598) (lf 1103496268921569316) (lf 123160269373598) (lf 123160269373598)) (lf 3309863)) (node (node (lf 12282159251) (lf 125356808634426) (lf 12282159251) (lf 12282159251)) (node (lf 105015911309487) (lf 1053954475876499520) (lf 105015911309487) (lf 105015911309487)) (node (lf 16577781927) (lf 1103512764549021776) (lf 16577781927) (lf 16577781927)) (lf 3457383)) (node (node (lf 158333969637406) (lf 1116987273641361452) (lf 158333969637406) (lf 158333969637406)) (node (lf 57730333745161) (lf 136353133084792) (lf 57730333745161) (lf 57730333745161)) (node (lf 909417) (lf 8560262110191096102934) (lf 909417) (lf 909417)) (lf 1835015)) (node (node (lf 6862972516324592599178) (lf 100064014286900) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695947) (lf 1130493675819008012) (lf 1695947) (lf 1695947)) (lf 2007277) (lf 128656551526411))))) (node (node (node (node (node (lf 286725) (lf 125358956118027) (lf 286725) (lf 286725)) (node (lf 1417261) (lf 123157785034804) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 1130514566540247052) (lf 16040845519) (lf 16040845519)) (lf 1720444884563640414)) (node (node (lf 1206988890263601156) (lf 109961632464968) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 105015777091751) (lf 1026932877441138742) (lf 105015777091751) (lf 105015777091751)) (node (lf 141302345490649) (lf 1130534359360454692) (lf 141302345490649) (lf 141302345490649)) (lf 3309867)) (node (node (lf 14563860629) (lf 109964048269376) (lf 14563860629) (lf 14563860629)) (node (lf 864796144299262110) (lf 123159933616192) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 8121032807) (lf 1103509466953613406) (lf 8121032807) (lf 8121032807)) (lf 3457387)) (node (node (lf 1335331) (lf 918834391084875820) (lf 1335331) (lf 1335331)) (node (lf 15638012101) (lf 14630764630) (lf 15638012101) (lf 15638012101)) (node (lf 974899) (lf 101166210138144) (lf 974899) (lf 974899)) (lf 16643981323))) (node (node (node (lf 1335443) (lf 1671324) (lf 1335443) (lf 1335443)) (node (lf 8707709974640019669132) (lf 1117002666804314164) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 1130531059751780372) (lf 1728595) (lf 1728595)) (lf 3449251)) (node (node (lf 9961593105864873558022) (lf 125354795581540) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 16711622839) (lf 123157517156406) (lf 16711622839) (lf 16711622839)) (node (lf 15504023779) (lf 1130534359494672422) (lf 15504023779) (lf 15504023779)) (lf 3522871)) (node (node (lf 1270031589404983306) (lf 128656283091016) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 13624713411) (lf 1026932878649098312) (lf 13624713411) (lf 13624713411)) (node (lf 61030076604459) (lf 5534689831825006821388) (lf 61030076604459) (lf 61030076604459)) (lf 3449251)) (node (node (lf 8338730055520019054755) (lf 8486367059599694495788) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8560262142083443753096) (lf 136354072608888) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1859763) (lf 8781695104366632828964) (lf 1859763) (lf 1859763)) (lf 102258474123275))) (node (node (node (lf 10000343173) (lf 1053936881274535980) (lf 10000343173) (lf 10000343173)) (node (lf 12819226791) (lf 15033417780) (lf 12819226791) (lf 12819226791)) (node (lf 1777753) (lf 1130493676758532122) (lf 1777753) (lf 1777753)) (lf 3162383)) (node (node (lf 1204243) (lf 12214255668) (lf 1204243) (lf 1204243)) (node (lf 9224227824150620029082) (lf 1008916280176607290) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 128108474425541) (lf 138002669437008) (lf 128108474425541) (lf 128108474425541)) (lf 3195205)) (node (node (lf 86322065875085) (lf 1835226) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840344261) (lf 1117015866312949832) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906726093) (lf 6272586616372495335436) (lf 15906726093) (lf 15906726093)) (lf 94568469331979)) (node (node (lf 10846928735012479320070) (lf 112161729789996) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8634058124478226456714) (lf 1130485978969063432) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16712130791) (lf 972881985465417790) (lf 16712130791) (lf 16712130791)) (lf 1026920777309929483))) (node (node (node (lf 1188989884648439812) (lf 1053942378832674870) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12282388643) (lf 8412580088802280210486) (lf 12282388643) (lf 12282388643)) (node (lf 1126021967331803290) (lf 138002265882656) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3178785)) (node (node (lf 3556941843) (lf 14631223350) (lf 3556941843) (lf 3556941843)) (node (lf 34638576148527) (lf 918844288031850560) (lf 34638576148527) (lf 34638576148527)) (node (lf 15638257891) (lf 1103509465208782916) (lf 15638257891) (lf 15638257891)) (lf 3490133)) (node (node (lf 6375596059) (lf 136354877866086) (lf 6375596059) (lf 6375596059)) (node (lf 15436726466) (lf 128657491853418) (lf 15436726466) (lf 15436726466)) (node (lf 61030076833871) (lf 828753600833699860) (lf 61030076833871) (lf 61030076833871)) (lf 11543085063)) (node (node (lf 90068884532267569981440010) (lf 9150638997438796218412) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 1130517864806744072) (lf 1695823) (lf 1695823)) (node (lf 9187586568371679461560) (lf 8560262135479863541828) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 1026926274868150283)))) (node (node (node (node (lf 286731) (lf 125359359090788) (lf 286731) (lf 286731)) (node (lf 1351104630041640972) (lf 112163071459380) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912858317001) (lf 1130534357749841932) (lf 114912858317001) (lf 114912858317001)) (lf 17249018081)) (node (node (lf 112711552868493) (lf 1035937875927810120) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802102669463) (lf 123157516828726) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709958062288) (lf 138001058676774) (lf 123709958062288) (lf 123709958062288)) (lf 3178801)) (node (node (lf 12416360585) (lf 15033958464) (lf 12416360585) (lf 12416360585)) (node (lf 4362592289) (lf 1053965470992777280) (lf 4362592289) (lf 4362592289)) (node (lf 7047258185) (lf 7453115184498247565320) (lf 7047258185) (lf 7047258185)) (lf 3375473)) (node (node (lf 2886000675) (lf 8633895976193365557292) (lf 2886000675) (lf 2886000675)) (node (lf 14027399305) (lf 1053967664244621398) (lf 14027399305) (lf 14027399305)) (node (lf 2023669) (lf 127555697704992) (lf 2023669) (lf 2023669)) (lf 819749693805658123))) (node (node (node (lf 1089541) (lf 15302099044) (lf 1089541) (lf 1089541)) (node (lf 385063) (lf 126457528238132) (lf 385063) (lf 385063)) (node (lf 14698569875) (lf 137998775877654) (lf 14698569875) (lf 14698569875)) (lf 3383707)) (node (node (lf 1695889) (lf 102266124582956) (lf 1695889) (lf 1695889)) (node (lf 34638576115755) (lf 9150639002936354357302) (lf 34638576115755) (lf 34638576115755)) (node (lf 15772475619) (lf 1130514568553513002) (lf 15772475619) (lf 15772475619)) (lf 3473723)) (node (node (lf 120407194837147) (lf 1786060) (lf 120407194837147) (lf 120407194837147)) (node (lf 1728707) (lf 119860189904968) (lf 1728707) (lf 1728707)) (node (lf 1630363545428901930) (lf 6124985642184786214924) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3187075)) (node (node (lf 55528894341157) (lf 918844286689673260) (lf 55528894341157) (lf 55528894341157)) (node (lf 12175328513094792527882) (lf 1053968771675144294) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2007269) (lf 909828290939273254) (lf 2007269) (lf 2007269)) (lf 13691346996))) (node (node (node (lf 11074117765) (lf 105563585773620) (lf 11074117765) (lf 11074117765)) (node (lf 4362461229) (lf 136347898544180) (lf 4362461229) (lf 4362461229)) (node (lf 8120901705) (lf 1130507970409906202) (lf 8120901705) (lf 8120901705)) (lf 3293455)) (node (node (lf 5570224147) (lf 1671220) (lf 5570224147) (lf 5570224147)) (node (lf 12953559227) (lf 1026932877709574202) (lf 12953559227) (lf 12953559227)) (node (lf 130307497435301) (lf 134706147819630) (lf 130307497435301) (lf 130307497435301)) (lf 3424585)) (node (node (lf 86321998758028) (lf 16644784248) (lf 86321998758028) (lf 86321998758028)) (node (lf 1026932878649893058) (lf 9150611991234194735176) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15906480301) (lf 909804095509102604) (lf 15906480301) (lf 15906480301)) (lf 100066028249142)) (node (node (lf 88859811120685952352403462) (lf 1116987273641639980) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130306155323595) (lf 1103472077786349576) (lf 130306155323595) (lf 130306155323595)) (node (lf 2039929) (lf 1044946176573243466) (lf 2039929) (lf 2039929)) (lf 112162668757003))) (node (node (node (lf 13490069641) (lf 112162669559866) (lf 13490069641) (lf 13490069641)) (node (lf 169328347856932) (lf 918844287360761910) (lf 169328347856932) (lf 169328347856932)) (node (lf 69825364418639) (lf 134705744511008) (lf 69825364418639) (lf 69825364418639)) (lf 3326241)) (node (node (lf 85771907383428) (lf 128655075131446) (lf 85771907383428) (lf 85771907383428)) (node (lf 96111964126363120197550110) (lf 8486403099391829803072) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16577798375) (lf 1103500669518282826) (lf 16577798375) (lf 16577798375)) (lf 3277151)) (node (node (lf 10671579287) (lf 16644030584) (lf 10671579287) (lf 10671579287)) (node (lf 44535120437257) (lf 128657894506602) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407344877774) (lf 8560262109091584475156) (lf 131407344877774) (lf 131407344877774)) (lf 1138740)) (node (node (lf 102815948431523) (lf 900819985864507444) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989323) (lf 1130525561388253192) (lf 6375989323) (lf 6375989323)) (node (lf 2056379) (lf 8781695132953935151192) (lf 2056379) (lf 2056379)) (lf 112163608395787)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125352782102539) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915460059277) (lf 1116998268757737524) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724066449) (lf 1130494775867523092) (lf 114912724066449) (lf 114912724066449)) (lf 3187075)) (node (node (lf 112711552966797) (lf 14631403676) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015642742935) (lf 123159933534262) (lf 105015642742935) (lf 105015642742935)) (node (lf 1859683) (lf 1130514568285077542) (lf 1859683) (lf 1859683)) (lf 3309873)) (node (node (lf 101165137297544) (lf 136352327729216) (lf 101165137297544) (lf 101165137297544)) (node (lf 106115624304824) (lf 1026926276613275712) (lf 106115624304824) (lf 106115624304824)) (node (lf 136904835916005) (lf 972878683709308936) (lf 136904835916005) (lf 136904835916005)) (lf 3482023)) (node (node (lf 11476967587) (lf 918836590108164140) (lf 11476967587) (lf 11476967587)) (node (lf 119311039013061) (lf 128651317035094) (lf 119311039013061) (lf 119311039013061)) (node (lf 2056439) (lf 828755800930730020) (lf 2056439) (lf 2056439)) (lf 94563771711499))) (node (node (node (lf 4630585349) (lf 1278078) (lf 4630585349) (lf 4630585349)) (node (lf 4228243499) (lf 136347495612468) (lf 4228243499) (lf 4228243499)) (node (lf 729157) (lf 1130496975025029142) (lf 729157) (lf 729157)) (lf 3260681)) (node (node (lf 1433759) (lf 11543429164) (lf 1433759) (lf 1433759)) (node (lf 1414164371814629402) (lf 864793388808405050) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15772442787) (lf 1130525563669954602) (lf 15772442787) (lf 15772442787)) (lf 3277119)) (node (node (lf 120407194820755) (lf 15705145450) (lf 120407194820755) (lf 120407194820755)) (node (lf 1613893) (lf 1117002666804428872) (lf 1613893) (lf 1613893)) (node (lf 131407411765419) (lf 7231790286609372577804) (lf 131407411765419) (lf 131407411765419)) (lf 3383707)) (node (node (lf 94569074278532) (lf 8412616112101741101100) (lf 94569074278532) (lf 94569074278532)) (node (lf 120410282221763) (lf 136354475262072) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121147479) (lf 1044936279760633894) (lf 8121147479) (lf 8121147479)) (lf 8456142859))) (node (node (node (lf 13221798021) (lf 126454307012660) (lf 13221798021) (lf 13221798021)) (node (lf 167130062766124) (lf 981886985562439734) (lf 167130062766124) (lf 167130062766124)) (node (lf 16711885001) (lf 1103509462390210586) (lf 16711885001) (lf 16711885001)) (lf 3277079)) (node (node (lf 14161191059) (lf 15435874356) (lf 14161191059) (lf 14161191059)) (node (lf 12953559197) (lf 102263037804602) (lf 12953559197) (lf 12953559197)) (node (lf 9003074083391570215076) (lf 1130517868430622782) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244363)) (node (node (lf 103364630315148) (lf 15705309290) (lf 103364630315148) (lf 103364630315148)) (node (lf 1026932878649892996) (lf 1117002667207360584) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8523735147) (lf 7969759128750899150860) (lf 8523735147) (lf 8523735147)) (lf 13691486219)) (node (node (lf 126455515504802) (lf 1053962171115716652) (lf 126455515504802) (lf 126455515504802)) (node (lf 130306155323589) (lf 1130496974085505032) (lf 130306155323589) (lf 130306155323589)) (node (lf 206716307161176) (lf 1071975470918910040) (lf 206716307161176) (lf 206716307161176)) (lf 1026922976333217803))) (node (node (node (lf 221195) (lf 102265051398202) (lf 221195) (lf 221195)) (node (lf 1499191) (lf 8412616117599299239990) (lf 1499191) (lf 1499191)) (node (lf 123710025195727) (lf 134702523777060) (lf 123710025195727) (lf 123710025195727)) (lf 3211559)) (node (node (lf 10256777031044682629126) (lf 13691732026) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115691405471) (lf 123158994092096) (lf 106115691405471) (lf 106115691405471)) (node (lf 15504007335) (lf 1130534361910591562) (lf 15504007335) (lf 15504007335)) (lf 3424613)) (node (node (lf 14966579351) (lf 112161729183788) (lf 14966579351) (lf 14966579351)) (node (lf 57730333810761) (lf 1117018065604640868) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407076245678) (lf 8560145016600784257046) (lf 131407076245678) (lf 131407076245678)) (lf 12886040640)) (node (node (lf 129204361715875) (lf 123157516566580) (lf 129204361715875) (lf 129204361715875)) (node (lf 1712335) (lf 1130534357481406472) (lf 1712335) (lf 1712335)) (lf 2105589) (lf 14631403531)))) (node (node (node (node (lf 1597573) (lf 12215091254) (lf 1597573) (lf 1597573)) (node (lf 846771849111306380) (lf 119860189790260) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8265082710607389065360) (lf 1103489670777962516) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3252619)) (node (node (lf 253963) (lf 14631010390) (lf 253963) (lf 253963)) (node (lf 9076626847213796245654) (lf 119858982273078) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6778806307) (lf 1130525563401519142) (lf 6778806307) (lf 6778806307)) (lf 3473717)) (node (node (lf 118759605059720) (lf 14631370824) (lf 118759605059720) (lf 118759605059720)) (node (lf 140750441906360) (lf 1116998269160849472) (lf 140750441906360) (lf 140750441906360)) (node (lf 136355080093924) (lf 8560172030501967134728) (lf 136355080093924) (lf 136355080093924)) (lf 3252619)) (node (node (lf 12013854883) (lf 9150422824656682041388) (lf 12013854883) (lf 12013854883)) (node (lf 119310502109321) (lf 136354476015736) (lf 119310502109321) (lf 119310502109321)) (node (lf 2056419) (lf 972878685588357156) (lf 2056419) (lf 2056419)) (lf 1026915282369413164))) (node (node (node (lf 2483200005) (lf 864785696924631084) (lf 2483200005) (lf 2483200005)) (node (lf 7449600047) (lf 136354072559668) (lf 7449600047) (lf 7449600047)) (node (lf 1531272257321074708) (lf 1130525562327777302) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 3195149)) (node (node (lf 9731940489) (lf 126455380754476) (lf 9731940489) (lf 9731940489)) (node (lf 105015911276699) (lf 8633941019886220738618) (lf 105015911276699) (lf 105015911276699)) (node (lf 1603338648727339044) (lf 134702926594110) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3408193)) (node (node (lf 8043492070650799079562) (lf 1835094) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11953940559313576148996) (lf 1053962172994764872) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9224444023324234301610) (lf 8191020978444014092300) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539327)) (node (node (lf 1026915284114751620) (lf 123158993928236) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129207314800843) (lf 1117019159881777254) (lf 129207314800843) (lf 129207314800843)) (node (lf 8523800631) (lf 8781505956480817807402) (lf 8523800631) (lf 8523800631)) (lf 900819985864507399))) (node (node (node (lf 319495) (lf 900819991501799478) (lf 319495) (lf 319495)) (node (lf 3557187619) (lf 918839889314185270) (lf 3557187619) (lf 3557187619)) (node (lf 122610245001371) (lf 137999849668640) (lf 122610245001371) (lf 122610245001371)) (lf 3195163)) (node (node (lf 12013756563) (lf 102266795671606) (lf 12013756563) (lf 12013756563)) (node (lf 35738356244535) (lf 1026943872825851962) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029808365607) (lf 1130531062570352702) (lf 61029808365607) (lf 61029808365607)) (lf 3211601)) (node (node (lf 4228128799) (lf 128658162139236) (lf 4228128799) (lf 4228128799)) (node (lf 13826064578) (lf 13691240534) (lf 13826064578) (lf 13826064578)) (node (lf 7449927759) (lf 8560172032700990390284) (lf 7449927759) (lf 7449927759)) (lf 128653330300939)) (node (node (lf 1400875) (lf 1053965469650599980) (lf 1400875) (lf 1400875)) (node (lf 1062963875027697860) (lf 1130507969201946632) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 136904835801273) (lf 8560262132181328658494) (lf 136904835801273) (lf 136904835801273)) (lf 112163071459339))) (node (node (node (lf 1269899) (lf 1035933477881299008) (lf 1269899) (lf 1269899)) (node (lf 11437512780695877238806) (lf 900819989488533558) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008928926708908190) (lf 1103500666968145956) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3162411)) (node (node (lf 100615985488019) (lf 126456320278586) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015911309471) (lf 112163071967296) (lf 105015911309471) (lf 105015911309471)) (node (lf 9076870068535266394278) (lf 1130534362313244752) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309929)) (node (node (lf 19327623198) (lf 94566456131628) (lf 19327623198) (lf 19327623198)) (node (lf 12101532535098123517960) (lf 15034171478) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 909393) (lf 8781623039076013375510) (lf 909393) (lf 909393)) (lf 1835019)) (node (node (lf 8633859947400709554314) (lf 864793387331960884) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972619) (lf 1130494775330652172) (lf 14966972619) (lf 14966972619)) (lf 2007229) (lf 136353133191288))))) (node (node (node (node (node (lf 548869) (lf 128657491050507) (lf 548869) (lf 548869)) (node (lf 3020251173) (lf 1035930175722176564) (lf 3020251173) (lf 3020251173)) (node (lf 1712209) (lf 1103496267310956556) (lf 1712209) (lf 1712209)) (lf 1720444884563640382)) (node (node (lf 147335430619140) (lf 119860190478408) (lf 147335430619140) (lf 147335430619140)) (node (lf 105015777091735) (lf 1035940076695896118) (lf 105015777091735) (lf 105015777091735)) (node (lf 141302345490641) (lf 1103475378334548006) (lf 141302345490641) (lf 141302345490641)) (lf 3391789)) (node (node (lf 12416376969) (lf 13691781184) (lf 12416376969) (lf 12416376969)) (node (lf 864796144030826654) (lf 1053962172457893952) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7047274569) (lf 1130534363252768862) (lf 7047274569) (lf 7047274569)) (lf 3539307)) (node (node (lf 2617548835) (lf 819749695953223724) (lf 2617548835) (lf 2617548835)) (node (lf 13490495625) (lf 125359358771286) (lf 13490495625) (lf 13490495625)) (node (lf 811059) (lf 909820588183601184) (lf 811059) (lf 811059)) (lf 16644137080))) (node (node (node (lf 1597587) (lf 1278038) (lf 1597587) (lf 1597587)) (node (lf 1062952877763625100) (lf 109959619084340) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 712787) (lf 1103512760522489876) (lf 712787) (lf 712787)) (lf 3482023)) (node (node (lf 1187979) (lf 128653330464874) (lf 1187979) (lf 1187979)) (node (lf 16711688377) (lf 8634103147273783115830) (lf 16711688377) (lf 16711688377)) (node (lf 15772459235) (lf 138001058709546) (lf 15772459235) (lf 15772459235)) (lf 3359035)) (node (node (lf 1270046982769172490) (lf 136352864600136) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 14161584323) (lf 1053954476413370440) (lf 14161584323) (lf 14161584323)) (node (lf 58830516477995) (lf 5682263784414951669772) (lf 58830516477995) (lf 58830516477995)) (lf 3473785)) (node (node (lf 1351717) (lf 8633941012189639344172) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 1053967672163516516) (lf 1663051) (lf 1663051)) (node (lf 1728691) (lf 828755801064947750) (lf 1728691) (lf 1728691)) (lf 105557411659787))) (node (node (node (lf 11074084997) (lf 94568470003756) (lf 11074084997) (lf 11074084997)) (node (lf 16040452263) (lf 125352782102580) (lf 16040452263) (lf 16040452263)) (node (lf 5973401673) (lf 1130494776270176282) (lf 5973401673) (lf 5973401673)) (lf 3211535)) (node (node (lf 1543675923) (lf 12482723892) (lf 1543675923) (lf 1543675923)) (node (lf 9224227824150619963546) (lf 8412616119798322495546) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 125909316706469) (lf 138003608961118) (lf 125909316706469) (lf 125909316706469)) (lf 3227973)) (node (node (lf 103914386186389) (lf 15302606948) (lf 103914386186389) (lf 103914386186389)) (node (lf 112713432342661) (lf 123158725115976) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906726061) (lf 7453178237092054122508) (lf 15906726061) (lf 15906726061)) (lf 94568470110252)) (node (node (lf 10847144907794593103878) (lf 119858310856748) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8634058123378647646346) (lf 1130488177992351752) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16712130743) (lf 1044939579503476798) (lf 16712130743) (lf 16712130743)) (lf 864793387331960843))) (node (node (node (lf 145140366778374) (lf 100066028142646) (lf 145140366778374) (lf 145140366778374)) (node (lf 12282388627) (lf 8633941017687197483062) (lf 12282388627) (lf 12282388627)) (node (lf 1126020317460381850) (lf 138002668584992) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3211553)) (node (node (lf 3556941829) (lf 15033876534) (lf 3556941829) (lf 3556941829)) (node (lf 69823216705591) (lf 900825484362317888) (lf 69823216705591) (lf 69823216705591)) (node (lf 135805726957799) (lf 1130531062973005892) (lf 135805726957799) (lf 135805726957799)) (lf 3359063)) (node (node (lf 4228112407) (lf 15436071014) (lf 4228112407) (lf 4228112407)) (node (lf 1646665) (lf 136354073247864) (lf 1646665) (lf 1646665)) (node (lf 110621361574202983892762670) (lf 7453250299084138692628) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 11543085067)) (node (node (lf 96218878664867) (lf 1053936879261270060) (lf 96218878664867) (lf 96218878664867)) (node (lf 5436465227) (lf 1103500665089097736) (lf 5436465227) (lf 5436465227)) (node (lf 9445854496202495295672) (lf 8560262142076933308496) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 1053947873035026439)))) (node (node (node (node (lf 286739) (lf 136354475368568) (lf 286739) (lf 286739)) (node (lf 103915460059301) (lf 119859652853812) (lf 103915460059301) (lf 103915460059301)) (node (lf 123709085573325) (lf 1130488178797658132) (lf 123709085573325) (lf 123709085573325)) (lf 17249018049)) (node (node (lf 95118293049477) (lf 1053952274437324872) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015642841255) (lf 1026920777310191670) (lf 105015642841255) (lf 105015642841255)) (node (lf 140752589668568) (lf 1103486373450989606) (lf 140752589668568) (lf 140752589668568)) (lf 3211569)) (node (node (lf 14563844233) (lf 125357211287616) (lf 14563844233) (lf 14563844233)) (node (lf 175926223028256) (lf 1117015865776078912) (lf 175926223028256) (lf 175926223028256)) (node (lf 66527500738633) (lf 828753600028393480) (lf 66527500738633) (lf 66527500738633)) (lf 3408241)) (node (node (lf 3422871587) (lf 819749698637578284) (lf 3422871587) (lf 3422871587)) (node (lf 15638143177) (lf 125352782102614) (lf 15638143177) (lf 15638143177)) (node (lf 2007267) (lf 1044942872669356064) (lf 2007267) (lf 2007267)) (lf 837764092583575563))) (node (node (node (lf 872488965) (lf 15436316774) (lf 872488965) (lf 872488965)) (node (lf 516143) (lf 13691240500) (lf 516143) (lf 516143)) (node (lf 119860928987282) (lf 1130493676490096662) (lf 119860928987282) (lf 119860928987282)) (lf 3178761)) (node (node (lf 1302667) (lf 105564659515436) (lf 1302667) (lf 1302667)) (node (lf 34638576050203) (lf 1053942376819408950) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007363) (lf 1130517867088445482) (lf 15504007363) (lf 15504007363)) (lf 3522875)) (node (node (lf 102814874558611) (lf 1835212) (lf 102814874558611) (lf 102814874558611)) (node (lf 1859779) (lf 123158724788296) (lf 1859779) (lf 1859779)) (node (lf 1630361895557480490) (lf 6272559594774731063308) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3219847)) (node (node (lf 10773348923200854310916) (lf 900814489246040108) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 113813212455107) (lf 126458870612070) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023543) (lf 936849888703545382) (lf 2023543) (lf 2023543)) (lf 14630158347))) (node (node (node (lf 13221601413) (lf 109961632350260) (lf 13221601413) (lf 13221601413)) (node (lf 385069) (lf 7379535399074901999670) (lf 385069) (lf 385069)) (node (lf 136904298930377) (lf 1130511268944838682) (lf 136904298930377) (lf 136904298930377)) (lf 3326223)) (node (node (lf 10134659219) (lf 1785908) (lf 10134659219) (lf 10134659219)) (node (lf 12685107373) (lf 1035940076964331578) (lf 12685107373) (lf 12685107373)) (node (lf 9003074085041039229124) (lf 138004682702958) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3457353)) (node (node (lf 103364630364308) (lf 1785982) (lf 103364630364308) (lf 103364630364308)) (node (lf 918844288368394372) (lf 1026930674659786824) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1067481769849749676) (lf 7969732107153134878732) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 102265050841099)) (node (node (lf 127005875298467) (lf 94566456410156) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082829) (lf 1130493675550572552) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528440295513) (lf 972891881070067792) (lf 66528440295513) (lf 66528440295513)) (lf 112162669420602))) (node (node (node (lf 109960827576452) (lf 119859250954298) (lf 109960827576452) (lf 109960827576452)) (node (lf 169328347856916) (lf 900819986804178998) (lf 169328347856916) (lf 169328347856916)) (node (lf 69825364418591) (lf 138004682096672) (lf 69825364418591) (lf 69825364418591)) (lf 3227941)) (node (node (lf 1237015) (lf 12214845494) (lf 1237015) (lf 1237015)) (node (lf 96114251522628260181950494) (lf 8633977051981774651456) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 135805324288167) (lf 1130522267282505802) (lf 135805324288167) (lf 135805324288167)) (lf 3318163)) (node (node (lf 12819095707) (lf 819749693805723692) (lf 12819095707) (lf 12819095707)) (node (lf 57730333745221) (lf 136354475901048) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407344877742) (lf 1044917583901622294) (lf 131407344877742) (lf 131407344877742)) (lf 12214255627)) (node (node (lf 129204227498147) (lf 112162400288820) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731147) (lf 1103509461182251016) (lf 7449731147) (lf 7449731147)) (lf 2105595) (lf 119860189790219)))) (node (node (node (node (lf 1138821) (lf 1117021359777448042) (lf 1138821) (lf 1138821)) (node (lf 130303739125901) (lf 105561572507700) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085556881) (lf 1103475377126588436) (lf 123709085556881) (lf 123709085556881)) (lf 3195139)) (node (node (lf 6346382602072256233604) (lf 125358017052772) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 135802505322647) (lf 1026940574022533174) (lf 135802505322647) (lf 135802505322647)) (node (lf 6913040483) (lf 1103496269055787046) (lf 6913040483) (lf 6913040483)) (lf 3375413)) (node (node (lf 118757323341960) (lf 12885934144) (lf 118757323341960) (lf 118757323341960)) (node (lf 1153027620231151800) (lf 8634112159970596012096) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 128108608659657) (lf 1044936277747367944) (lf 128108608659657) (lf 128108608659657)) (lf 3359091)) (node (node (lf 12013838499) (lf 1008908582655574060) (lf 12013838499) (lf 12013838499)) (node (lf 128107132035269) (lf 125359359737956) (lf 128107132035269) (lf 128107132035269)) (node (lf 2023651) (lf 7969759141945038684196) (lf 2023651) (lf 2023651)) (lf 119858310512647))) (node (node (node (lf 1409392645) (lf 94568469397548) (lf 1409392645) (lf 1409392645)) (node (lf 7449468971) (lf 8456421428) (lf 7449468971) (lf 7449468971)) (node (lf 729109) (lf 138001058545686) (lf 729109) (lf 729109)) (lf 3293449)) (node (node (lf 1695903) (lf 14631141420) (lf 1695903) (lf 1695903)) (node (lf 1414164371814563866) (lf 981890284365807674) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1876069) (lf 1103509463463952426) (lf 1876069) (lf 1876069)) (lf 3309887)) (node (node (lf 120409073901723) (lf 16644669560) (lf 120409073901723) (lf 120409073901723)) (node (lf 6778560579) (lf 109959619199048) (lf 6778560579) (lf 6778560579)) (node (lf 129207851638955) (lf 7453151215494289850380) (lf 129207851638955) (lf 129207851638955)) (lf 3408255)) (node (node (lf 125355869642914) (lf 8633977040986658373676) (lf 125355869642914) (lf 125355869642914)) (node (lf 129206375243971) (lf 1035953267077333092) (lf 129206375243971) (lf 129206375243971)) (node (lf 8121147447) (lf 1071957877524906022) (lf 8121147447) (lf 8121147447)) (lf 837769590141796363))) (node (node (node (lf 7231862348606289805445) (lf 10470015028) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1466419) (lf 1008908583326662710) (lf 1466419) (lf 1466419)) (node (lf 136354476007624) (lf 1130534358689366042) (lf 136354476007624) (lf 136354476007624)) (lf 3293463)) (node (node (lf 10403111059) (lf 15704342580) (lf 10403111059) (lf 10403111059)) (node (lf 12684992669) (lf 123159933567034) (lf 12684992669) (lf 12684992669)) (node (lf 9003074085041038983332) (lf 1130522266477199422) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3260747)) (node (node (lf 1302559) (lf 16644833400) (lf 1302559) (lf 1302559)) (node (lf 13893181635) (lf 125358016594006) (lf 13893181635) (lf 13893181635)) (node (lf 7449960527) (lf 972878683977744396) (lf 7449960527) (lf 7449960527)) (lf 13691486347)) (node (node (lf 126456052375714) (lf 1117012565899018284) (lf 126456052375714) (lf 126456052375714)) (node (lf 114912724033677) (lf 134702523547656) (lf 114912724033677) (lf 114912724033677)) (node (lf 206716307046488) (lf 1044957171689521246) (lf 206716307046488) (lf 206716307046488)) (lf 1053944574500093963))) (node (node (node (lf 352267) (lf 900825489059938368) (lf 352267) (lf 352267)) (node (lf 34638307581975) (lf 8486403093894271664182) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025195679) (lf 1103489671851704356) (lf 123710025195679) (lf 123710025195679)) (lf 3227943)) (node (node (lf 10256777044239291965446) (lf 14631256122) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 106115691372719) (lf 1026932878112227392) (lf 106115691372719) (lf 106115691372719)) (node (lf 16577847527) (lf 1130525566220091472) (lf 16577847527) (lf 16577847527)) (lf 3457381)) (node (node (lf 14966841503) (lf 123156845461548) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852041) (lf 1117021364139524202) (lf 48933703852041) (lf 48933703852041)) (node (lf 1076488969238724782) (lf 8560172038198548529174) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 1671175)) (node (node (lf 129205167055019) (lf 1026920777309929524) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966989007) (lf 1103463281961631756) (lf 14966989007) (lf 14966989007)) (lf 2105581) (lf 14631403659)))) (node (node (node (node (lf 1204363) (lf 12483526714) (lf 1204363) (lf 1204363)) (node (lf 1062952877763674276) (lf 123158724673588) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 941365585509941392) (lf 1130514567077117972) (lf 941365585509941392) (lf 941365585509941392)) (lf 3285391)) (node (node (lf 385035) (lf 125354795368534) (lf 385035) (lf 385035)) (node (lf 9076653868811560468630) (lf 1026943872557416502) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181492323) (lf 1103509463195516966) (lf 7181492323) (lf 7181492323)) (lf 3522869)) (node (node (lf 118759605043336) (lf 15034024008) (lf 118759605043336) (lf 118759605043336)) (node (lf 5033730115) (lf 112163608510536) (lf 5033730115) (lf 5033730115)) (node (lf 136355080093896) (lf 7969930263337716285448) (lf 136355080093896) (lf 136355080093896)) (lf 3375481)) (node (node (lf 15235080355) (lf 837764097147093036) (lf 15235080355) (lf 15235080355)) (node (lf 128106595131529) (lf 15034171518) (lf 128106595131529) (lf 128106595131529)) (node (lf 2056403) (lf 1044936279626416164) (lf 2056403) (lf 2056403)) (lf 1053936877918584843))) (node (node (node (lf 4630683653) (lf 900814493943660588) (lf 4630683653) (lf 4630683653)) (node (lf 11745452199) (lf 14630764596) (lf 11745452199) (lf 11745452199)) (node (lf 52232775720983) (lf 1103509462121775126) (lf 52232775720983) (lf 52232775720983)) (lf 3244301)) (node (node (lf 14026940557) (lf 128654404042796) (lf 14026940557) (lf 14026940557)) (node (lf 105015911211163) (lf 864793391492759610) (lf 105015911211163) (lf 105015911211163)) (node (lf 13134550210374361710628) (lf 138001461477438) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3440961)) (node (node (lf 8043618172539944263818) (lf 15301640278) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 112713432342723) (lf 1117012567778066504) (lf 112713432342723) (lf 112713432342723)) (node (lf 9224435015574619766954) (lf 8559955859918876213260) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 1277959)) (node (node (lf 125355869642884) (lf 1026932876770050092) (lf 125355869642884) (lf 125355869642884)) (node (lf 129207314768067) (lf 1130480481410842632) (lf 129207314768067) (lf 129207314768067)) (node (lf 7986798679) (lf 7453367404769078444074) (lf 7986798679) (lf 7986798679)) (lf 900819985864507403))) (node (node (node (lf 1122313) (lf 112162401124406) (lf 1122313) (lf 1122313)) (node (lf 3557187603) (lf 864791189785149494) (lf 3557187603) (lf 3557187603)) (node (lf 120410684874907) (lf 134701583253536) (lf 120410684874907) (lf 120410684874907)) (lf 3244315)) (node (node (lf 14161240211) (lf 105565330604086) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956091) (lf 1053965470590124090) (lf 69823350956091) (lf 69823350956091)) (node (lf 13208400242012188368994) (lf 1130534361105285182) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3244369)) (node (node (lf 6375612447) (lf 136354743648356) (lf 6375612447) (lf 6375612447)) (node (lf 126457663258818) (lf 15034171596) (lf 126457663258818) (lf 126457663258818)) (node (lf 8523735119) (lf 7969903243938975268876) (lf 8523735119) (lf 8523735119)) (lf 128653330571370)) (node (node (lf 58827831877675) (lf 1117015864433901612) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062963875027697804) (lf 1103489669972656136) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9445854497302812360920) (lf 8560199085085080240196) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 105558888153099))) (node (node (node (lf 1400971) (lf 1053947876390813760) (lf 1400971) (lf 1400971)) (node (lf 105015777091763) (lf 112162400550966) (lf 105015777091763) (lf 105015777091763)) (node (lf 123160269275294) (lf 1130525563267301412) (lf 123160269275294) (lf 123160269275294)) (lf 3195179)) (node (node (lf 100066162565266) (lf 128655343566906) (lf 100066162565266) (lf 100066162565266)) (node (lf 7084410014100092207262) (lf 119859653034048) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1908841) (lf 1103509466550960216) (lf 1908841) (lf 1908841)) (lf 3359083)) (node (node (lf 158333969637406) (lf 6863008545114027376684) (lf 158333969637406) (lf 158333969637406)) (node (lf 99135754527527676485861384) (lf 125358956118102) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 860241) (lf 828753601236353050) (lf 860241) (lf 860241)) (lf 15301640203)) (node (node (lf 8633913991695816810634) (lf 900822184887795764) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040714443) (lf 1130496974353940492) (lf 16040714443) (lf 16040714443)) (lf 1941693) (lf 13691240455))))))
set_option maxRecDepth 524288 in
private def p30264 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b6c7548cc29dc30a140e94edf848a074c1428ca69dbb1c243304edb846e01dc1f785250c33078c33f86190c8e02923cbc0290bd617a405b8173079230bc61d82070a4a2752004c5f30be2091403d8c0d043e0c0c0048285039e1e5c76d8ed3194d3b6e2f489631daf156c4b54ed38bda077c481856311f91e5e2f488bf1186158c45e4009804a3aec01485f30be2091403d8c0d043e17b42f585e906020c2418580b702ae05dc0b983c9001230d461e8c2f046201dc1f882070f2e3a5a004c05b00123b4c11b807718f233c410383f11d2d3b4e2f585e90a4a252a004cc49196a32b4118807501960fc40044c0d8bda17a476b43038be617c42f685e9181a3b4c03d83031d82091410f8ed78336080a760c303190a32940c3805d181a08142f985f10bda3b040508157043e090418483051d9709d41858e3c8c3f187c32a80f29d830c0c6428ca5030e3b4c03d8c0d040a17cc2f885ed0bd2087c1208203004a3aec62b80751cf60904769807b1d960f9474880bb02ee341a73dc22d00ba17b40528e970c920c2c30e83010cee09d40e243039da6303410285ed042232ec03b822b1cf6055c0bb81731a0e3104748805b014a192430e86770606329474b8e9d061609d41804eaf86120c14142831c8ce73abc3394303848a064c18181d29cf739ec6374e9f82c203ca614c061006230a273dce9f1dae0914652805d1db609d46678287188239ec0798ec10ca13b6e76b8245194a017405c8ed3181a3a7c1088cbb045601dc2f685eb06020c2c0bd86650c2a19140528e911d3538f612a8e3d03893b6639686729daf17cc2f785ed06120c1476ac2a106393b4e7668c0c9da31cbc32e4ecd8be617c42f685e90446089c03f82411d993b2e60685f30be217b42f480a701563b2c1118ecf844e3b360ca82029d9730342f680a901560c141858e8b015a029c10285f30bde17ac2f4808d017e02f41e28cfd18de0c745fa8cf51d3e0a1402c8079194a08b47494ec987fa120236bc72f0c8d0026092865d0cc2186430f86470dae029400483a8981b30346674e878be617bc2f68e869d8f19cc39686649d7f05ec0528e950cc93af62f685eb027f01f409f4eb7863a0c02606ceab19763a941038c850412303475b8c6f1d7a2fd402c8e9f045601dc75f81771a0e3a44762c0a51d871914760c6150cca05f275fc22b00ee17b41848305050a0c2c652818d1d713af6026807b0be602f40da8097004a04340a78ebb82de39e275bcea51d5632ec03b85f30bda02ac05880b504520914652818d040e08246428c0d009a025c75b8301061631bc75c8bf5036a04340128e79029d3ae674f805d02f6199433486150c3a19143398633014a071c033806109b2102401a8cfd1c3233aa75bceab19763a941038c85041230341228ca5031a08a405a8275050e310402681b5004a39e462b81610196017407981c51d6b195438486789d6703cc0308eb18ca23abe396862e9d5b1cd438b4eab8bda17a40dfc07f037d3aa61e783c49cf703140658e7a9c5b02047164ea78c4619ea752c5eb116d3a8e39b87018e621c02750c67b014a188c3264e998bda17ac74c41bf848207fa0dbc1b7003606fa74fc1570bda17ac0ac815b18ae310403e8e989d3b06340e24e9b8902341a74cc0d702853a5e12a80a50d1a3a5639686449d2717ac2f482550d1a185432280a507ce3a3a748c5eb0bd20fb4747ce3f19e93a363898c849d1717b4744c0a901560c22389c19303a5189e31387129d0f02ac742c31d06093a0e2d886071d0337dc2e84e7f86460d8273ec01d005206d270bc0491c2d39ee62b8e798bda17ac73bc07d028539d620084809bf716c46fd46a58802122a181c285199d0c0618180b5060118ae31586a49cb339643534e73833a067c2d4472985aa393a314c6290e5139c6730862d8c5a1cca737c5b10c11395672a86a69cdb09bc735c7211cd31cc434c46e78dce18b6316871f0ba9399e2df84429ccb38c40154e63809a06e2730c5bd0c11397e187827b1cbb1aec350c7350d41396e3998e598e6a1a5a38dc71b0b15395e02881b89cab1cd438f46258c4a1a8c13d4e538e6a1b9a728c5ed058a0b1c13481fc8d371c9434d4e4f81160542726c59d0b1e382a725c24103f5392611f81fc9c8f15141dc83dc884718142c087330e6a1c3220dc41b015a108a722c5bd05c609e2721c197032a38ea720c2c51c7601fc0ca824103f938761958e1c9c7f02041fd832b0791179e30685e69c7b19cc396868c859317b416782c89c7717b416446b18e5a1ac271cc2d30c0138de38486549c6b0d7c272c4e509da16a2719c0b3005538c60cb81990b5138be1fd835c9c5b0ff41e44e2b880a02ea714c0d5085d389e30785e68bcb17142f24e25804e03b2711c3a300dd38862d585e69c3f0e7c0374e1d81020fec1e04e1b8bde124a243c4870c0138661fa838108f70c8c1af447988f602dc23c4e1781820e640374e1587ea0e341af4e1387ea0e341ae4e118a9a167c2c88e0f85ae1802706c59f0b22382e16a86009c13066c0fd4e078ba612f4702c7210de71cc43794e038b3e16442a686009c03014c0aa4def89f237ba6ffc0d501be053a6fec411083202ea6fdc5d31bf3181c6fbc71f1beb1cd4399413d81be04f26f9c5b70ba915662ab8559014937c613082dd056537be0cd823f03b5) (ReplayFast.packedGroup 6 0x76c2928cab047a3a347718c729d1b02d438941db84ea3e540ed84f904ea02d474641db816e02d42f481db0aee064c6424f9580f23de47a7816f02ae02dc05a85e91dca337c65d8f91846a3b8a7a7c7c71e8e1a546188f79186a3c0461d8525188202dc05a85e91dcb13e42bb47c78d2a05bc7728c39047230b43e385a10b2a070414f8f4700b217cc2f78319061a1eec7a74ee58f8e055c7c882391d5d3ace05a80af0bd217b474e81c51dca3182757c0590cae1bbc33d81c5001e0014759465780b218dc32b8eae9f270fc47484c5998b2072a7c8c16f02ae01647988c6300c23e3e319871d0cd205f252ac5eb0bda2a7416f8a549f1b38fc63246b58e121ad27c4c15702f51f1e7c48f4702de1a5402c85f30bde17b46168c3904720c641868f4f0f8e0b9c3f44f4f8d2a30b40b78c39061a05c461e8f8b02ae02d42f68e97040a3cd461a81df1e9e2afa7c5c5eb0bd20fb471f8c3a9f1305bc02c82771e620184317872d0c8a08b40b7817119b2055c02c85eb0bd238fc669807907da029236bc3ed1e02334a30bc015014a1b5c30b46858dde1a127c3cc57055e32ea363c71d0d8d3e160ca82229f073d347c0ce6b1e753dfe02682111efb06540da4f7b8192031c623869518613de603f8f569df73bec0bd4f1780a23c5a7bbc059010a018c7bace990c7d3dce06580f283c301dc0f046998e621a627b8ce7901a205527abc5e90bda3d5a7b7c57318dd3db639b8f6b8e621aa27b4c05902b605ec0798f67998a19a27b2c7090d053d8e7a68f6184b639b27afc5eb0bde11e424084110925190e37086b90c853d761fa8f5b86460d727acc7230d7d3d5e0cd823f04053d563958f4c9ea70b6c18c4f4f8d2a17a47a74cc7814a331c0314f518032010c0aa81409e9f02dc0b88c3d0c061b962b98c408c5318a43724f4d8b62174a391c7250e453d2e32680a49e93313434a8c389e8f17a42f5894a8dc71cc43714f4584b609ba7a1c20319553d062f485ed157a17a47a082dd05ce2c6a7a0c5e9155e0b7c5334f3f9dc23cf626c856c9e77096c1364f3999a60fbc66f4f3580fa17a42f68f349e6f05bc1844f35840207fc01280b51cf13cce2818e068d2b05b434a4f2f80fa17ac2f68f2e9e6301f42f585ed005e00c46018c1b1e5f03440a281409e5b098417382b49e5717a41248f2987f215ca399c7350e6639ba353c25b056a1a9c39a871f0ba53c9e624852518a13a1e0548e869e4b08ac1168c889e47101423e4f219e260c2278fc3ed1e113c761248f1b8bd215ca78cc0d11d753c5e0c981b49e2b17b415382a506013c4e05b85729e2331940ad8c3a9e0b055c630815902b6312434a8c348cfb1cb433e4ed78e56174a5fdcf0517f62ffa769c177090139ee2f585e91c7e32b230ec05d04620294324861d0cee17a40c68ee11cf613647698ed69e1f01fc12085ed0bd207fc1018205030a39ea786c71d0ced3c2e0798c349e0b082c1048c7298cf15f46334efb8cd23a6638e86329943017477d4615860608c400485ed1e16328430a81730d2a0a1c623830118ba0c2c0ac810717a6016475f4ca18bda17a4038807500ee311c644816f1d3131c62be8c988c2b002461883031e1608c42f685e90c2a322403f824103fe080c766801b004a065462e8ebb18e2056c62380751dc62f4c2be857b017a01bc64c83a3194118560048c311e0a016c1818f0b046217b403b8c5d02b6029432286150cca3c3413a8301061605ea786c05b00ee056c30f8f0b8bd617a41f78f099c7e325207cc05b014a330c07c4f05818a032c7824f078e6a1a9a782cebb188d3c0e05b83089e0317ac2f48e3e962f17a458b855b16353bfe1368efd9cd6174a5fdc20717f53bee01880608d331a64136463d8e5e18f277cc2751d393bde6fa86f09d5b162c75686f09deb01dc02e818d1dc2078c779c6750e5e19fa62ccc590ced3bc602e8ee09ddf100476f4eed80f6010c04b4eeb8be6010c02281529d530fcc7544ee98c920292773c57d195d3b960c282029dc306340e34ea980f617ac2f48ea89d6f17cc2f785ed0b42165414e8eb69dbf17ac2404e999cf20904653c025040530de12082028d2b01f474c400980123b3475583030d2a329c18180090d2a09142f985ef0bda01dc18e8301060a09d414a815702ee05bc61b4edb9c7e3142757c061000603ca606c0471c451a3e397868e8f2f02041f980ba8d2b3b3475582450bda17ac2f482850612074c05780b702ae05dc0b78029030a064c1e4869500b630bc3cb8c0d1db6081c1048bfa981b08c46328ee519e11e5e2f981510bd62ffc639820b10851a560b980af1d561e5c61a4009848a00240c98ee1048a0c0c2f985ef0bda1a540ab817702e605bc18e830104ea3032742ccc30149187e30f80a4998b1c743294c0d80f630346178c36989717a44898555122d30de1188c371896016c06580f3198a330e3298c598e3a192230fc61f0c951a5612285f30bde17b474246238c461a52617c07500ee3122004c2450be617bc2f680091d5d1946396865080130024122807b181a0c0c0ab817702e63b7c03b8237198630bc62c8c7f1dcb0fc402d8ec49dc7016c0198e9580c20294663ce950c5d330e181824500f630340048edf031205cc0ab80b7040e3b846614cc5986e331c02d83f10149330e03d85eb0bd215f461b8cc500b6)) (q (ReplayFast.packedGroup 6 0x2dc2f480b50ae600242f785f30632312c7bc8ad903b617c42f68e8d185e315c65d8c5d043e064c0918f7903b63e1c62b8157016a01640e98ccf04ea0a241768c4114aa1aca617c1db02463de4617815700b23212746c1db02463de4617815700b2337c642ce970bd2155c2af8b1a989702dc2f480b50ae6094c6428c4b19bd321612985ed11e2094c05b85e9016a15cc0ed81231ef2312c7c34c7f8c8a029262ec30d055e264256cc22b045e32aa091c0b7016a17a42b981228fd317ac2f483ed1db5156671f8cd28247048c0b985590acb159411d823d19211596652823919bd156609181730ab2076c0ab80b5015e01642f485ed0aca315c66f8d071d2201d405286450e5a18bc3f48cbb040606545fe8c848fd3076c62b807502ae016474886e5814a191c397865d024f0abc0934565824605cc2ac81db0bd617a42b28c9d19b2314c3728cb5055e1fa41f78f9e8fd31b9465a818d03b6314c03a815700b217ac2f480a50c8e1cbc33f81e50a4a3e7a372c1db18a601d40ab80b7016a02bc02c85eb0bd217b41018029030a06541e48c7f19e200cc1f78c39014a1364322872d0dc9159609181730be617ac2f783190aca1fa456c8c5d19222b6e3018ada95b32b642f785f302e60c6405a80af0bd617a42f681851d1a080c3018b1798c22b6e1868b0a95b30fc40ab805900ea0294324871d0cee17bc2f98173063230e40e2827515b6185456c4adb89b202dc05a80af0bd217b4655820300520d9256cc0751ef51fa62f785f3024605cc18c83f103b6055c05a80af0bd217b46238c4d18863124301830d04061fa40c28b168acb17bc2f9812302e60c641f881db02ae01dc2b28c47189a310c0c6830d162d1b963178f4e8acb0fc40ab805900ea0294323872f0da6197409181730bd617a471f807507e2055c3198cd30a4a1592319c5eb0bda180c1578ada85cb149456c41238ab2048c0ed8157016a02bc02c85e90bda30ac6188c3d00ea18cc7c586e5186a080c01482e5188208ec61c80b709b20d9261ccea1038d1b9609180b7016a17a43728123186208cc2ac8c3d1f16076c615807502ae01647808c3b0a4a0294323872f0cba1b4c2b2c3ad002204922acc12302ea05dc61c85a10b2a0a7c30a812302ea30c43198177187208e42d08595053e01642ac81c70c66076c61580751872055c2f985ef06323d041728c410aca2c5a319c0b5015e17a42f68185031a080c61a455980b2048c0ba81771872076c61580750b42165414f8157016e02d42f985ef0bd219ec377864d06323d042ac86e48247048c3198f6f047209dc75981db18853dbe7b7812318c53e2605a85729ef70fc458bc23b00b20294324871d0cee071c2a984d9162d3dbe0918f7b18d618cc0ed8c4300ea055c05b80b50bd23dbc1f88f0f0c3a31827bdc17718c53d3e1af836700c93ae639887190b153ade16f88dc9d67055c02c8f730caa1c2433c8eb294ab1c743298f728cbf0e2421046338246317230ac5eb0bda295416e82e315b515762f585ed14c22c2c1738ab68247048c32f855d01de02dc05a85e91d6e15cc30a455d80b23e24334866b0e3a1c2431986770c960184002800102ae02dc05a80590bd208b405281c70aba15cc75c4bfd80b23e42091c15702461f1c09181db0cbe311c0658f6882472ff40918c9085cb02dc05a8f1a8247076c623865f02ae02d405785e90bda05ec091866b05ca0abc3848c890d2607fc7a1c20504a9305601780848247032c03a812297fb17cc2f783191829197e185865f182a2ff2797c38306b93b8e02c8f8f00c53a3605a80af0bd217b40c2818d1e8530560ed85ed04ea0c0413b80ef02f2055c05b85eb02fa19a438e863300ce0d9c23c8e8d19aa120c66b837118293a361b380b706da30567ad8cd080cf01640334bfd861617b432f82750602076c0ab8c47192201d406582dd0247048c32e872f0cce05f232fc65f02ae1f1e1168eae8cbf076c0ab8059188e01d40658f730ca61c7432f812483b7055c05b80b5015e17ac2f485ed02de1f1c7a781db1d1a324462e8f9b19123cd4101820500520f2464a8079061a3e640bd8f690cd63dec3848c150c823cbc0428bfc9d1b02dc05a85e91ef23a347988f951dc53cc603b80791cf53b8e7bc816f02ae01647988cab1f463b8c0524fa39ef202dc05a85e9047a15cc65d4ee39ef231840b78ee319553cc60ed8f4f02de055c02c8fa300063cc407982351d093e8e11581571f43016474a4e8d9ef205c40b7815700b233646358cb500ee08d474680a51dc719143968665061a3e22746c1710bd617a47d041db9e9e1f1c0b8816f02ae17ac2f4827503b6327466c8f79196a01dc11a8e8d18fe3b8c7d0cee51f3f38fc6784ee5816e02d42f483ef1dca341a0edc7c702de055c05b80b5015e01642f585e90bda076c6488c5d1e3e3e6c6448f350406081401483c9192a01e41868f9d845e3a5a7cdc7c71e8e02dc05a85e91e023254292857319493e66017803117fa3cbc60a4f9780b200d41b980629e3f17ac2f48f1e83b702dc05a85e903b63e561f885731d213e46019806098f318bc639c05900c11c4e11e8cba83b709d405a81db18e61c4c2f585e91c7e31e2639c1db1ef209d47a7816f02ae02dc05a80af0bd617a40e980290792334c65680771f21076e7bc82751e9e3d1c0b7815700f2) (ReplayFast.packedGroup 6 0x16432b8c891f32327403b8f1f1d29195e2018cbb00fa1a5409185eb0bda050c78d8243004e08bc61a8365196a063403b805909b23c9c77083ed0cf630f437782770cad30d67c68c34997708bc00381230bd631446238481000e3a84624818d00f217a40938c530fd23f1a65ccc95196b3e3461d4caf800e048c2f58481024d329e2f585ed00fa048c0a180d118323284644465d8bd617b403e81230286031434a8f4700b201e41f785251912197461a4ab7800e049c2f585ed00fa048c0a180c50d2a016465d8d07156e01dc7c98e849933192c0524c4b800e317258bcc351ed2318232ec2770c3d076e1f28f4700b2076c03b80a50c921c743298ab70a4a325432e8c3a956f0164620865d1949076e1f280b9016601640ed8c89186a01e413b80a519863c2a372c031198d1b4e0b38c4118761a362928c348cbb09dc07941db800e048c2f585e90bda31446568ca70285049e0b3816b187a1a54629400783b6049c0ed800707ca3c72326c30d156d076e00383e5024617ac0ed86d70c67120466c41db83b60abc2f685eb11ed157630a855c83b7001c09181db1f2611cc1f78eef0bd617a47cf44738be617ac2f78cdf063231bc186890a83b7001c0328e7b07da3e2c65a406587ca3a82003c00700ca049e18185eb0bd2253c2aa894a80cb17a4003824903b601947948f3d19310196032822b0246001c2f68249061209d40ed807500b217a474e867b0dde1934052816519ee15ca032c1db000e092479581230bda0c2413a8305061601642f48caf00fe3d5c7558203193208140c2822d1c79001e03a80590bd617a476080071ef22b6405286470e5e1974369806508e6049c66f8e3f19a614941d541279d82049a239c06503b6001c7bc8cbb195e18cc172857b19710b961c584f106c501960ed8ec100ea01640038f7915b20294323872f0cba0b94093806519a9049e03a812685cb3de4657806587f23e9a003c1db1d8201d402c85eb0bd21b942b280a50c8a191c324872d0e5e1c74317865d0da619dc003806519aa324466f8e3f19a63b8462584d9063e386466840659d8201d41578129000631ca003c1db1d8201d402c86e50aca0294322872d0c5e17ac2f4800719aa3f146488e3f19a60b9470c8cd1006a0192172c0a50c8e1cbc36984d91e1230e2003cec100ea01643728565014a192c38486ed000e32947c884731939001e760807500b21b942b285eb05ca333c34680b909b2001c2ad894e800f01d402c80a50c8a1cb43178e8d000e0196032836706c50b9637285f30bd617bc65d8f9105ca180c18c8b168d1b01fc05286450e5a1a342f485ed18b230e413a81850c2a3d0c1004ccf80fe17a42f68203199e07fa372cec100ea17a42018f3f04561b947e48c908dcb01d402c86e49e7f100c79f8ea119553cfe7608403045e3a8473d8c8900ea016405286470e5e1b4c20185e90ada3c9c784c01307513b060b1815918c533ae2f48f3e999f06141028fcc83b7076c1f583e71f6a3e2c74641db9e123b042be8f0919d63de4667807500b23eac0b180a50c8e1cbc369865d03b533ae7dd81230bd63efc2be8f090aca01d402c80a50c8a1cb43178fbb1d1a001c032836706da3d6c675400780ea016405286470e5e1b4c00383a89f773c247dd8f79199e3eac0b1807500b2029432587090dda191c39786d30cba3de4784840105ca11cc0ed4fbb88023eec78485651f563c2405c80b30bd217b47e5820303fe06141028fc11f9b01d402c80a50c921c7433b8e97038a09d430a4fcb80ea016405286470e5e1b4c32e8f090afa076e7468cbb03b60ea2784cf0908063c72784cf091e7b100c7d34f09824617ac2018fbf080601d42f48f0919223a841168fc919553c2603a8059045e0294323872f0da6197420185eb0bd215b479e82af025200440078f2707523c2279ec4030bd215b42b982431e7a13a41bc8cb89f9306347e3cf270ad93b06004857d1d813f0e31780669e7b01d42f48c891e7a3eca7e0c57d19493b9e7738cba8c6710042018fc11f863f1431982e49f8b0fd466a4fc388060fd467e4fc187ea32ba67bc40507f233da7dfc4811f750b962f585e90bda32d46838e3f055e0b946784fbd9ece0602239c60308e53eee0b1816519b1316662c80a49f7308cc74e4fb78e5e1b4a1e2c08107893ed62f585e907d20f9c7cf4fb380b20294322872d0c5e01940028c389f633c7466f4faf814a330c07a4fad8bd617a41e4c08107913eae2be8cde9f530db42054fa78bd23e9a793c0591e4d3e9e12385729f4b0fdc2028cfc9f470c3443b4f9b82463b7a7cac18518713e460918eee9f1b09dc7574f8b8bd6048c7c3c40509013b2e0c28eca99bf0c0c66f4f7b9d321a027b7c4030ae53d3e1038ea48aef100c2bb4f41849215ca793c4d918713ace1fc8ea18bd23a4612185728c9f193c0524e8f98820fbc61d4ccf8e26333a746c5eb0bd23a3a667ccab046e337a177c60305dd321602c80f498bb3d1c7938c56989714941d64713846a1c4a617c27503a5295674c86de83b70abc0088128824702dc05a85e90ae6076c637812303b63de47a38c610a4a17ac2f48f8c83b7048c7bc80b7016a02bc2f985eb0bde17c42f4857300120c6462581db061a337c655857b19ba295401481930792087c6698525117d295609180b50d6713c40ea41db8246))) (q (q (ReplayFast.packedGroup 6 0x1f42f985eb0bda3d42050c05b00ba30c2032c0651ef2028479e8c5c814301947bc80070be617c42f480a117ba334c6558f3d19be149409180c1024e01bc02380431dd6087c5fd8844824f337c0038bdd074619da091c0a100ca3cf431940a18bde17cc18c8065024602840608127055e11cc3694565832606ea093c0c10bde17cc18c8f7918c20c341c681270be617ac0a8887a85630f9c1f78cfc814301942f785f30632048c7bc82b11dce0abc23980a10aca17ac30ac0a9015a12022b2cf790bde17cc18c80a10bd601bc2b285eb08a211e2050c0a10c2911ce2f585ed1dd621ba158cf3d00c9048e7bc864c80cb0194623805d18a201e4626822f1e8e17a42f68c4302ba0c3409182b118ba315c03f83ef1d2e08142a98f950401048e0328c4d188e08bc6218c5100f2057402e8c530fd20294322872d0cca0c340c08c4280cb0194669807518c605640918f390d5232fc648805d045a0294323872f0cfe337c0038bdd0c6603041d1847300de32ac00b864888e708b40038bdd0be6063429281e3040a082460184731dd91aa666f86778af63372324c0c10be617c42f485ed07463034037801b0086089c100463399be15f466a412399220ac40914527808e01ba158c4050bd23e2476f412398c6056403a8cd907da048c75983f900ba08b405286490e3a19dc655822d00ba33aa091cc6302b201d402e822d19b20fb4052864b0e121bb42a885ef0bd617b4248812315ae2e7c23885bb0c0e1cdc39886a90e320ac4159825b14710ac629382b1084e162a032c0650c6605d432ec5a10b2a0a7c2f785f306321572032c5ef0be60c64032822f02c601d42f5865d192a31941868abd156e33c424083e516092ade67a85eb156d2af6632830d19ea17bc2f983190bd217b465682af157a155455f465d80ca17ac32e863315b631bc24083f718cd2b6e11785eb15b6120465283f718e12b6e186816300ea17ac56d83ef09022c1602e807f0bd217b405c81ff040a3a5a56dc30d02c601d42f5848100ba01fc2f485ed01723e940ff82051d2518ce2f785f30632019431980070bd62fd45e58adb17d92ade3018b0a8e2701fc2f985f10bd217b476781fe80cb17a432e82431e2617c42f985e900fe090c2f681ff04060654113820500ca08bc0b180750e2602f420180ba8e27001c5e98bcb00ba0c3474b46d3871a01ba32ec5ef0be60c6432686338bde17cc18c85a10b2a18cc2ae8657820e0a7a326c0070bd617b45ea8bcb055e1932319c5f30b4216542f78299062e157230ec3e7014918562f784910bd631841868b048acb124c23c455988a2124a239c10d029d076e42c82e310d1049e021806e824717ac2f785e909222e6a050c5ef092217ac2f682af15ad001e09384730bd217ac71f8127024617ac2f485ed000e01f40a18025186e001c34a812701420c0c0ed8f471e0a149478840a1824e048c2f585ed04920c14184830b04ea3e1c2f585ed00fa048c0a180c50d2a076c0508f6902d231aa050cc2d02be30f2003c1db0142049c003812300b217a42f68c470ab201fc7558241040608141828ecb0611156609385e9189609247b741db9e02049c0ed8473824617b41228309050a0c142f985ef0639076e09185eb0bd217b40ed822908e601f40a1802504063c92239c007045a311a0edc1db024e3d1c2398557060511ce0ed83e51e3a049a0edc1db024e11cc120855900ee01e465645599e8e049c0ed8473048209241818059014a1914396862f194e149430e8c9488e717ac2f6807d0246050c06280250d2a049c02c85e9060a0c24101830b04ea2c5c03b80a50c8a1924396871d0cca194c0bd80f31859076e09382db000e314462381db07ca0fbc7d841db800e314403c8127024601642f680a51e1e19246258c490e3a092433b8ef90611049e2f585e9024e156400381271e9231342f585ed00fa048c0a180c5004a3d1c03c81db19223de46558ad90a4a337c123856508e605a466c84051f4d11ce02c8473014915961f28fa688e70164324871d0ca630bc07941db800e049c7a481db02b6318a0edc127000e31342f585ed00fa048c0a180d118363284317872d0c8a08b403c8059014a0f941f68632824f17a42f58e3f1e8e195c0938f7918961a543698657024e3de462585eb0bda01f4091814301a2031401380250d2a1c4c02c81db1876307c656803100ee11cc05283e51f261204678447380b21914324872d0e3a18bc329806301e60d9c13a847283b7195c0938f79189617ac2f6807d0246050c06880c5004e009434a871300b201e40ed80a507ca0fb41f78e9a83b73d1c7bc80590c8a1924396871d0c5e194c0ed852518323c2c018827500c60d9c239c1d301720d720edc6450e5a18bc02c8c28824f001c09185eb03b639d409341db8cae159460786951972195c2b28c0f00fa1a542f585ed0246050c01280c503b616842ca829f0cba18541f784728c2b3cd403c8059040a185474b465d8cba3e6c55b4c0f800e048c62b8c4b18a2311c03c83ef181e3bbc0934c0f800e3d1c02c80a50c8a1cb43178c0f185609dc2a98c58981f001c61a80cf1942303a61ac07f000e01645fe8061188a00b401a819500560c8c627468d861a05ea33dc68d1881076e2f485ed0172080c0ed465788063e9c2018caf0806048c2f58481080632ec78d8243045e) (ReplayFast.packedGroup 6 0x6ea239c03700b6021423986510c7532462d681ba862b12b429c42ed9e960c541764c8982da035c09d4c858a9a0f8263fc0ad01562f54256857298e311442464c6f810a30ac0be4c6b8092387a030c30d02ba0182634c16704ee03ca633c03b010930562a18c1498cb04ec09f80df08c1318e01980628ca712d432944f7804e034c06a836509e713cc27b85a8865f0cbc19685a898c319c400a4c5d8ce6071a62cc329069d315e1fa835e98a70e241ae4c51840a06da627c673038931361c2835e989705cc05d4c498b5a06da623c02f06da31160318f75010d310e2a2853e9883129c2674c3d860a0c1c16882631c7530ee17a80ba987305dc60d466f8312078c33781ae986f15d42b98c35895a14fa618c0cf01fd30be013835c985b05f40438c2b8c7a199a614c40517a9307e2008364983709247154c1988020d8a60ac4a70a7d30461bb8f8f00cd303e1918c0d88020d72601c25b05652fee79d8e5905652fd60608e2297e300bc6394bed87ea0d725dfc4cb177d2fa607a8eb503992f9623384808437086c10c860097c30c4c3004bdd887e05f47b380f4961b094c5864bd99c8606d25eac2490ae92f4e1918364957b3c3455e4bcf9d32018a23dc40308f52f2e2c58696978f0fd41b242218a8e087a10ec2210bfe08725e2c24906092efe191838506a11cc62a286008c7f0214398863e962f3a640334b05817e0f5c04d4b0186460d4256dc54704452b667bd806295af1b04187432986520c9c2d44abd82ca0fa477447c798e63ac455e473584920c1a398ce9918e519be33786808e5f177428f46b58d061ad4176472d803a3892392c05d18711c7602e8c588d4f16dc353471b80e63dda38bc5ed1c8111ce0ad84728e2b056c642470b82b61f1a384c07318291c161198ef480c7016403141c580ba07120f1c07703c5049603a8124825301d4094408580e602120e4c05d0391073602e81cc838f01740e341cb80ba072a07ac05b01e903de02d80f681e7016c07943a980f20ea21d5c0790755021e039808683cb01dc0f243ad80f20eb237fc7250e351ba639286e88d9b1c9436646a38e4a1a8a37ac7250de91a1e39886868c371c7430d466f8e3a19ba368c72d18fd1b0e39686d08d831b0c36046af8d861aba34fc6c30d3d1a2e361868a8dfb1c5438246fb8e2a1bea367c7150d9d1bde38a86f68b171cd42c546e18e6a1bfa35cc6b90dc11b2e35c86ca8ddf1bbc38546c58dde1bf2338c6ef0ce119ae384866a8c431cbc362458b8e2e162a00ac6210029186e30d801480c301640304abf80ba3ee255ec0cb00b63a7a172c3f505c92ade03f8e488fd301fc72545e78b56179a2f2c5ab0bc91f9e2d58e26878302041e0409b80f6026a268c5ad09a10f0e04083c2878f02041e3453b8bd214ea101c07f040507ee03f81fa83fb01fc0fe41ff80fe07fa38cc07f1c11080603f8200858b17b416245df8b56177a231c5eb08c514fe2f4853e88cb17ac23244678bd6119a230c5eb08c1026603d8098812f01ec04b44cf8b5a133a26bc5ad09ad134e2d684d289ab16b426a453d8bd214f22a0c5e90a8114e62f485388bc316ac2f045e38b56178a165c5ed05950b1e2f682c6858717b4161413d80fa04f209dc07d0275050603e814088d317ac23446ed865638ba36cc0c11819001e0038bf48daf001c5f446d3800e2f9235bc00717c11aa60038bd48d1f001c5e94689800e2f3a33fc007179519ee0038bc48cef001c5df4661800e2f1a32ec00717b9196e0038bf08cab152430040619df60182329c4b30055193630986008c971c5434446498a9a087a323c22f061a0952322c68f0cfd18762a683dc8abb058c02e82771ee50c6e7b28660862b1bbc35b42b1863617e418a41438d721b62091c63b01431cb432d406580ca02842d085950d2a0a6c2f785f3062e157465f40a580e6082c01c808481430194090800701423de456c80a51e922f746698c6300b6056c08680791836031c0898cd7024605c466c82b10cb9048e03281211e92318c669800717ba048c0ad805b1ef22b642f9861d1d7902962f785f30632019434a8007014a2f846328c3b021a0c340898cef028605c4678848f087e2c020a1ccef0d2a30ec60f80c7000e2f8402d812318ca3c442f98ebd02aa05ec05e866900de1c7432980f5087e3d7c67840a581423de456c8065014a0434089864500b6059c0a18171056219246088c6918d6031c21f864685630fb4772414380ca17cc7bc8ad9014a19140b3805b024601f42f585ed1d7a050c0aa80c5017a01bc158864d0cee191e07a86550e12192c323467798d210fc7af8c6a85630f9405d8247071a0ac2326cf7915b21914324c16700b601e4319464580f23de456c85ef0be60c640328695185a0c3432486451e7a3a3a324cf790bd21f9c79e867a814b01e434a8007178a2f2c02d8167061a02940b88bed07da3afa052c0070d2a2f1402d80790bd605ec33587090c9602941f283ed09022fb2050c0650d2a048400380a10c923d245ee8cd31922318c0ad8123021a01e41168c1b018e044c66b864d1d7a05c466c86d70cbb10fc7d7464d98c63244116800717ba056c05085f30c3b055405e806f0c3a0e3466a461d80f23b0c30e464980ca1a5432e464780f20292322c695185a0574319c30d1d7d11ce06380f2824f001c5ec4123808a)) (q (ReplayFast.packedGroup 6 0x4cc232506f826641b623185a71c7541ae03a8077199d41a605580ad03fa00a41e15067880a090c05d506588023292831c2bf063141860d6820ca0bf038c139505d84c60a6282dc025003206ea82cc28103ad415e0c981d6a0ab129c2a184d0a0a73ac403150519862047a827c2070c8d15c61ff82430a6a15c27ecc18d1fb1413602880eca09737346ec85251b752ef62df85b50b762ef2823c50d208d248e2828922a0932484823c51112bd411619c89189fc7037c7f14c1b817a306a07bceb501ed410e0c38239038906e60ca81b8a08316a4194903f896200aa740c5b11d02181281ec31f075140ee2748fe8956f066c55b50398a8a12cc1db85388adf206441681ad103515b62b680b90add40de0f8821ea06b013c04b4fcd8b66125c7e685d28c5b18b43024c2d806e30b2819c1871fe140c675381c6a05f06d426a4f3f8842122624486008d0b07843428f3ea05b09d417f502b885e16a2814c1672019409e168814e8dcf16d437384428247056c813403f807e048a813cf8f18e5409625284cea047061c0e250218ab6137a314c6290bad407e2ad82e31e4939b673685d28c7f00bc31f4ef184663bc280ec7331e99406e77e8f909e9f3d3c35450198266098c1624f9b9f363d1280bc7211cd23e4280ac483022d404e25284d0a023148428f84a509a9403e24b84baa01b08e47c6500b9cd209ca804c5b10c09401e1dc85389d0b09dc11c8e84a00b153404a83e2a0070b7c737500185a20c127ffc6990e413d867b085d69ffb06b42614ff385a23fca310c063067a18843184e67884e399a7fdce9d1ff33e4c1364cd98bda33627fbc55b0c093fd6360873c9d430b5c7504ff38266053a7f8c22d0e49397e0b081631cbd3fbe06e80d3029d3f9616782c48247059404381231fc93fb60c3823b038d2f3e2058bcf0dbd1b1e36386d49fd738cc1af4fe988060d7a7f3c3d1064a0f027f2c0c902493f8e22d8e769ce739cc0e94fe1812e3f7e168860085df05ac11e82ee9fbb0ccc2d44fdb88ba38727ecc23303993f5e05e806e9fab06343924fd3882e12427e8c2d702a205540688e769f9f04841d384648dc31b8434b4eb3859a3aca7e6c7210de612ea7e5c5ed059a180271cc6111c712f1e5e383a49f93161c1384fc786723f1624c84ba9cd7142c7e286f7097a160c2c385d31cd609c27e2c69d0e4e09c42c285d29f8316c42e84fbf8bfe05440a7804b01353eee1dc83e09f4b12947d24e4389a2133c02a8e429c97155424c8e4b0a513ee616b854d012a088a7dac341069200aa7d7c2e3061d30d6040807f18691c4637a87108e8f1d1c7d74c5d98ba018a7d8cdbb041235627d7cf790ea13e9628b84ce8eaf020403e84648e9b114c2f147479ef21d343a38f790ead36f620984928ec737d4303475b810201fc60a807b0046005c6de4757810201ec011801700fe1d6c3ab87630ebe30546dec5451f491d8e05980b1015e01fc29183090ec615cc1738dbc9f5715d42a04fa78aa2181a3a3cf790e8d3e961f083df08260d427cfc26f1f371a7c39585d49f3316b42a586009f2b01ec03f8223043a152c7b74f938dee1a727c8c25904dd3e2e03d807d02a53e261738dfa986f30dc29e4f87816602bc040807d08fe11927bdc49909793de616a8f5e9eef01ec03f821c9eeb005c01081b489c7138c2d44f738dfa1ab27b7c017004206ea312c6250e713d9e13d862b0e553d9621083de8e3700bc38d4f5f80f601f40a84f578dfe1ce27a8c23f033607527a4ceb101e53d0e027809a834306840d185a89e7f01dc1158f4a9e7b064c0ea4f399c920b5c04c4c4d8646313279bc07907da1b42797c23902d63ba2793c16f057e04ea792c5b90c0d37266e4836d1b9d3c7e20183629e3b06540fd4f1b9ab200dc6b447338e661c7a789c50b09863c4670285d2898312642604f0f997614aa785c6270e4d3c267ba80849e0b0f9c7754efb80fe090405d4ef98a8a14ea77ac24503a53bbe06380cb1a4d3bb606e8e769dd7016c7d74ee780aa00aa772c4af1dc317242d44edf815a02ac2b94ecf85a6153404682228c8b08ac12a864503c13b2e1158189040e078a761c0b9015a075400d806e9d8305b406b80fe9ceb0fec73a4e8582b63a1407b42ff82de0afc12082fe8fd30afc3f44ebf8a563af616d81dd058536f60ef85551b793ace1788263058539c61738e709d4302540aa4e9f91b2142c46945e788a6179a74ec49709793a6e229848e9d27183c3004e8f8aaa181a746c241060d39ee15385e29ceb0cac1af4e4b89760d5637a8702869b0d3400e83549c9302fc04d4e43864a0d3a720c5df0b2e134271ec2df056d38be04a813302a5389e2d884a70772118471385389c5715443024e278aa211ac3024e2584b20b8c13d43278b4613442678055064e0d3a711c46b1cdd387e0f882c89c1315542964d07894e14e267ec3b908c133de099846299eb12ac0154cf18b621752677c7210ba933ae2d6865499bb12ac254802a99b30b3c3004cd79eb20c3a66ac1f10a75334e088814e99a307c41614ccf84b60ae2661c19503f932fe03c8077197132ee39187029973126429742bb84c20b9c15d4cb584820afc79b4caf80f20fbc3684cab803206d2653c72905aa02ec03d8150994b0c8c7974c2b82f630ac0424ca1809e026264ec3c507920c941f14c9580a2) (ReplayFast.packedGroup 6 0x152416890bf22c2458c71d80251d8233d408e902f21de149a277ca3907920d14597845706960d0c8a682d122ea3acc7c58e2909de0c4c2e5917b0b5e16222e5c07d22cd16267c580e307920cd45ce85d50e421b8c21e85891f3d13be1a5834305a213bc2e5917122c5172e1358e3305620bcc17a82bd194d13be26584c506960d141348f250b9613bc0d282b105a20bd415f8c311c9e44c27c5c54907920d0c1a582d11f1645f485f8eb322ea453482e83130586169413481b509a14176168905ca17f42fc8b1517d85a23e2c75983c906960d0c8bd84ed0b9541761a2845720b945ee8b19179804a10bc7925177a2c20b0a5a2c1a503e602ea597cb2f168941760a78ec102313ace2a4917507920d141a5834305a2098c7599171156e41742e491630a3e42fa8bac613229945c603e8021225540be2a482d10e2e051470b83de968b2d142238b88879345341e486130a9240bc85991570b961524873917100f602447929162a2e739f426a4aab8b6216dc2d98aaaa2e30b442d185a7085e13540978716879315241e4902f80520074254902e8793453430984570a920b44873807b0122022c8ab83c907ba108405c80b722c6458484e802509560b0c71d80ff099e135418981450db2046a1e4c54921ce455c048807b229a0b441e4916322c202e405b8025213a03fc1618e3b062605147eb811aa2df127c2a9852aa2db0ff423f516b8a22232a8b4c511143d455e15091569d0315547405167858a0b1c03f9160a2cb01f403f82c6a2c70b448b0802b025e44aa8b0c26904d600aa782c0791e09457e2db85b514bd457612989e4a1cf439c1f04b0d961a27728adc32507853c962d685ed04d212ac2d44ebf8aaa40222b1c49f0ac63afc792515984a62bfa82ec2f120b9455e17882b0a2ab156c2828580a2a713f48a8c40306b9453e05a81771ca142ce2a490b2a29b16b42a48fdea297038c0a74e6b835a3c4c21d8e6aa29341bc8348549222d451e0d6850b228b16c489d51438a1614445a551418b6216dc557513f960e44f612989d4a2773d3489cce070e42161c34c4f13835a142c7898ffd226f16147fc51358096025a899c6870e4144c6037811ca25f06b445c512d93ae440c54d512b9c760b1412081fca25309647cf51258b624492893c1ad116d44962da8b84a24716cc2da8b92a2431694161511f9c0a174288ec0e31f21112e24f844a9f273e4c26050ff8ac643fc7518f24a13b42740fe505d85424172165c2630595446e7888fc4a23343fc7519118915f06b4457509d895642727efc5ed1fbd44662b185b90c0933be12c8eb919dd14262248b8a8547098c75982f10b8e0a8c55b829889bf0bf477d444b8a12112c2ea87270df6137a799c4970b663cca2e0c2590b82162a67ac4d709a20d2c67a4f939f2609ca88bc2d10266118c2d185a70e2e13541e88150a22b172414e4b2f88921134597511388be16a2888c49904b216f4880869d0d2e1bdc2c584310981443e0d68fff9ffe37ca87ec5ed21f944362ea87210de639a4260843b04e543f6168813321f9442e75e8606a2130b6c1614fc78a1e3f1a883c449151d140e2d98502a20b15448655103835a440612c826ca0df0b448374fdd86623f725c3c449170d43fe24f85630a5141a683482d10266054287ec4630b22180287dc2cd04c60bc416250f784b243da87cc3f3092143de0d3826ca1eb10b409c8462a1e70fcc1e145038a06174a878c32b07f60f0a56bcad70e793ffe12c8ffe86ab14341aa50ef815a0f22876cf4504de096452c50eb8bae1c847348f4504de096452d50e9a1521752873c3c907e60f8a872c0b7060d438e285850d16a5438638186f51f89437e16e8cd6a1bb0b8c66b50dba022135a86cc025004e080c05c83c8a17b02d405b90bca1af030403750d58242333a869c25904e143461a29004a19f105405d50cd8b56183430050cb8b7a0b8c30350c982560542863c3330791431620385809cb3396460150c385be3d3472a8c02a1830ccc19284cea17f068c0ca84d0a17b080c01483c8a177141485ccff7211f423c39c4b338892113459950b7889a2d0a85ace5b0c0d42ce1a28fa4a163156c2828e82a15f3ffc2eb50ad8e42175a812c515204942ae380870f8e1e16027fbc5b91fed42a6805872086ab12641aa8fc6a14f0b6c80e50a58a1e40726e4cdc91a29428e00e81baa0a3414408e4e938b563a4a850cccf1cb23cea1aac3550a5d427e39985d4a13b065426a509b89fa14641ae5099868a135284bc5551d05425634f826ea02f405c6f950938dfa1cec3034cd799ae37ca848c34b03661352847c7231e9942362ad8f24a1173dac6f850898a1622421cec119073a045265dccbb1c11421e2868fc6a10b0b9c79690839eda181a840c55b1f1127ee2d885b713f53fee2808ffa9fc317b47f04e718b7a39c283fc17501fd389e2a28e2697bb057c5ee4fcd8a063f32810c5b920413cbe02e8f2e89ef100c27b4c1b80f6306a83ec547206d41ee0b28128a0b300dc0424e2f85a238ba0cec19d20b140f61f3903ca0f300dc04350778a023a7283ac2e31cc141ce0bb87349e7302fc79c4edb80ea17a42f580791db504fe2f585ed0282009c2f4813f016e0f240b780649a0f150c6834fe382e23f8a7ebc0431fad1c6611f8718a0d341a404d801b003a07f405c83c2a0e3)))) (q (q (q (ReplayFast.packedGroup 6 0x2c360d68b0d035a2d048888a7094632e2c24c8a3113e6287421385c31d5a421a37fc6ff0aaa1ce486550279eae432a751c1a31cf70b442f690cd0b4e3816099918908cd1c3e379870e9b7b0b440a84b0d867213023b1c1a30c220b44895902702a2006c724876306391cee39d872916ce2ddc16881331c76077416282db20d211ac7518b7a8e772c3439d4a9b85a204ac2c4473b8e76276c5d0873b13b62e944ed81a30c220b444eb8b830b7628f40d6827104b22a6c5cdc2f106311cee39d8b19a2ba2c6239dc73b16132c2412989d68e772e6c0d182d102660b1471d82db03ba09045b5847705fa41c41d38cb90dfa1cec7478a918b7616f45484cef85a204cc87e82c51c76393c23a84771df52e6e4f4825316392c360d18b0d13b62e6c0958b9c961b068c16885ed219a2f2c89f8cef03460b442f690cd1796068c1688b8b0aaa36f419c90870a1a2c3437881dd1bea0b0c16d86070b7645644e34dbd95d2094c4d84cef83460b442f690cd179627641298b0a972f17145cb4bcb85a204cc8c582c517530bec17e8b6a973b183474d84530902103c2494b9b8346183416885ed219a05441ec845309252e5e306844f0a32177a5c5c60d089e36f25b7c60d08a639ea4edc2d10266276a5b5c2d122e2068c0998e4f01760ec423a9070968b0ce4594480d95362f2c89647638222124a394c2d1034617b42a790cc8627104c2ac42a3882e103c05d41a397161d8c189880d16d62e5c09981a30b4e28cc23341a38ec60c4c5cb813316d62eac1518ba905a21c5c8958e3b156e393c394813305a238ec0d182c505b616c440682fd16de2d12394c76306262e5c5b5872917392e2e3b183130546290e5c38ba88ec72e2c3b18e0517351d8e4688a4319de1d8a81fca99221e2752677ce0517152ec689b84bc895f12bc81f4b8b92aa23445218b8b0ec72e7c2d8912f0ec52e2e52188d105a204cc1628e3b05b607745c5893d889224f25c5cb8b0b6233ba5c5c9e1171606b42da8bb0a05f04cc1624ff98a16423c75f4f9383ba1c048c94e238b62427a677c5d50e421c7c3808df5197239bc1d3846b08c92ec68a590e8973b0a8c16885ed026645b471d8e8d0b221624232906902a20f4c32644c19ff213025b7c5d507621c7c8388df51c452c3e4be8af5131d290e151831317520a8c5da8bb113be290c58781ad04c62dba587cb0f0546290c5da8b9d0546277c0d68bb1026643ec5b7caa304b216f41388b88961f0a8c5ce82a3161e2ec424c8a4313be203c5da82d1026633bc1628e3b0e2e44ac55182fd156e068c5b78e4f234138162d3916c99df06b488182590b7a396c34b858b08d6109467b4b7d8d8618ea586d0e123251a16115868495eb16dc6774763a21a10d421b8f928e1b17447028f7a85472bd48cf82a306262e5a345c7630e190a8e34582a30c1e16ac189854f1f950a8e1518b9b0d161ca616881330e5246342d382c51c760bd48ce468b961a0a8e3458af505462e7c51c89d116fa2a540d685bb04b209c624c84270b161bc434b84c1087609c25e5c5c304b22f2a618c09102a928ce09982d1076a445c8b049db8e5245c416282f505e6466c05d468b82660b448b68c310b46169c8b88e3b22561c5c55b8e4f0d164682383c555205d1a2e09982d122da169c71d8ab703ba0b1416d9171146610ac2d18599016e453c84d815108ca020c1d38cb90e0e1a2c83089e121fe276a519c13305a245b42d382c51c760b6c0ee8a45146616ec8ca51a3835a230a8d0d19b16891bfe12c85c30dfd467e189916d0b4e0b440998e3b058a0bd42d5860f1f96153c394919d9df6466e1d8840120e13a8e2aa8ea2a33304840a751979dee3dea751d1931d46182a72dd0751cb644028cac5552127424c8c9c4990a55426e748909aa3231554295518f835a08348c78f7a986304cc168916d0b4e38ec6189069826641a4232516d82660b4467b84670b1245b22f1c5a70b3217dc8c582a50bc53ff60d68ffd041a463e34586f8a31704cc16891711d1a453c8c5518d82660b442338cf70762162423f518b88ca46261e98150a30f09648c2c1ad23073fe47bd50cf8206053a206c40d219d3fee12c8ffaa3030cbc1b24df99bf217528bfc253121545f61fe83c4a2f70fcc1e25179874e0f728bac3a7066a0f723f3c455054e1f9a8b1c04f02a545267da84cea2631554865511781220542746ce3b1d1a0b12877c34909a50c4e1898af50c1e4534497505d805245e2817c553175d2bd645c8a8384a62432189c31314560c4c5418b6e8c0b15542de8604950740bc0998af521f60c4c5b68a8304b216dc82e8b7108d6155480487370e7239a4391826f086e1752728c3071ca142fe1fe83c295eb0c4c4dec9bd04a62bd282ec13322921192817c31316bd138639386fb09c11a060c4861b0d0207827c5c4a509a53d962aa85809e4b006c014834e9dc316b42528ee09e1f3c3c2e94eb38b7a181a714c549003a02441a590e68c5318a421e4ca784b216dc13c4a498b66292250fca43089a287a539c44d14e513be7eb811486270b44189813309de30c62c4840108fd1626057914e89df152488b9070879301ec04080a701663d92189c3c9068a115c8a684ef22ea3e2c61882f106261622618c34b0686152416885cb217e45da2c4c58900fa02bc05880b3194d16261a583450686) (ReplayFast.packedGroup 6 0x16a47f7802a947727542a384a70a7e193426784d100aa06c426f83250ec60ffc0408575016a00ac0988b0c89bf0c941ff84de8c9b151c51d89d50a8e0b5c2d685e909962a74812864c953b129c2a3853f07fe15d40d981b113aa129c2a3853f07fe020405a8a9d077e00ac098842d161b11fc2314a9d9f722d7a524c2df2119275625385470a7e0b5c51d81b103663ee44ea84cf064a0ffc1e08081153927562a384a70a7e0ffc2d68a3b1f7227540d981b1034e13fc52485750bd2151c16b90cd01022c3c58d8b67077e0b5c0158b0d02622cb60448150963717a42a382d70102088c0448b1b077e2c3658680ba96370f041988ee504ae09b434f872b0ba63d3458cc5b512852c3e04082d70a8e088c04480bb119e0efc586c12d08ee00ac584c42d08c529262a384a70a7e0ffc2f482d714761ca47dc81b3036243342a880b50ad62c2428f82d709fe069c1e080271cee29244a68b0d029e038c8544b0d8ba63d348914a4d8b662e4a524c8d914923c2c5264b0981020efc54ec02b02622a6e074814e9493174c7a68a48949b120451ed0c518e128ee16b821e8ec702043b149d5834e154446688e3120e440434b8df5219624e23b1c42d00551ca616b84a70a8e07c429d87290ec604cc83682c7049205dc61e47638ec627545af476393aa1d8c2a382d70bd243345b34a31a11e40223b1c1f1094e151c29d87290b5a14fc1ff83c106620c942678a3b05ae1d8c26a85cd0552069c0408223011228f422284ff0aa207c416b8a31017604ac16482c704ae0b6c6fd8a4c946313fc22282490586095c5184a4da15e28fa51ec4ff0aa228f4163812b028a02ec2b58aab0ba61c7c6fa811f0db21234235900916d119f633e8664947b30e45ea848d0a2e107a51dc1f105ae17a41318ee517aa0b0a518d0af14511d8e2e687290a8e16b43098cd88e53129c2a381f10a7614fc04087630e5227560f88fb892f30bcc61d4763873a0b5c099906d18720b1a394c5ad0b122d7a2f1c12b058d16262a385e91c71137e7dc83c0873b0b5c044822283e709c422281f3034618442478a9b0926103c20b82d1090204cc3b181510b2602441ec8fe083e709c4222839d03e6068c26f89d50bc62e845998413062631c42fb8a9b09020ff41ee83351e2628ea26fc271073a11140f984df089229345c244df873a09c42f18445161207ce13181a305a204cc0f98e4f1c760b1420784de83e70b440998e3b225616240f98b6a875f0f7c64e83af1c590e763948271073a25e44ea8a4d13b1284e2d88a3c93f3142c54e4979888a28c21cec72904e21114518839d174625e48a089f892f325e4509439d873a142c2268a4d144e461c53e4b078aaa2a761718dfa9463068c16885ed0266054451883d9079e27cc8388591090d0e760d185cd088a104c51881a3062617dc2098c7115360b447af848101720ff472883df07ba3b040a282a9073927e628589f8949b16c42858a3d886a446a4d7c44d089226ba519c44d08922cb2394c2710bc611140d182d10bda1ca451985f70bea28c42438a4d0b4e33da519c72905a217b45198a3d0b4e164c4f983cd0c0128f60d18bcb19dd1ca658c84990e5228f2518c2d1026616245188e8c8b13068c1688589091928ce22284930345178e0d1860d05a217b48668271088a3a6c54d8b9d0bc628ca526c1a305a217b4099918b02a2121c1e7907093f306b489d480d83ba20324f9c13308cd275e105863e901b0e9c29746ff815602a4183454f893214a2138c6ff13b620340d186ff0c2209c416885ed13e6169c2c986010a9e28cc4eb49f38ec6275a406c5ed03461bfc30882d113e6164c30082630b4e09c42a78a33101a27e24f9c6ff0ec6068c308827105a227e43b189db0346203630882d113e6443c4068a3e93b7068c30882d117351d8e09989db0ec524ee213893a93f320344ec49f3953a20362858f53212d1bfe13886ff04c627cc40689d692f3094c4bc49f38dfe098c12b827113f227cc52684991312142c2db8af50862446a526c50b230927ce24c89f30a1616dc6f9911b0e4210c475c49f98dfe20362c982d10bda28c42a7880d0c01275e81f8a3a8dff1bfc13882d113ae27e428582d104a6175c39089d90e02155484b8ebd2325292e0d6914493f328ec73589d48dff0b440d1827102660b1416d8e3b03ba36f4041850b13f2292c37f8fc10e3e37d4737846b20e241a41e78c710dd91bfe37f89e69497142c16881331c7644ac0f982c505b6126484b8253138a273c5b5842705fa2c3a4fcc50b13f2284c58d89a720c244cc7e04a358b9213f24fcc50b212e285c8c789aa93af2c2c58385550a163a0c7e082db0e423e4c161473b884e2bfa37fc253163509c639d86ff0b260b442f682710a9e18045b3880d8346184413185a705a204cc67b846708ee11d404083c302a2394400e80ab013509c6131859304ae169c0d182d10bda2034308860113f228cc5d08ba51522275c5c181ad04e128ce1688e0493f318445258a3513f2126421385c30b161bc48438313144920361318257101a28c43948499163128c62d38133138f119c0408a32901b28545258a3513f2293424c8555084e16ec81347299706109c40646ff8e52068c2cd8b6f0dfe3a8c89f46ff8346166c5b781a304c6095c73d849914622e2c58689c71312268c4ec84270dfd)) (q (ReplayFast.packedGroup 6 0x1f413182c8a45b34ac25c8d349f5702cc058808100fe3eaa915c0b3015e11fa914c07f00fa0b3c1635227859a0b1a67ac54919e948962a484cea12b3f1488d86f90b0a4252911c027085646f623391bd08c121f6440908d10f9447e88f8fc4a3db143c8f64e4b87c60f7c19a83a71c9504e6167813903da45da09cc02b0272459a1d8c3b108ea1182831c2cf20c6088a910c4a7004e07c41358cd5182a0b241ff81390781487e03f8081182948761ff8bd4a42b0db490a521b876614e234cc6f30d32161c25f418f830e063c1364efd8b6e3bf4880512fa25e254290cc58704d9485e2d685ab0a4147261e780bf2391485667280552411484e0c39211845a071a907c3d7194148361c0838b19c9482e2fa8177091d48262d68b00a40f142c49f52058b920a7a901c25b03be0ae28cbd1971d1d48062a38f0f895a14ea24fc49f0aa61414787512da25a37c28ffc1ad176147f60f682c8a3f7152c26851f9877241c26aac1711aa906fe2f985f1043e06fa4d2c9ab211a26928fbc5ff02a147d6014802100360b448bb51f383263252363c31f075a1b1c19e5069808641a28f8c04d1c9147be756832500c947b67e3844d223d47ae17382610565444e2f691131c7547a62028f40a3cf152426b51e5879e012c72451e38a0247862ad85b90845477e11c81ca96cf16645b351dd806a188618f8620a3b70fd41b14ff59fea3eba8eccbed23af007403746938d26257c2808964a3ab257c46c81ad11811a4e285850512b505fe0bf866b0d25474e06580f4a3a3032c09241f58ad607d429d51cf85aa05428e6c16f057e31928d6c4cb2359472e2e68520a3930fcc20f51c7827e19828e2c2390da1470e1c08f5ca38300bc03151bf815202dc20f515b87e6456a15ac261056946f60b8813a9f7b056c7de80f2a377385c24951b9808e06ec0da91b78a96133a8dac2d70a8e43328d9c60d092546c60cd823f03a545c61fd832b06c91cbe1cd872e9d7b150c8b8461b87e2159a13ec05b00ba09f2214ccc50c3610a475e51af8772119a89cc24703b12ec689c8583176144e689c85d2a35b01540de51ab839e06d27abc5f709a10cce2d1846308ce0ccc85f46eb9eae1822238c471024a3b4437551a98ab614147c451a78aaa1c3c7bd47118b021c4425d51a582d60fa41764f9d87d205ac7ce5133877e118277bc16b05d23a5a35ad08d1dee41da0f0c2a10561064615681910d6a078274bc3e91d2d1bf624c86f70dfa44cc25e51a18aaa3db67b68318a15742ac294519f80aa365a8cec60d089e177a312c5bd0c4a39828cdc1f703d2068a663c059198d409e03f807b043a1da20ebc031019204948138062833b06741b2918100520a2c0eb519582d210fc75e518f8702303a8c6c0c902b204928c5c371188946260b080f4a30f14d47485171894e14ea8b6c5b51f3545762568cd4a2b304cc2d382c4a29f04cc1688cd2a28b0b44162514184b60ad2221c427088544fe7b582b2a277096c2c5513784c20b7413c5133a326069c896c1dd043d33461678cd099ab151c66a512389f22e72888c095190944363088490a12315348484c1b82ee306a812c2cf20f93eee2a28fba9d37183474d4eb78a9640923a6c5ed1d6d0a962e3860d054a1d3287fce3f00c93a1602e8e848c3f016c30f4e5f82b2397a87ec36d21c300d403146798cf218d46398005038d39960238e64a16b15442c050a980a60d3a84fc1e9058d1cce3998fc0a1370224113508f80f602041f0508780fa0204233506d81f60a722e5c2d100fa01fc05780b1187a172a834c0bd013540fe26b84d109520d3a14dc5a50b2e0a6a813ced10c612a8e16a815494e729cc55143c7878e0192812c4ab036213425dec02b025e459a526cbbd14993fbe16f90b51e753aae235848e95cf11242268ae68dc31b8429546779d5619da7c9c25b1f253f861038c029e1701f403f8e3a9b2f02047854d5582ee0b126a7cd4f040e082c6aa4d4f9a9e08246cb497f85c60b7c4bf4f9385be0ad20dfc065037e1a22584c13116113dc63008f7102a13db616d8dfa9877129c2688c3b1ecf01542674eab9d563a9410486a89ea700ec0434cab804a32aa7a7c15102aa01f475b80d11e32014c0328f0b864a00aa562c44d15893b961e384a9064a135275ec0c701e93aee1208202837f17a40df8f4e9d6f00a401285eb1cee3aec05b8ead9f5a0192751c3310781137e25384de9cf70a64085829e9cd709140ea4e258b7a389272cc3b507b9394621681311ca242fc2334e5188c2118c1e181311c65393e09684629c0b16c47b38cf09bf317245d185a895232a444644dbd91de240c16e89169b172e8475b88de99df0a7406d85a8993b2e8c14c4c3b894e14fc7be84d0974709945d14b05809e2c125e5c17502392e9607d811689bf137c29d4ba384ce00aa5d0c2e305ce23c25cec24703a92e6e2d88df88c5b16c43164b9385be18247b682b6970b0aa46e94b8381d205325b7c46b14612c6e58d8bb496d702541ef4b678b4e0a625a3c2df21060ada599c2df05c6294a58dc44d168d2c3e6e2830d1b152c3616f82b2953b1a8c39c4a919e7623c251dc0d301aa16a24eac5b115211d8e691871b1ac1193679d82df1cb1137e2a384a70c9a13440d884cf00aa14fc19289d501020b5c2d685e909be1d8c30086131476129c2d685e90b8a) (ReplayFast.packedGroup 6 0x136414080a31a7203f4696805d02ae102c36d822d0da10a0603c927081470a04051838d1a150a060518d0b015201bc00e80190a4e0a0469f8e17245a34d405b80af084246fc67a892106de411c2298d3a850303f4696822d0146342c1d180fd1a5a157469e835f050201d40058d2702da05bc6928d330cf209dc273455d8aba05d4692455d82e2349c0bb8d3301fa34b413b855d09cf3ad469980fd1a5a028c68586d9208634aa140c0a31a1603f4696805d02ae326471b84e71a4a0a0469e817702e234cc2ae8d268503028c6858d2901fa34b433c8eef02de34cc1408e848cf3028c685815701ea0a0621f924e814703f4696805d02ae028c69f82811a6605bc0bb8d271a7a01d41c5835f1eba34d411680351d290d7e1f883ed1a8234dc195903a850334a40ab830d03020d7c692816d1a4e01d40ba8d3d01fa34b411c805d02ae199433586d10cf21364140435f81fa34b40ab900c85173ac403340a3851634dc03c87151a7a028c05b835f1a761f1c7cb8f2f994a34d23e3c0fd1a5a01740ab862f045a3cda1afc0fd1a5a1c5469e837b00ce18bc74c86511e5e34cc0b9816f1a4a349c21f8eef23110a2e07e8d2d01461bb41c08d35006a08b407e8d2d00ba055c74a80751a4e05b40b7835e839b068410140a3816e02a438a8d3d07da34dc051836706e60732051c0a31a820a2c7e1471581fa34b40ab817502ee34948068d328147028c07e8d2d02ae0fc469e817502ee0d7e7c68d3285173b640508651014603f4696828b09b23bc40e381cb1a5e0614007835f1a4a09dc69981771a5234f438a83ed087e34dc37683891a750d7e0ab80b502da05d46938d3d07da34dc29a820305270aac094428b81fa34b40ab828b1a660a0469e8175201a3492145c1771a7a0a061f69270833f0e248ed40fd833e03f46859257250d03f607e819f1a5205cc69980b518e618dc311828103a646c40c98d2f209e34aa140d257033d03f60cf80b5015e2fe45fb8033006a34ac69a819303aa074c2e4829301fa3b9a0ecd2551a65067e0ec915b033d0766692811703b2350493e912283b3342c0ab928503b20a0400080030462187a140c1d902ae0a04639800b1e910a0602c815703b21f1c74a8d27047a05bc699419fa50e2fe45fb811905020a2c0cf832f22460d7c944d2511a814a1e05a819f03a54a161f583ef1a7234dc941c3890dd9076613a80b503b24a0c2788d3ea50715ec6a080b7016a13e42ba5281a36201dc697527fa2b6342a93ec4f9005245b293dc4f922d949e60b980fea4ef0f9c18f83ac8aef091c2bb524d8af6350270ac38d23ae38525f4c38d1a710736926841e81f3091c92d400d82ce016c13b800d1dd203e4786800f03990036005800d17d149d60609248a4e715e469f46738ce6018a938d1711a6d49be0af8d28a4db0fac69c4013818234e41c992608023004400980f51d6a071a934ce131a710d7e1c984f11d860d7a64ecc9d24d249ae0858d30993b042464e52638ce6072a64ecbf917ee327469c926b1a660a4414b832f1c25327608383e707d634dc6a08081065645c437692630b9213e40358c9ca4d3047c1448d2d1a1609d41f28d3b17f22fdc08f828d05060a1c699926b1a720ddc03391810c5e1364934526b84ea0f945fc8bf709ce342c08f8289051a0a0c6969181065e13645f68381071634d469f8f970c5e49a676c91dea4cf07143398066a4cb0cac709526387ca02041f483eb1a7a3504195835d00da30e2773c3291dcd49862bf8d3ea4bf02ac0568574833f064c695925f0336006c03783931a7e067c1c384d3245a34bc695821d040e22ea92fc19f033634bc0d380ad043a081c92f8393070e34fc269922d1175497e014835ca4bb0d74056806ea4b715f46a052598afa34e292bc2891a6149561428d30a4a70e1c0244fd580ee3f5263cc1cb0e3a3b640008c78a4a315ec69f524f9a76456e0898d3087970f2c8ad524d879634d262ec001001a3172925c0671a1549262bf8d389f1b3e34692524785a20552323cd2902b23b0469344e7820e34c20bfc647061a05740bf44e389ce138a922c3852075490e16b808902a949065548b1505ba2b8a91fd23f14ca0b9c55d523f85c60b7c52c497f92fe26044c882e7135525fe4bf898f05ba267a55ccdf31551298e53182e71571203e167880ea47b0c345ed45658b5a159291dc05506a548e602580eca46f014c076523182c23b74092520992be112449f516d88060d927fac449166139561e790f0960716ac1548cc895ab013c90448af88a6177a407c2c902de0b0a400c1a720491fc616f82e314ad1f9e23e8f8701751eb606e813a8f3b2b5454982dd16051e1e46488af121d0126024806e88ab0e0426741bd88aa02cc053808100f6007c00b807f004201f43f380e301da47dc0a885f905a20b5c3ce83df211e1eb44009231084206f43c383951a9d1eb6059802306260d723cec4550f3a11243f8479d8f5a1e7422a4801889220023f3c07b00fa05343a147cf9be639546f8479d8f9e45b43f8478788aa142c3ce47699fea41d222ac4550f0e203a22ac0b300460d94059802306ba13fc3f385c500f601fc27f84550ed2177a3c3c0b300461e1c1ae8b9706c948d62a38c349c1f153470747698bee17e4111877504a61da2919c5ad0a9638e2918c54907920d14847522f80fe))) (q (q (ReplayFast.packedGroup 6 0x4c0068c9d01fd037606e8724848f139c1238d4105ca4962323c15d1a510b9627382471a820b9492844e789ce34e400683f50176008c0de8d3f09e20e2c62b44e7a4c213c4273461b86da0c7c03185530c5e1b0c1d64567830e00cc03181af0ce218da27dc55312d503f607e8d3f24ea13ec6a0840301fa34fc0de8d29001a02ec1148247048609246968d2f1a6606342b384d9038e3c34348904f1a5615fc5f485268acf03f469f92490182385227dd25101fb13ec2b38d41072603f481d456789f649622aec39309e23b0c1b144fb874603048ec44e789ce1aca27ac289023d108669281671f190a4e25384d483b334fc27481d907f202ac2ba41d99a7e34c40ec8d3b07421774274851e83b334fc1498d0b1a520fe40ec80670c6a19ac21083f9001a03e405d4421849234cc206c15d0d190a4e5fa83a3003a40ea0ecc3711a6a13a4626418186464912094c01f1a4903de07b8d3d07da34dc19583e518a603bc08b40f98026008400b8023037a34fc274838b1fd503de1f2800d08fe03bc80a40dd800a3a52009c1291a4a004c00fc15b1a51004e00f8d2d0026342c07b818109b2076401380dd08060d741b38c5d1f6503766a0857b1a7e3504013857d084234e200fc18109f213c4944401381ba09d40948d25004a004c69982771a5a0a4c0e9838d01f234e2009c2930302007c006835b0726004c69f80bb04924932149c0270032497211cc0ad06b903de11c80f71a6508e611c8d0b01ba09d40948d25004e009413b8d2d03a603e493440f78472342c1f28027003e003407b80bb04923504709926c81ef004c06080f71a720fa469e423984720f9401382928473017c1f2862f1db213d469c82391a5a030c20644f5804e0f94094835d00be11a61c48116881b060426c80dd0252349400682771de234cc77d8d2e8303009c1b281291a4a076406283e508020fec69e8d3702d201e477583f51a7204a4692805b07ca100469e816903b20fec69b80790da218bc013843f06c234ec1c183911a6a43f468540dd81ba100469e81291a4a0f940b480c503b20fec69b80790c3d0376013835d06ce037471b86350302492a1afc38b070234fc7cb8d3484730fac2ae8d408303037432c86b906ce0e3469c835f047103ce0318005038903760948d25004e2fe45fb80f302c2349c06e80df06ca06042798d39055f35041c592508303009c5fc8bf706ca13cc92d40f38252349406280f28253009c0948d4122da04a42068d40825304a405c80db01b2009c5fc8bf7030234b427a83648527019c1b3835c8303009c0c083eb1a7207962109250830304a405c80db01b2009c5fc8bf70302342c2bd857d1a7e34e41d18e348303060406b8d2700ea076409480b9004e0d941ae84d906ce3eca0c0c0d7055e349a094cd2908d2350400f800d004e0604094416383ca34da094c0d71a4e05640b18d370252079626c9170825313ec696805d01ae349c03a81d9001a326476e81291a66031438e827505260c220b1c4691a820fbc1d3800d02c604a469984fb1a5a035c69380db03b20314013836509b207945f28d3c88d3058c2ba840d97ee2fe406c80db09e50abe0ac8d2883cb017403a81650e3a326413a8edd06120aac83d416389f634b40f28d2f01ae349c06d840107f6100c69e84691a6e35040b2852502c6252a0f2c1291a66079469882870c8d07961fd80d71a4e01d40ec83e509f634b402e8c991dba0314012816304060aac83d81e482c734dc1f2807503b2017432781430a46058a0f2c4011a79058e1f283aa825304a4201812901b603645fc8bf709e615d4094cd410252035c693807503b2058c27d8d2d00ba0abc32781431e961bbc013840d1a7a079426d8d3f22e20d842108d37070a34e481e8d3483cb180c0ec861b0a460792206c027183d0abe1f792708253350427d8d2d00ba035c013801f001a13640f2812903030f941f883eb1a7a34e423f8dfd17d904a629184d91a82349c0b1807503b23d2c64c86ef1dba19ac2b38163018a04a469482df0301079606b8d2702c60b6c27d8d2d01b2076401286331a5e0634157867903ca149469b8fd5004e007c00683e507d60f0c69c840d17d919e606286831dba04a2319c2031fca07f227dd2570c6513d627a84fb0b511576013927a83b3157433c81d90aba009c11e927b1a8119e62ae82290c6700940e9455d845a34b2273c02906ca45b41b08d4107ca49cc1b38393070a342c69a8035179d10861c58bec86bf15fc2be8d3f1a820a062749170847334dc1f3840a81ef303400e80f71a7e2fd407ec32b1a6e0c8c69a8d3907ce456c69d836908161b747db903c81ef492460680c123ad028e13b80f723bd003607e8d0b001a0d9c0518d39015234c40898d3b00920da469a40fd801a028c69c80b706ee0db47978d3a813f0e44376400d81fa34b40518d39001a0fa469e81771a6605d469282771a5205c4777830d1f790036694800d1a6605cc0b781771a4a3bbc69e809f17ba34ea04fc35f24fd0036140835f1a16003469480fd1a5a01740ab82390c65003607e8d2d016e01e403a809f1a6e349c195816d02de05c46928d331a7a003421f835d072234ea1afc0fd1a5a0d7c03a80010016349c0b6816f1a4a34cc8298c6886bf0a0407e8d2d02ae3ecc11c8d3302e605bc6928d271dde019c91886348503) (ReplayFast.packedGroup 6 0x39d20f9c4b703e509c625b82708db7163c36d4ecd8c22123a761c41918e115de27c85768cef3b3433b41f5896207d275ac5e923693ac61ff91868b97008c2e54a4d8b9a2932620c54318813abe2f484030bd638fc7a080649d2b02fc9074e85871614825dec2d1177933be1338cee9ca300647284e758be63d3a2e5c0170b9529362d88a4c9cbb18447e94e4f8dda3d741ef416182c2474a71bc2090e1138660b78efa9c2b11747164cc3848614d466146db8b2e16942ce86da9bdf1524209834507b935061d1839f200934fe35182789a7b15347ef4d3b85ce42c269cc1cf034934de22991b29a6b0a9407f4d33874e34c620983dc9a5f038c8cc4d2d8ab637ea695c55b0d1534a62a68cd89a4f124c70b81169a4b0d341a8804f07bd342e2a483b506860f8264ec15f02ba1cca387c5550e1e3f1264cc53f0a72090c2ba468b8d16160218dc55b0635186603b861898ff014c1a84c7983f20692639c2d1026644aa634ce5d04f131762a28fde8527150c1494c5384c23ae2626c1ad0de639a490c84bc987b12542c18fa70a752fe60948be58b4646ba5eecf8119e10c16090920284ff09fc2fa8bdd060a09240bb8be505aa05dc124861502663b54184427f849205dc5f2840504fe12025fbc50d0a162d5213fcbdd049205dc5f2830505aa055478c840505e23f8c0cd86111852172463f85a904fe0c72240c48102660c22182c24902ee2f942028305026612025f4c15b02f92f960a891cf20012f760bb8249080a30e477d807d239e30f207ec4a7025215241498fbb032a013410880fc97a713ac89c4141868a479a09dc13b028205c42304bcfa08a24c25b5c32f06b925ae3088fca8fd315548c947c787e60f0238ec3ed07511c560a8804b029d1c46028804d02a51bbe0ef916e8a5714ac7b982b28133012c04c46db865e0d82368cb3314bd1ace29f822507fe3f9a348c4771c9d1a0e2a290068cf300a40fd8201048640e2338c4b5025119962858dfa8cb30afc7f1464f8de639a47e484bc8c8f129428b90ee8c3f0b5c0a7461b859e087a273c40709190c5e2fb85ff062d108620983e28757153420f435f8bd247a4181431b8a02125c38842af84663f52143c54b09a9091e2a88ebc83cb155486241d984f610fc7304125863604920e9c335074e44420e5c1df23d507160748ea0833705dc23f41638a8e07c429f41298772310a07ec097015602fc72381fc81ef02fc04b40dd8a9a2daa00fc2d50631004e0278d96801b01ec16880911779002e1d980058a8a0c52001c003045e34cc1158d2f046235041168d2d24aa37ba001c00301fa0374061800d01ee3492001c00d1a4a007c00580051a5a004c0068d2501fa342c02c8e95000600cc30f8d2b04ea0712009c0dd002601dc03a8d2f1a4e066c79392430fd100160068d2502c60c2c00286350cd634a40ad817a800b03f46858c73025200040024163801600346928163003e0012094c00d0251001606e80ad01fa342c02c86d11dd23a543178f0d000a019c0e3836709b20d8a0b1c00d1a4a03f4685807700ea02746978d27205a3aba005c0fd1a1600346928d3302ce002c8068d2c8017002c07e8d0b02c600cc69581c58326037405581d282c700346928d3302ce03f468580591d2a002c0068d251a66058c69682770edd058e940800b9a66058c0058275001a349407e8d0b1a520c347b44163801a34940b380fd1a1601643688665001a34940b3868d1a5103e60c98ee6801b49ac009800d01fe327413a80dd015a03f46858bf917ee34a408f8289050e0a341418d2d1a664604116815d09b231e206ec16301ba10049378d3c81bb058c06e8d3901f234940b3816102d234cc6938d3d00fa30e492d40f981ba34e407c82471a5a08b407e8d0b0026003407f827503b218bc76c8abf038a072c697800509b201fc8b88bd3017634dc69a82430c3635020ecc0dd1a7203f468590fd00ce34d41b38f5a82c7037469c80f9048e34b411680fd1a16076469a803506da331c62e807902c507660f28d2f00fe03e41238d2d045a03f46858059001a0c8c0ec8ee900f234dc1fd80bb0486350415784d918ba0b961b386ec855f01e469b83fb048e34b4626878109b634fa0ecc1d906ba037469c840324b5079606e8d3901f2091c696822d01fa342c02c80771faa3ba426c8e9921fa34d419181d91fd2496a0ecc0fd1a160d9c58b40dd81f2091c696822d01fa342c02c800d07ea03740ec81bd0176090c697807703ca3ba47ea8e9909b23e5c70c8d3483cb03741fa800d03b206f405d824905c90376157835f03ca34dc6a083f5001a03741728efb1a5e14941238d2d01f23bc433a8fb7075503760f28d3700f20374157835f89b2476a06ec0f9048e34b411680fd1a16016406e42e58c8e34ca0f2cd410656079207cc2471a5a08b407e8d0b001a0f9417284211a663bec69784e71a7203e41af8d411c320fbc69a8d37006a39d4639838b0c5e34fc76c84db1de1139e2738d3d048e34b411680fd1a160b942108d3307d60f9c6a08d37010230e21afc00d01f235041f78d3707ca091c696822d01fa342c17284211a663bec69784d91de21bb476c862f06bd03e62738d3d048e34b411680fd1a160b942108d3301f230e2273c2471a5a08b407e8d0b05ca1084699800d07d20fc41f68d391a8234dc124879685cb)) (q (ReplayFast.packedGroup 6 0x3a3465c924b0e2a038c6be8f9111ad288e511915d11ad28864f689830d4e2bac1718b2516722cc42248df71c46155423591f9169527b64c186a7169e2fdc92d87211cd2289c8ff8f911372038c5958e2f1681260e42e8a7523be29f45108983149627b2510c9ed1762069c8248a6c93ff15442ad855514ee457453c49b585ae264e04a8150911b184400f46a78d4e2b2453d8b5505ce16f45a68b3f16521abc59a488783ba30f2353c6a711164224353888711222232443c6a7110d21ae308831c8d4f21ac35388e1136a142c4c9826113fe11242d884371cda286a4ffc2e70b623f0439987210e3e11ac7b586a11e5a47ac09081dd08c610946298497093227fc8878705194d27fe50c8bf911ad26d6353850b10d6264c47082610b6229c421b8e6d14391a9e435899314ea0b9c8d48b4916721a9c7fa8b9b0aa215545618bb88d4f29d451082e71ec61a9c4da80e302420b540a74993969e29f45fb8a270b6e098473691ff01c626e47508b2a90d72b1c52789ff159648642de8259149639b44c9886b01c63a845604b298e7a181c8468e8f0aa22d445a98fbd16512cd617385bd1e5a47ac09081dd16522fe459a8b53084e3a3c24c8c530e6d2236435889310ba0b9c74185511f821c7c6fa85b11a763a3c446888f1f7a220a157c2e704c216c46fb8df321be1c8438f8e7102be3dac35083f123d60abc13c4ac3895a1a0c59246fd8aaa1bf2538ca7115862cec1738b40967709842db85d10e423dac15981dd0e3e37d45a08f890aa22c848d48e8f16762cf42568ef8a27344e480e4bf797ee2d3a92dc5d31e9a16dc53e52598ad215ac05d41238066048a18ac56907f60c5292bc6ed062908060d082008a83194c2a0524fa49e232a92ace77239d49469209100a49f06b4458422585ae08924dacac7169a2bac53a89b51441486690c8ac8944b28947998a22a49b169c5b5524b82de053a448c891110b11244425249834e3a72922cf7b2483069c824523f876e31fa62ecd2918ba07ca632cc6508c948c68df8490a45b07747dc49b585ba16dc12d8e6d0d4e038c09082530c3e26d2562cac51591488e0ee853aa433142c563520f84b6446c21d8e6c844b153404a8224a3bf142c53d51db817e107a2abc2cf0aad44860f8912102c54566168915913e547662d389f29a4b349472351d798520afc8d74c298a8a0ee4094853d095a30a28e6ccfd23f2168c8e64b3788922cda8e9c40508fd47361dc8129239a11925a2cb45169944ce8a49133005546d62248a1aa327094c4584fcb8a8a3f2a123c1dd048d46262a38600970704bc5c15187a0de33dc0f69148a2df15241f14a35839e28d28b1c25901c639b2853c46b214d450e30882d5063944e62358ecca25f04840b3501985a24062895c2071be1438e0a78f3902993e3612c8f8ca0930b5c04a854d044d3cf616b854b2199138624b84e09d471a0c2d18cfc9cd7125c28084ba9afb169c8a48d7983f238ea39ac05322c5155e0f88e1f058e169413181770e6a3352204c557081216026bac5df0b2e134a6b7c4ab032613424e4c4491391351e89788d09773450c8718bb8973b33242b2c5650a1641222b2d047124d15761a8834f0a92404a11cc323070e08e20cec0470326067403780ab015a3cf42ae8f5b22550a6e03980791a8d075622c83fd1d4506760c9913920ae011c0ea80b91cd62e7407783870aca157414d91b90b3a0672549c5b51525190e1f3840b0c8602126a9c07700e601e46a94d6384a620625cec387032615745ce912b0326011c82b81d501f606ec0588cdd23712e762ae8387032644e482b8e6b173a043414d4b9d8aba44e482b8193173a39ac1c380470376310414d82a10226358c6bc8d7d1ade0c346ba4d7d870e157489c819320ae39ac14d8113173a15ec6b14d799222154c4894d639afa35e421c8d62a2db156c27d429b853646e289cc55d2271456e2f585a9229310b4215802a9bab15f46ea5139870e064c895c047037612948dc44218a9a1082891c8c104a62452877c0d51dc206ea862c4a721633cdc64c435f86be019283dd04d246e135224fc5b3093d419e0b183ff19a9414e02681baa09f063411981e2a08b02b4054847ea087151c25a81ef0a750a2e14580f4a05b018c8e0803100052b6e16781f115b5405621680e09e3301fc83347ad887e058215ec16f057a1eb20edc1db1e3221d27c0cf810ba1403616682c29bef37cc6fb90caa00f11344d95001a346236a7f5c449146d37a62bd8de89fd30c048b08e8c9fcb02cc1de846508ce30e42d185409fbf11d42324fd580ee08ac7744fd38bee124a7e4c1f11d792b5e56b908c9f5b05c41fe8e79004e3eb27e1c3df206a0f727dec3b900093ece0f784b503493e9e82a83450a3d31a6634830e856f077415b4f8d8b6e39b27b9c51720253da61a282929ebb0aa408c4f5987fe0f027a7c5f90d4b0fd43524f4b861e3d647a64f49834e404a79bc56b06293cbe75b914888ab0e2c22a4bbf80aa2efa0edc1db1e333c6444082e710b50ad64fe8f2d13d5059e16e82b48147059c0514f278a162ec278cc2df05ba219a786c5a504ce4522777cb9d053d19be115866e9dd748fc92040d981b249e2773c2e71cc12a4e2db85b1152539460ac817c83af05640eb43b5876a488a0dfc5ed037d00960128e509dbb0b5484d4e758bda) (ReplayFast.packedGroup 6 0x46c5908b27165629b42aa85b104b22e6c7cf82e701c63fcc5604a259b16181a511c5cd0ac9278e1808eeb1b89228658a8bbb13c62b8c3dfc1df0f9d1d4e1a192248dcf3d4410f46a7995639f40da842f1c61195e15082988ae7013402881548a5b1294191915289af152426b44f583be480c7e7852c89e703ec0748752898f18447054283a292118208dc2830236248c45086a709fe11442b984f50b2e12a425384c709e62f1c0ce8a4f0cad13d608d86a70dce152427a46e78236248c35384ff099e0d1427a45738236248c35384ff028213d6282893289e7141422489408507046c49188a10d4e06f427f85a504ca099c7868fb50a96134c8dc8e7d08a22f1a08dcac30d4e046c2a58e7d099a150c2ff85f70be21efc85984a5114216b40de84ff08a2288c1d2841123e20a0c5d18df9036a10940e78a350ae615447a092050206123c0aa846b14f61b9a141cac30d4e046c2a588a10f7e42cc22884cd1446014414184ff074a47c42ff815514f50a0e2798ac300a21a9c08d84cd0f7e288c45084510a9617dc2f882831dc2109435384a50b92228427f848f09ea11ac27e85510dcd0a0e141811689e72b0c02886a7023613343df8a231142114408f411b837a1efc3538fa506822b0c02a8ba309fe1294450811b1d6e3cbc228838700aa2e9487783811c35046e56187bf023622840de86a71f4a0d0402a8ba3216612942d684ff195606d46b78a35144a1544757838109e610942178c7108d6116c0ea86e718763b7c7a08f43240a040c0a68a7b8892209a373c62d0dce250a08dc8a108a206f43538fa5068201545d184a509fe29ec75b811b1e5d29ee0de8fa5068201545d190b3094a16b427f81b5146a28942b98eaf18760e0427983c108b231c2510c5eb1f311efe3538a7d15861a9c25284ff099e01543df89ed86460d3a3dfc4ff0d4e2b0c4f68eb70f7e12942678055037a0d0c5d1802b158e13fc3538eb714423a842888822944343bc08681110dad27b627f8a208f7f2b0c35384ff094a133c5108eb714f6015435381bd06862e8c01587bf088a046a3dfc1bd00aa1a9c1a18ba30b9200ac07d87bf033a129445085ad13da04541a1805521de17bc832835d081e1242561c6a709fe2284561845115912b2e224892a9593404c2fb8f8b0702124a563c511111115ce2e481cf146a15cc124829895871a9c27f901314fb152453dc511123129de2888904914322845384a0b8052282a53ac54b1e5d293e16d8a4f1736155428289629417009c00e8e7d0a96282a538c50512a5293e28289669247144449148a18d4e2284513d0b3125d288e27f84a509a631042e481bd00d6067427e835b06b23d045d186569143288c35384ff094a152c26783230b9a115c59786a709fe1294511854b099e47ec0d98eb70b9216b40de915300560d3c5d1819d22b627b436b82a11bf2184c70888a086230c445f04a2394461a9c2a485111645289625284031469288e35384ff2026288625284cf00aa17240da8e7d144113d678b84f5022d28866b791528cef19dc0324a0b837a13fc7da8cdd099d27fe0de84ff099e0e940358cdc853b03a45d2411b81f6172414e819d0236049c87749ed81f60a740ce86d7136328ec08d44d7837a13fc26b834319e9268667887211ed60b7c7f08bdc9307046408e804521ad25ce89388ce927f013c0aa46578cae0a62449c2fb05fa02ea447c21f20a6088a444c449123521de1fa8b6a907f05dc05d46a78a161a9a3f7cdfd09251fae249848f08ee37f2353c6a710591efe133906c8d4f258435389510f7b0a848a146a7927e243c22487bd0d4e23ec16d9019128d1ef616f86a6877711d423083b1221a0eec1de90f28ea704c480a46a78af62e6a2b9c5c909fa0d6c2b942f985f202ea0c4c5650311139e23584e68313062449089290ea61a9c3df87eb034609c422287bc8f7f24a40c489210ea61a9c3df87eb909e451c41f47bf8fd61efc1dc91f9214e45623dfcb230f7e1ef23f5ca1d228e26c23dfc2cd164204cc66991428f7b1fbc89c41898f7e24a492d871f1bea1c9c31387210e021bcc10289210d4e1d4c166830b05561ef43f581890a9a1bf4447418983122c9a3f5c5470bda22243088e39112621da0c4c5b10aaa3fe47bd87e91d1e16041f4818905d61fac3424893859a45742a88f6c90ef07c416685930b1e0b0c8338cd505e615d23dfc92924b61c8437989210d4e1d4c43b87bf164649145a147bf8d4e1d4c494892110ee1efc59181f1044a069c5d88a2490ef0b3430891a1124a3de4166854703e225ac1ce85930b1e0b0c83389788f7f48d443b47bd85561ef43df89ff1bf628c42c0822f2349222e4bc917690ef151c0f8915d073a15a42b58979017604ac91347ef85b622323a9c6a713061fbc44987530a16222a3a9c8771e9a1c7c3508df50b6e0b8c8659075203e3a3c7a5855107e225cc0af8efd194e1d4c81947ef9442142c51089ed13061a9c4d08ae91e9a1c7c6fa907521960fc42a882e30d4216dc80f8e8f12e63bf47128ca703561fbc0b48ff092e7288c1298972934304cc16885b71e9a1c843808a271416451c4d08a4f05b6456416383a703ba07c465c8aee949f3d3438f8df51bf64234747855115da45745774a278e3e37d439087011cd204cc2e582d120ea11ac67b906f20e2169c0ee83a7205e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16dc26685d30e4239a459f861f1ed604840b38ad102662d92445c0e70b6e13344458b3d1d41222e0738afa8fc73f5c68747e1834e3bf239dc5d30e421c0437984a28d030cd421044a38932446c5908f7a8943139c2c0406b88d628f202bc06b00ad127e22489ce85c311245c741af997e153c65c82370d01053622691b481cf06bc0a680e70b6e133439d41af8b6e13342e987211cd23e4421b814d829a2b040a682e101ce13340d789ff04a6211a219d0b322e237ba0d7c5b70ba61c847348f911dfa00f438f86a104b209f425b820501ca10cc57a84a109461d040d7414d81ce1f840a689ff04a625f20a6c4cd01ce0b8424f814d0fc217343f185490b5a0b5c04a8ea11ebe054407180e901d63b0466e82a91116109c3148335200a2d0c26789830db22b0a445c9ff146d1f8e22890b308260aa46e7856d1ba91f860a680e7099a27fc12985b70ba61c84734925111851efe2e6851e829b226c53e849f01ce13340a689ff0353094c4e2414d8b9a16dc2e987211cd23e44071814d0351127e41587e105c2039c26687e3093e068c3df449f8b9a081404a849f148242cc22b82a91ba6355c82484cb200a1b6431f8d148fc71f842db80e7099a174c3908e6924a2094c45c47e181ce27fc5b847bf940a1efc4bb41af98c206ba30bcfd7044d0b8607384cd05c2185c2db873b8ba61c7c6fa91311fd5185e2db85d30e4239a42e68b3b1f222e1c07184ef029a20b2277c44d1fe90b8607382e11582133459289ff11490b861708a1105c216dc07384cd0ba61c7c277827113fe2c9c50444ef8b6e174c3908701164629f20d4c2d70352187a170c5b701ce13342e987211cd23e440718b2505c2494427789ff111513be7f9825313a50b862db80e7099a174c3908f6b16c20b847f9861f225e2b320d4c1551d8206a2170c0e716c23fcc56687bf137d03c617080f104f5039e0738820881311740b88ec881cf133448685b716962b9c2e8872116922d3407389171742425a0d4c2a909dd039e2db85d10e4e189c3908e691fe61cec5078ae913461f8c3f08aff161609647c8826d01ce039457a8409212e3a0423781a909420ba430b4b4d9ed6187c750812115e62bf47f98f2d15652d262db8b490ba12d2e2db85cd029a174c5a4c0e30e4239a47c888c8829b11447ae8ec1029e05342fc8313091e124c0ba8f39003203fa5a1c5492022479a5a0c2e7212d2cfe88e88d6967b458c46b4b3b8b6e174c3908e691f2210e488d4b39a20222fc89588fe966f094c4cd4b358a920d0c72c4b3191d222ac8ff88c4965b40146cb80dc9657263c4bf909696533e742c04b2784c229ba592cdf30e3e16dc12c8a6e96471c3424c911f1643069c19a8ac4963f109c2da84cd0bae1c84542849904e23ae44f7825b14a12c1e54791ff130d127e916849e95df1d5c8c34aed85a62cb211ac367046928d614d8cf48ea712c451a4429859e4482012c02700490a6e2548752852301d414d40d9852203620ecc5bb03b1033606684288d671acc29d48af8c1a22ba575c03b231511c60b2847081e708b4079423586f248520c8c23503212b2e2a18c3a89bf151c26f49dfa00e277a09cd22902712b268b29176958f133455391ff13192b16112880d22212b0e0938488958321344ff8856951b133487588d69423291c4fb89ff142129f650689ef13fe28ba53bc54909a129c600e809300a6439a3fbd0870fed29be24c911b0862162a513c44d166d278e16f90969137133442f889910f22c1c44d49b98afe37a2441caa301a2473a266c11b0a0a220c475811b110613344dc90b311c526e6441850b023623a2441c9b90892220c90349b99106142c4a889b91106142c26684510236173474f9017128e24c40718ff3136e0aa44f149ff8aaa37da441c4cd1106289c5388883899a27fc8598acb1372133422884ff13fe42cc2528a6f034e3e2c80991fb1106038c80b88cc94df3ffc46649ff9372141426689ff126529b62fb85f9043d27fe22884ff08260d140a0854922de025465589fe944704cc7464a1d88a2286250dc1ed034926e64dc8505105d26e626689b92166209250cc611092526e6285882c936f184418949b388922e424d6c2e31189248e79d910114b122862248a8c912304dc44884650b4e3552448c13708cd222e4508aa891132bf416e8ad2910b0b3444544cd899a248a0c4c5cd03110c167cd85d501c61c840a78f6b0609213e89f87368b9f16c430344cd9446129426684ff22d614448fd81a7023623844448ffe899b144442784491436213c22485cf099a144408d843714de096413786971bea29dc12989b713720b8c74748838bfe3f4c5828154909f45ac51184cd0a22213c27f8a1d0b6e3ffc89485d5034e038c39090131ed617fc2a4814f164226b4572813322562b02427c5cd023613fc448884f110621742a48f491ffd1336266844d1446129427f8885143a26cc8b590f7143126ce2268449088a1a5c78389b30c22124c58f85ad0a924894527c3d71cea131a4d9c5cd216e2c6c4d981a303962b1250ec11b11c12866224844d2026152458f4885899a113444244cd949e288c25285ad09fe14445368a7d1432133450e85eb098e45a250cd225143129f60d3811b1ffe2382536c11b034e45ac7ff885c949f288c27f90130a92144450c8a2309fe404c2a485111106) (ReplayFast.packedGroup 6 0x1e5c26f872903ba1f3e3e78259060217341548a7f0c2e2e846cc8d131c0a048c6c447cf91921f3c46346cf84c20ae2123c825048e093c3088a670d9e0b545b491a116c91b3e53385b70ba2091c412824f05aa184454b8aaf0e420dfc7b58e691f22038c0a7812111ea3cb449c437f91ae468451742478a8620942d685e9098e091c149833514ce16dc2e8872114521c7c3508df50e4e1b3c734910115e62da486e901f1c4a37dc0918b6304a615f41bf8f731161091e2a188250b5a299c2db85d10e42487c1498abf1ed623d449c8f89048e47aa503ca09140e407c4fe4abf8bd2131c168813311461cd48b38d7d0d223fa255ac611098e3b3450c91bb07ee107c1cb865a955f068c16a813323ee1c547249143229e286254cc54b11ae0b5453385ad0c2229ac8d08a3e952f0b542d684c714d6167477284d500ca39d47458f42951f145c7c540b787721a0c0b18c99080a02dc6324797840a415414984b706ce0e6c1cf82a90f2e36746d885671a2921ee43d8842951b0ee43418c9924be0fe47e1487b84a621ea314c629084e42ec5ac4a8b8c52109c5ae4a8583de137a53fc7211ed623bc481912d122d29f64598253120d29e64e2825315f9265655982531329134e28f84d294d718444be4a6789fe415426649d38a92274a532cabf14c73bcc8274a61876602ea52fc3431685090e121852094b7145c1214a538b4614e251ecfa7052528de49e89569423094c45640ff81fe045a3e3c4130f8d27fe15183de93e3105463f49d3865213524c0c98116890ca6194902a8aeb194c2ba802a939f101464c44af8b02101c25747f182ce271c6f845338a661fc453149c783ba04845fc49c388d61544751433f812a0cfc21049bf8d2202ea161c2c3060e0b0c0b78e3a8a6312d429843639e9e0d8a4dccbcb20a1269e2568f371e3a14fa4c5c98b05ce0b8c559498b94a20b7c52e45318ca614c403f888a93131d5c8a4846292ef0cfc2a283b71a61228e099842b077e119a3cec0b921c91c1e3838977176519e625985758cf2228a299cae116220b7455245318ada194c2998531016215d2368c6d10f39261e2de86071a7e1ce2368c6d105ce2ccc55a435786560d5c64c41fb8a8a310c0fd853893030ce45ba47318bd21cc24bec5eb0c0125de2ad8bac921b16e469545758966222c719857491470edc62141cd843a089c2a381cc91372c041b948618bd617c42f4806523de21821bac52106e919ee1db8c148cc305640ad86610d2a19ea1bac5650cb50dce44d837306f60dbc1ba8d1891370dcc44d837106d2348244dcd1d06ee378a432c189124d0dce432837306d60db469143739a3e0dcc6f34541a37e15023cbd1b117a63af22a0c41f07f21e5c059854084871bb42748d0683f7090c0fd488b8a7614f4040865290cb37946f083791a3521861f183c489db13b45b5485f865e38cc5b5485d84923c82406c9b91bda15f46f347bba3d23ca424647b981723c0a39dc25311651c5e09982d113e61c548a444af8de61c047e291750a9d128613183b51745112e2578df8864b16d4225418fa0923ee480280dd032a01fc02a8325233e2ef458490d881cf039c0c78865049f039c0c78a67049e094c4c6424f831e222c25080e715321cec16b8095049e3a840a88a7901c604cc2268a8c89431cec0c780e7155e133446b8f4d158e1c8416b80951d4239a40a880e31e8a2a640998a5a85db15542508ebe849f104c868418f81ce20740c780e7099a1cec4068a93049e297c1298986849f13342e9871f1bea1c843808f6b01ce1124213824f04a6262459582d1099a174c39086e3031e039c7af82ed04a62caa176c54902663fcc88b80e301d2337421e833509aa1c5c2d389c6849f1ee43dd89eb130229ac5308ebf1d1e1554235846f08da093c27a82ec901b025475082d702a2038c07480eb1ebe337454985d30e4239a440689f115163d140998a52901b11242138629066a0a1c0d390e911891cee07388e2831f063c07389f714ca133454785b50ba61c847348701152e441c4318a850e76262c55489a114b20b447f9813301c639b42c382571d1a38ec40688908e77025475082d702a2038c09990ec831f039c2668b31031e039c266873b10ba16d4430485d81ce1334445818f0e76153410284990ba6446c70387210e3e0cd40208e690e0210ec19c833714de21243a58f4510ba097c69981ae8e772a4c39d46fd8a9a1bf20c7c0e7099a226c0c787210de63f1442f8435163e29fa44dc49910be0b5c4f78a7f150216d421385d3241e1c843938a511d7204cc12b8e3b02a22a2410b86fc9117039c473466f9526174a0c7c5d30b6a2c1c4fd40e79116063c07388d7113619bc12988448cdf133425b866f04b216dc73680e3166e3fcc89e489b81ce244a337c5b70ba61c8473491011ed644ac337488b9116063c07388d71136228c26688a7a3fe211244dc89b12ba13348ff81f31385226e2db84cd0ba61c847348f6b1671222e0738b1301ce063c4d384cd23fe235a43fc07f00f6088a0c7c88b01ce235c0c7887e8cdf16dc2e987211ed63bf412c8e6d007a19bc6f8418f8eba16dc26685d30e561b0438f86a11bea1c847348259114e407c17190cb1c4a391418785610abe056c0c7872490ff222c073887e9117039c2db84cd0ba61c84734888b24a2235a445c0e71116)) (q (ReplayFast.packedGroup 6 0x21343f8825312e103c64f5825312dd0326437889d1be2059c89b80f1209e032409245c1892e1702161c1f10585229e0fc8ac88dfb16c42db86fd13f518a6285862910690ae609081dd057121ae8ff89e68dfb47fc4c746299e9a18a443582d30e4e1bf441246298c5220c2443cf4d0e421bcc7bd84990e0225c48c881ab0c8921ae3148f4d0e421bcc25b856f1ef6229c46b483b8aa200123fbc55122b910a61dc81630852168c25547cf83e233448338ecf12f118a641588250bd215143148e390b1e18441698e03109620a2314c8250f9e12b431488250fee203441d46298a8a25ac2c8862910971a0c67e855116dd20ee41d9147109520367a687211ed63e248f5855103ba3be23e7c8250f9e15144b5858f151a18a631488528f9f1fdc25b880d23fe1f3a406c8552102212a3fbc839228e21223e7c839106e15bc77e47bf83e245742b582c28ef3069c5d8477780ce08b462741d99bea1a840ec41af874e06ba39dc4ad1bf11cbe86182df110d1b9e77e825913f2389483a8e450abe05a481946d7a3fe2782327c0c1083d18a68ff8842896312d463c439f8a860e7a100c4b1040103362f785eb08f2124c2f4841322f601942088ed280b7016c06644c58eae44ca255d1d723990e7e05c90c4872f02b47f2426584ca3c32192c25904b6237217ec3250a16004c4a88325099a046c17e83970a1612aa192c939125e0bf4102830b064a0e7c26243258c220bf41698013073e0c921ddcf79077626fa1cfc2fd073e2092269c16320ce0f02262cf4d0e3e37d439386270b6224d43bc87771d1e3fe42aa8b288957004c44b44a9996a47da1cfc7bd072f16242a382d322862234812821f048232d41848cd324150c968d08b7285fb004c19282fc8667142c4b043258a1624c217ec013127224c44598a4b11990a762e991ff13f50a36461896123fe236a141cd4709863a745208baf1e9a1c8421c864e849f173450f8a4b13bd079e38a916083c313bc4d78a27228e05320d0c2d512f9004e00984a509a60a1c2a58f730342089c02789ec834b0b5c51041a185ae209207dc0ad2499038639d8af280af365c1414013904a078402b82d70b9a004c309824e80af07844de8013904a0bf416b854b064a1efc0098f5f01c2015c07d87bf0026209419282fd05ae3d7c2228a670692068466e8025053a0e64246846b0519068641282fd05ae3d7c192834100260d245d180fb14ce152c22281a10e5e11ac14e86e71f6a06940f3828d08ea11dc84d80ba85fb07843df80fb088a0c94412801314ce29342e987270e3e189c6fa82fd08d6123424784070bee0ccc26a85a3095243cc2308b6916c61604301908c866712341a481a107320a7431442fd949a174c38f8df514f23fdc75f89b2851b2da485c8b628343123424783971ead03ee19287bf104a004c17e84d30a960b5c0d08f7700af1b9c14384ab0b2e169416b854b00ae337407d87ce80af023c075805683430c941a4882509a60b5c3df856d00263d7c22881a123f6337414e8399101906860098825064a0bf4269834906820b5c7af8ba308a20cd42a58a670b5a13141cf8397053a1b5c2468fb508d61b9c0d2833301c6187c08b811f1fc60a340d046298b461fdc66e44d383c229f2199c62915150bf619287bf104a07840098a670b960bf4070c2d101c20ccc1438cdd01d62702199c54b04c60d247da8cdd0dce286a070c2d104c604bc07480fb1bfe038217ec5cb05a2098c4d0901902660b6c17e82fb1c7637f47f980e308a212347e9846b213a388c19a8a8a864b0c942a585cd21b620942e6832505ae152c269851f207d0c960f08a67149a174c38f8df50f7e26341998a79132a21ac524855b15e22bec1928ae489a703ac49f433394ce07843df85cd131a2094009826305a22684131813318e60ccc79284d293830b4430f8155025e023c66e49a196d2175c38f8df50e421c045b1856316c926364d7888384a62b9a3dfc1e1104a0a4c009921f20aa29f454287bf07360e7c14e8fb490d727045678a2d13422be242ec42722751f3e14f8ebb043d1e5e16a8ed4849f28845af41e1802620943de824f14ce24f40f0472f89aa0e7c26846b3947641ea100c2651a7107fe2e481ff040202e492641e183c20b6c5b6909716e11a26441925486ff0a84435424f925e150c2f485ad098e2092123c98d2342263a009c8e3125e20942d68247088a0dfc2a58013049e38e476e8ecd143216741fb828723f60e5c20f401386fe152c2d6882505ae16dc53385e90e5238e42e980130e3e37d4253854b14fe28942a88e1d0a71004e533837f104a17a42a585ad1c722a1439484a70526487c2db85d30e3e37d416b8a7f1742289480e855108d614e45849133002638021bfc24714ce0dfc2db8a29086e406a1bfc247104a299c344824f0c220b542db85d30e4239a41bf84371f211a2653385b70bd620942d68543098e174c3908e690d123e4421b82468d13232413dc2531151091e41285b714ce16b42e8871f0d42091c2a58a970d66093c7728e391dba25ac2ce8065050e47ec16d885d19be2a646358ab504b2329c09386b70d1219fc13d872f00f20fbc0ad84d920651ace54b82470a9616b441282d714ce16dc2e885cd0bd20a4c25387290d66131c0ee87970f9d2a5e123854b0b5a209416b8a670b6e17442e68a6b049e) (ReplayFast.packedGroup 6 0x3f5c44d439b819200340738125025a124c3ad848d0bf20c241cd85cd096e0aa42858dd30a3a12b41ce829d07750e761808b0f121504b6092800d0b9a12dc22885210a1604b424182a9036e36346eb8d9f02be05f433486671d3218f45fe80a51a2e3f5c6ac412d819200340738545024a114425b85cd0a42142c1ce82a907f20b4433c812d07410fe61848b0087ab07bc11243bb8cde41cc25a43b38a8a0f7c1f1923f02a90e8600683011b1a371c4bf830d23fe283a045c54507be14e4621808b1e3104be0978e3a825b0e84207875b077215142418cfd025a168c85882a287430ee42a28d24873b1bb41ee439b8a8a0ee423a847707be022c05d90b10b46194c09891ae872b273c29c41258a160324092839507420e6c2e943958192049404a85cd001a0aa407384b70186374c1ce83b91f7603741ca845681870254102852101860d9c6a08d570e3634521cec0c9024a2a5451c92411ffd049649e812507390e862db88a087371c8473488d124a22282092c00d0192039c1ab86d70a6604921abc2d10a82168c1ff411182223a82188cb0909890bd61c784fc801b142c006429d825e2a6a146c54507660fe41ee428387aa293a128c35d17da100488641f586b20d5a006c0c903ea0034127c4b702f33a847dc90490247065464a40c387360e84802400d8246003406181790e423d3414e89e082f312dc3798d471ef5030e46b84bf10d5003612884b7036e07d42a285e9024603242e680c30b1e12b400683110a3a351c6cf40c383ea15140618c351f55030e06482d503ea048c12883ff02f20a3412782830956022c20a806d01850a0e25b8aab1e220a0a0bcc2d505ea04ac1dd90cf08f205e2146c0c905aa07d4184812304a20ffc25b81b70616173423e84b30956022c0aa8b83096a154429b82b105b637ec14645378206044408680c3082a14846bd8d911b4637ac6b081690072082c61544b5a0723be40fc802a8967048c2eb871f01920b540fa825107fe23945cc8a3912761702255d25909550eee17a82b084a31d1c09181f501920b5412884b5061215d4074814f02620e72184c0eb18610946128874703ea19e425b812301920c2434185510ad212cc1dd846b14620a32259c3b90a8a022c5518fbb13e20f7a128c1231556174c3908f6b03ea151418483b90d0604a464c840503ba0fe42328e4702420cd412891ff199e265a006c2d50b4a3c2c25a84b3001a2ef470084b5096616942a2900d001a14dc1f04541877227ca255c5451df214e48cd8a6088fb151423e8f2324350ffe1dc868323f222448e943bb8a8a0ee4341812d24b23262184c309140a2e7c4068a94825b0ee40968464873b28e4184d1ff13a109467e68a408247032430881f50b9a12dc09180950a9a473c12881710612418c7e84309812a473c0b8854d1ef211747dc888d048227fa128cea10c2244347668413021e14841ba8e0f02223322091c1f5096e048c2228a190826091e22681888247032430882d5061609442eb87211cd23dac626812304e212ac79d86fd048e0b9c8d1412384a2175c3908c4d019218440fa85cd0a8a3834091830908d60ffc44643099ef2443472e840f12f22232091c61105aa1cc425b81b7063a0c2476689b70226042c2908c3f18da2fbc0918c8084a307d425b89fb073a235c8f68250873b27ec2e887270c4e032430881f50a8a0e74706846b0612223416d83ba861318442a28e4d06122232255c99b110e267a1ffc2db095640744ec43bba03a12ac51f430982ee0c2412082491df10e76064861103ea151472682d5221a39742038413081e16042a8888d1df214e470c91c902a107d617e81a703ea0e745498e06873b160c2c38efe83eb0bf40d389fb1c0e126446b84951e660ffc22284b7056a03245168a2b0a8e1c3482d82d5143216242b98591037606540fa839d0a7e15041dd87c687ff0bf40d38bb107fd1c3601490a28d230e744bc43ff94560bf43bc82fd096e032416a8573037606540cc80291ef2069c15a89fb1e661c3446b85470b12410c29f839d0b2228b41ff92590d220f0237ecf451a5e4502373c13319ee1c546be46d78dae2912337c8a71779093e2e6824f163518a60b89230897f235c52589dc856b06dc17e4251936e0622092ce8313861cca078c335097d0326285862901ce032407881250c52039c77e81a7204a47fc2db85d30e3e1a846fa8847107904962db85d30e3e37d442688572196407c129855110aa457441b40f18c52032442491ff01ce20e44008bb0819303c415a82510c5216dc2e9871f0d4237d43908f6b1f1a0964102882501ce148c0ed81250cde1fc4064466f90ea1d3c37341258b6e174c38f8df5110221a4092887c84a30ad4078820504a21c8433742518cde1cac3608f6b1cd21bf431480e70a46076c42c88670e960c3c80e8dfb18063cec128815f0abe06ac30c46fd8c52216a15ac0f1040a18a40738523104a27ec2e987210e3e3dac6fa86a110920ad437e8a031be2059c89b82611cbe01740c682330c32215c2af90ca8dfb0ee43f88a0913f220ec50342b581ce285c4fe82b5141e20340908be481e318a407388250dfa174c38f8df50d4203c48ff897f10722274423c8470e8a1b9e80f86e6913b26ac4c889a5024b12b440640f18c521bf42e9872101ce20940788125141e094c41b41259ed6))) (q (q (ReplayFast.packedGroup 6 0x2eaa159c125001a024441589450bd60b546758a9f17560e742a88fbd025b15545d34091824a0acc096811b128a3e1c41583d5040a0d5c47c8953098a16cc2a283b90262024432981290ba60e540ee872108ca3dac0908ccf11a10ace415894507aa08141ab8125056623e44a991a912b10ace473882b128a0f541028357024a173408d82b3098b0f5447c89530b66174c39087010dde2552159c3b9073e28f20efc1df056504b6092800d153e20ac4a283d5040a0d5c3a38bab073a20ac4a283d5040a0d5c096439d905625141ea820506ae2b7417381250b9e0e7439b8ba71ed6072a096c5510e0e04c4048812c824b23440928957105625142f585ad05aa183c32a892e824b04944a842b38aaa0acc29586af0b061312092c82b128a0b542f585ef1d26255a048c091024917be4ab892f07aa06b44a2820510560d5c2a288f904b625540ef85ef05b62fea2f7c74b1055176641583d5040a068c56f44c58e7a3a3a0a9c15303ba4352258c13303e2216a15bc2d71e9a0b7c3908f6b1326048415b8fb887df0b7442a43dd823640721eac3d5117104c6098842d235d0d5e1ab81a287ab2514415892f209220ac7c3812b05ae1c3482d83d50ae600aa1eac82b032a3ee21ddc4fd08063a420f0c54705ae089c110808f03c10e762de82e70c0e1cdc7b591eb138e3cb20fcd0f501fa129c09481f9069613121a1c1a714cd0b0607e84a7025207bc713834b229107162e285de8013111c73340078b3a42442a58007099e0d1400483d71fae1b4c2bf865a801317cc004806f01561c4c11140098bd617a471f8676800f17ac2f48009000e132c1088e3f1909001e2f985a10b3a16542cf854b109e0d141a18617044e0f5c369857d2076001a004c5f30c9217cc2a582230256152c10280090bd617a42658e3f07b9002675486d900ca471c354867f0d6e3cac0ac8007001214941f784b10d1d04ae2d682d7012a3a844c980d1073a04ac69e8e0f07761d3405a82031f7104ae7dc812b0bde3a8416b899301a20e7403e80950b5a41243e383431a1644447ee82c1217a3bb2095d0491f723a8416b899301a20e7403e80950f8e0d0c6859111025642f473b412b9d420b5c4c980d100fa1f1c14d85d9012a342c7dc81c502561f3c309439d873a129c848921f0f8e0f54015439d86860e720e2d0491ef23a8416b899301a21f1c0e284cb06564442430c5ed217a39e20e2cf79038904f6394813c90b7155c83748559d42038c7a286971e0e48b460144158b5a1052427c5ad09aa17c42d446439ba23c6c6e686431ab120fe2908b9c8a070fdc41f44e18b661384281427f983609fa426c39508c121260db91d5190119862b981b484773abc00e8849109a1a3c003823b00ba17a42f680291e02019435b8ebb07de1aa40df867f031a149473e8661040a1862426c5eb0bd200a477a90fe909317b47eb806f015a03047448860908f173452f8012901f05dc77d47cf8e5207a40f68e2905462cb233dc5510a6d04f625390910b5a0b3c21481f119aa058c33d8ac922c2487470f87cf101e1efc09e824689eb171427a42798b7a09e454e8e60907b069c17e46e183be1b847a2483b859e40da41cc11b149520de2e484a5053648941a591532356157240bca770025203625f890e900306cc09c47c7836606c40154779845a408a3a5c60f003d1cee1c38fa48e670034073470f80f602041ef437398ae0dca36dc08b06ad02de2a280b71519150670f85a502c5022e16885eb0a8a0ee42a091f9112216442d1848701150e7e60a839f1e390a361a284a72166152464c828d1a0d1b5e2a490988da30c0403246798c2233aa337c4cd0ba518b62748f1e8bc30f9c7d445c19b1636f22bac8b504a624221e0cfdd078114de08d8dfa89630174258453380fe412c40b44f58a2a178225fc253117512d60f6820089670b6c03244b1831a08cc30c41c58536071425544af85ae153404a8f7089573adc01581b31469108e235842288fb0ee45654479921a22f222bc84f0c0d10562f48543098d103e1dc91bc87ff3f0439087011ed63a042aa846b09e90fe636d8e7f099d0eee2a48f70876f0d0c1a58ba28767156c5dd41d38e1e074c85543a191ae06b445f43478bee17fc18e4091868e02447dd41258cf20b5404881251f750e761db9110873711d487c8fde86a3025406e848d08ba0542184c6ed1c9e0f820fdc54519fa0ee41ca40f78772391c7dd81fb003603da183c449089a246a14ed2591df1091e2f4873a83c307bc18841898bd24622011c555095d005e00b802306a2423a0bcd087076202ea096c6530d0504961a88c7f186104467348f6b0df9030e06484b702f204940888413096e091c0614111824a003407380c3096e04444bb81e08223032400680e7024a030c222848d0eb6124c2fc8309096e06dc096850b088a12342358110825b0a7433791611aaa00ac18382450961044600684490da240744a140c3801a039c064812d05ae049408890490b9a12dc18482a9037606240619043082631c46e9855108d618b41994111819204b404a82d7024a003407385450bd2173425b84510222030c1d9850b199212220c4c5cd096e14842858dd2825b003409681250b9a12dc0c484130a42142c5c24189825a0494064800d01ce15142e684b7092617e4184839b076e25dc1ef81890a42) (ReplayFast.packedGroup 6 0x343a02fc04b00be0472043d2391aa1020e03e882480a7012c6d8832300a6343c1c381011ae208e40418daf03a6246a041c29700a7014c8e18dae80a7014c6a8806d809636c41bb91c10c721ae4318863d08160fac1f38db7041236b2029c04b1b6201f474a8daf00a6343c1bb836100d9014e0298039070e01ba036c07d1d2a36bc01c8099009636c41bb8086809f36bc6da83f51c69012e02580cb009e36ac0298323160242a42a48308809f02440878d0f009635440278daf090636cc0368dad07da0c7c07680830da903b61d48dac81073a645f8406d81961bb2027c0cb021e03b4687404b8072024403e810f1a1e322c6469135013215340278d930066012c6d78483079e12246c28db31b5a08540af83ed00f2369c1158fa08097101c048803900fa026489a804b0c3a1144376404b809e01f40258323070648dc73f806d0ab9013e048803900fa026489a854d021e343c6458c8d042208640ac8da7091236cc6d783e91b0a020c0278dab06f22efc6da4159890a086a065c4510121020e87e8a551f5101f60418dab019636bc03e8d511b0a05146bf815902fa19a474c90fd1a1e199c76891d109d9032e0418dab00fa35446c281451afe05640a580910072322c64680cb1a1e00d40be86691d32018c1b383711b620fd420f83d90911032e03e8d51028a35fc0a580910072043c6d883f5071a04046b8841f0196322c64683cf07b236b42438db3087e0fb42384083a386020a14bce171a1d020e01c808324a6343a041c07d1aa236140a28d7f02b205f43348e990106019a043c3d10bde102a041c07d1aa236140a28d7f02b236bc0be866b06f236d45df82bc80fb0244041807d1b56021c687830506d60d9c14b85f70646393c854430580fa0c1214bc49320ca1242043c087012201f46d5810f091a09fe1c38c0e810f01f46d58039021e0e64080827e80fb01f422d8d7080fb01f40828db080fb116c6b8807d010e35fc1b891c101b318d43358e511b09021e0808d0e80fb361403e845b1ae2033c01d80391916323404386410cd605f40af815d1b6636a42008ec101b20a5c44980eb23020cbc7f1844a88b700ec22d8641010d116e3358be91b090e3e0318d0e86d700bc6224361962e1b7a036c0d501a60c8c6458c8d00d90af631a8bfd1b2509fe024811c847310fc6068db281db43f431c86b90bc203b20e9c03906d20ddc6d58d0f00a601ba076c6ed1b5902f62bc8db680db13941b0404f80b2057c1f48b171fa900e66c280391b66057c0be80391b66074c6d783e906d619b435c840a8073013c1b58d85071e00e46d5806d08b5028602280ec80db00e46d580bd1aa209fc0278d85071e3d4c31d80a100da036415e8d7123a235fa036c27f06d601b411c427f807236ac0278d85071e074c6d7827f007236ac0278d85071e0dac22dcd0f1f1e438213fc0bd1aa23d4c320866b0afa36dc13f82b18d1a36a211ccd851b520ac47d140398472343c22d83230071116e6c2804f071e05f4333863d0472343c05e80871aa10e3e0ae815b1b5203646b84039817a3544027859b0b4e029c6458c8d007200dc6c98d6501a6399211cc05f0472419408e423980be08e4832811e8473013c06c8da91b0a04146d8815d03a630446d740a9a07a36b2027c1d31b5e135c2d98d0f06d6019c0e98daf0bb235442f98dab009e0e3c6c282391916323431a866b0afe36d4054840d1b5102a605680a9014e18540cd8bd523d2124c27185f90c222f1422d8d7c8a570e1429545f3871e16cc68781d31b5e08e41b5833521c218e435c857d0bc236dc6d6832b0dda307c27483a48bdf0f9c6d645d98b66343c017836b188916ce0e98daf0afa15fc6db8db5072618b2276c1011ae10e3e11c81d31b5e323464580ad0a560e3c2768c188a5715fc6da44d78afa36da11ccdb30472135c6d6423983a636bc1f4852b0dbe1b7474c8fb706d6074c6d785b31aa240f46d591c10472343a2d9c36b017a019c687452b86d6074c2058dae89af074c140cdaf0afa15fc6db82811b690dae0e98daf015a0d9c1b58db106d23d6c6d5436b83a636bc05684d71b6a0dac29544d786ce18b426b8db68a5732946d544d783a615f46d744c586e20dec6d583d5830236d21ced18f1b55082638d80a5040a08246c98cc31b4d0c168e18daa856718f483c41d38182343c05f8d5117e218c431e80c11a1e02fc6a8802f010d072e6128c230c0104b624c80951c96101c0e941259cfa32ac217409187aa2a0c4978091024a04b408d83d511a247fc4a8409192b20494096811b1e9a1c847b58e69012220ac16a8945094a15242d685c91f0e0f54102835711a223e47a28f8301c6069c26a834b076e456c10081dd2332333a096c945012220ac1ea820506ae04942e682b30bee04b41dc8131095a14fc4d381dd1526072c85984d7165e17443908f6b11ce20ac1ea820506ae23e48f5895883972514048812d1f7a1544092800d060904b6092800d025a072c182ca9f073a2eaa0e5c125099a0244415894507aa08141ab85cd216613140e58a5713ea29cc1ff8aa4839720ac4a283d5040a0d5c09285b70ba61c847b588f903960c12262c12d024a13342ec8bb31f122a82096c125001a04b44aa882b128a0f5410283570aaa2a9447c8305824a173404890b31636291441582d507aa16dc182412d825a)) (q (ReplayFast.packedGroup 6 0x235a1abc8d7099a3dea14dc29b0e190d0e16b8188858304ac160432f8b0a0cb608d85d2864716dc34d872322020d0c2e942e785ce3aca050d21f0141026636d8098863717ac43043058a161602179ca0b0e19002e2b4800a85cb16b44e942438486147a165c2490f750b0e086831c80af1d5c02b42bd85c6429215bc4ad0a610ac630682098bce114c15291b3091e26e41d18bf51306006483f40d5854e450a043c09112520ac4479882301aa0a9469b8e9b08a6238423582e7056e021c16a82d70411021e69b8e9b07ee114c1528151010e3f5c86689b91e2a197215bc8e1056223cc06a81211d823cb44c186af054e1cf483a8904856303542d58823123e183448c82d10bda31746758920834317a42f5823b078d035648c809101aa068409588228343249c45881a109fe13342b2847d1239068604882b11196249c8ff89210b5a1524308882303422472158c823056204ac10442b1923e035649084b71252249c2b288651e9a1c84393862701aa184446588391162153416980231c0624940c4858f1096247206ac927096e24a42b28f4d0e421c0448e8823056223cc168808b01aa2492158c905056e082214bc0330ce61de2140c11b1e9909fe152809084e344c486587f711ad08e60ee811e845f0c0416782c284530d047d240a18142409210cc4a70252065423e91ad1efe3eea10ac253122d08268c9890483c700e427d41d7853612aa0e9ce6b0de237d4846831b1fee407c77b41c59e1240b20d6c407084505b673e915082bb14540e24159a2ae00320a9d1a111ad0526252901302761a9a0a1c9791126039a09dcf6709a104b64ce89e905be26a208fc8930595047646288ab035a23a2076d00112c10366167822714da024c0f6802a81ab04cc2aa87e90a9e07741d391d91c75034e2aa854d025903462569222819f49648ae408782a21c5405f8086819705dc24040bd8b9a28f400940a99ed2004a050c4a702c606c40d99221077e00aa04fc2cd03d20bcc16340998a9217ac2d6812b06ae131c073826317524062041c8d7099a446a036c2d7012a054c112405f9d9600cc56c404f85be14da025c04f2246012c40691ff00a7094c464404f809e20340259123176222a2027d1231a8e1e1c129880d0096013c39086f31166014c19c924f08260cd4454843b086a25cc2b78f611c8e09c4456405391523f1425d83a1092a25cc2b781290116077480090c31159013e2e985b51169012e891850b1019010e6fc8e728073156c2aa8962804f009c6c24037857e3aea013c0271b5e15f46db80371b56009c6d7857f07a900de01c8027006e35446d780431b5a017c3f14039804e36bc0218dad0096359401c8dab00be343c1c8804e80730d9c036815f009635941c3807d1a1d009e02983890106014c0218dad238636ac0258d6500da0fb404c8d51008600e46458c8d004d026618f907916fa0ea2013cbed065a007401383f5010e3cfc2fc81490276336404b408787b20eac7244083808636b48e18dab063e01b40258d651afe463433181430e39014e6d8804b1aca470c029407d80623b8a036c0431b5a36cc03683e71b5e020c1ce406d80da36cc04c807d010e36ba03ec07d1b6e01b46d88099098a343c04f8e171b55027e03e8db700da36c404c836706de18b46da4099813236a40ae80431b5a01e40258d650142343c018822f198d01f604f8d51006e020c03e409f810636ac0368db30072322c64680a906ce021c6d783f7160a3a541eb809e815302646d4823d02ba010c6d68079009635940508d0f00b21b92050c0831b5609fc6d9409f85ae0eac243841c810701b40414099809635940368db100a6470c01b8d511b5e36cc01c807b1872135a043cdb106ce0da46078daa80db36cc01c806d0802120c32f40438086021c6a89283006d021e04383cf0501021e0438d850086012c6b282e50dda3f6c1c88d7f03ae343a043cd85013236bc6d9815f02fa021c6d580430cd23a6487e809f1a1d02669418042810f02640214053887236aa021c0a91aa2010c1e880528087010c02940838096013c6b24043808602a46a8804b00723d0c30f8ca0808736c40548d51008636cc1fe845d1fce020c6d54043815235446d883a7009635940438d8502be0cac0be8669198a46546b8816d01ae020c6d583d10142020401c80bb00860f0a041c04b08723592021c5230452010c834802b040a07ac0c290431b4e078c33e80828153021c932803681430fec6d640878096047a01bc0870142012c6b280371b5e36c40548d0f0072494a054c3771889021e0508daf0096359401b80a91a1e31141bc8db5177e021a054cd85021235c40ad804b185a3592050cdaf1b563d4c31d86c3188e343c0258d65087236c41c886ed015102661c186ec810f343c4eb8d9281070924158407d873a36ca036c06d1b5e0c8c03e915109ad01f62958dae80db36ac025843b1ac9017e87e8a550bc1014e0258d651b56013e21c8db0809701f40258d71019e013c6d781011a1e01b4043404f87ea013c1ae807d0e59013e04884130105012e0298dab00be03446bf804f0096343c01a80d9071d012e02f8c8b191a02646d7804b072636d427b80bc80970244025848d080230ba04cc05f004e384a027c0d501a6009c0298dab009636c46458c8d06ce0da41b7804e80bf03bc03e805f0142) (ReplayFast.packedGroup 6 0x240958037204a01cc03c82c10f69002625b80650f561fd48358008806f04ac0d881b300ca129c2f48071027a01cc01b914901fa0edc77081fa827f035c3c9878b0f323dac032906b0f1e1b6c3a240d784a6002a032c7830002002c18580e700ca1e22005c0010ee6002c0a3832d001a1dfc000800b028e174c28885050f021dac26684ff01ae01d403b813f20aa069c8508001099a12b427f813b20aa021c179877121660d442698f7c828f00042d885b51005035e00080d7028e16dc2da87c0828f000406b8773001a002c03a80770ba61dfc3b58a670b5a04fc0d390a10ee20b34535877c827f00042a1866e81af000400580a185021e2203ec7b320d61f52039cf6b0f5e41ac3e9400b8ee601f400540379ed601d403b80790f461b3c3d2400b8e42002c0398001001a1c7c6fa8f6b006e1f1440988150b6e035c3ea81f101420b6c1ce880a8143181c84680a081af01d403b82ba81431544900878080f33dac835874e806f002c01b9233012101ce1698001001a1c0403c80771c1220540398611102101ce01b8f9880171c84005870100ee01e470487888017000400687210d0e01cc03b800b10261e7c10681a70026201c7b58001014202643ae400b9e8e000400687211ed6002c3cd878d01ae004c3c5906b0f1e1d1404c879881af1c8473481a722021e2a005c76b000200343908f6b0d0e01cc03b906b041a069c06b813f0a8a0ee43bf8771017a16b416680991122002c4b5847f03f104fe343807700e608340d38f6b20d600040068e69104a004c16a87c50faa3e44099914a81af000440287d300260b3404ec679012101f60008773023601f404e91ff0ed50276390877300fa3dac04e91570e4201f43808cbf0002046c7b580a101ae02447b5906b0fa600042c485910b1e1f6442587cc81af1c847b5870100fa32fc050800102361ebc04885890b22163c3da884b0f55028646b906b0fad00de2f48037027d027600081590f1e41ac3c5407d8e4202743b5872100fa1c848ab8f6b20d61f5c2a185e91ed641ac3a785ad043902767b580650f6a41ac3ec82f10ec24064404407d9ed61ecc83591570fa90196000807900ee32ec140400180021d02004c7cd01421fe2000c785012216ac1d7809d00ea01e403b860d00023ad416b80371c1e4334032821701ae36040a28d671b0e051c0048dc109260d9c03e8d11073210e46df40d79d6a16ac30680371c1e43c2032c5ab0c1a3ad401b8e0f00ca43c46a940659d6a00dc30680d70c1a123c039807900ca0a4416b8eb5006e433410982050296356c0bf8d4c829716ac32c824105fe0afc2e381cc80cb0b5c0328150828f183475a803701ad019675a80370b5618347078065026645f48bd80d70915019675a806508ba3a6a06bc44f06a9019685e90d91ced00de03c807300ee17b42f58edb006e2ffc18d8c04806f3b6c3a685eb0bda025479880370406019405c83c48003183403c807300ee000476d8f3517fe32b47548fad092100061d78000801318348d986a523b5000669b80d70012057420c844f0c1a123c7df8147028a00041d1810d1c4100061b38fdb0002027403c80731a9a3b8c6864147889e10647df85ff02aa41a472480190c1a123c0b88d35022d035e0ae8009089e183486691b3091e052c0a3817101ae0e3408b40d781ae34d20a5c60d089e123c1688b9706c6052c8348e490032045c0ba8d3486c71e0403a807300ee351414887190ae2350c6a584db071635220aecb8b001300243d382530f15002622983630c1a16ac004815d078e31743cd82530fc90f1e03980770ff21e4c3f683390a1a3ff20aec60d19d60f1a004c45306c6433430682a51a6e3a6c23583d5079a41ac35586ad0dd2192c03b807320c205743c083e70012094c3ef43e784a61f6a0aec15d10190f3603c80730f921f4422387cd079a0f646af43638c1a01cc03b82d1054a3a6c23583d507ce1f241b185c502ba177c3ea84ff06723ff21f3ce9b08d61834039807720d61aac35686e90c96418412987df0fca1f6c004815d0f010f5603a80770f221e543c7878d0b862e4c3d043cf9c7a1ed21e3c7dd04a61e4a1d7c0830f090c6e86c831a86ab3ad42d58f3d1c1e01e403b87ed0ff20d543fd413f827e3b6a1d5d0670753151c0f88690873b16242c98cd0872728044ba84b114510e3e25b83118b9a012a17ccdf10e0a44da0f0c2d703c215cc18842f785ee0be21c2c07f010202c40598c3686f317b436843779f0a089a1b7c02b22c247f21b5c1271d0e01ba1a8c53b1eb214fa1a2c38518190a9e4bc82c481070a9c04142ed80ba471210ec4c70121082611384a90439020e3078209012101ae0358091089a112448d8433010611240488445099a0b845c68f4d0e4e1c7c3138df505d9020e222809114f601ac224844d1236104c21a8345099a0dac5ca85590b6217e40418f1306a2272a1b5c437086a284c84a8fea80d71334035836b08922d6c5098b5680d701ac1b5c44916b901ae00981a7099a3d343908e6900d60dbc46b406b812213347a6871f1bea1c9c31383070aaa01ac75f4345888a024453d84cd06d6449451985d30e4239a41bb84131fa631c41d78095068a11245bf4345868a37bc1fe8e2d218e45ca1bbcb61002628a40d3836f886e09ca1b5c36b08922e021b5c4cd086a449488d436184de)))) (q (q (q (ReplayFast.packedGroup 6 0xa54142819d0229010e0108029029a0b6c08d804311ae425c5174043894a16b42e485e90a86310409d852d051e3162014c02105b612942e4811b2166010c14284fd0aa237ec5174021804200a40298974805300a40108a288053129408280210b5a1724014876d0bd648cc00981b1094a04142a585ad0b9204243908f6b0236456c8a48257174608a40a68a0110a2043c46b8a2f13c62832087c3bf09be0ae42334021a166053408781190256129408285ad0b92215c3a484a122b61724084871f1bea1c9c313811b0042073c16088d71eca3a0473d84e68053098c91781390052456a08cc8a900a7014c446881a821f214c095888d007d042608d8f4d16320cb2082c1b32122004a080c2d5098e053c3a6866081fb094c0d385430bd216b407e87390122041475e85510212131c48b81010b9e098c1689108821320a425381291049041610281a70122150c2f485ad1efa3dfc0288055020a20a47dd8824820b131c92381018236245c7c188f081fb1a6c391832f04d903ce2d686b2800300040e940f180023b1202dc00100b5035e0008e96819f000481940c180023ba200ac001002902e60008724814310140cd40438142129428b80b9236e133c2fb84f50086046c060819d22460c5c14a8f170229030628b84a50172010c62084cf0bee13d48db811b0b9213f41ad8f41062e448a05cc5c901420e1c0938341008606f41a48ba31dc2145c85984a50b5a0d6c1c180b91f6a1f1c07c8753222a0a640b982490176033c56581d50181033e1ad8043037a145c2e485ad094a0e0c0508387024e0d041a48ba31dc202e47da875301f20a64124911502e602ec8f480c19d860242050c043037a145c25285ad0b922a3c7b9864720aa0d042f88df907060e1c05c8fb5039e0eec10040438002010c28b8ccb094a16b42e484d904ea0d6427c802719de01740508543243e415422a813b0f8e37e47be8dd102922b2c6dd845908be08cc7ec8dd7157a360a050c517216643c46e68367096e02841c183910181028628b80a1008642cc66585c9094a16b427c8cef0bca033c3fe8a74819f145c05090b321e237340678dd30bca448c50c8a36819f145c1b384b7071a0e04060cd1723ba372a021c0a10a2e332c85984a50b9213f43a981d1008643c40608389070217947c591b723e22adc7d8904b13c9010e1ac84a50a2e13f485985ad0a86487c683813b0086452470e40c18a2e0d6425284fd216643c40678383070e0302067c517216612948db84cf156e17dc82584f516ed0306252851709fa332c2d685e5074a0d2429980431f6a02e606d89b08143145c0508551094a332c85985ad0b920d6c1ac84f9004e33bc05c806b0a86487c620856b0276099453a90410652445414c8acb08b2312c16d8ec30a6e142205cc367096e09d46e98383072231046e58d17078600d46e6831f067a1b243658ea70c7203ca050c4a500ee145c8598367096e17246ec84fd0ea606741ad83590142345c6e883eb0172374c1c191b71882372c55b83c3006a412c3638dcc817316b4222806b074a150c90f8d07069209948ad8e1c81430e241c08dd3188201aa034c5c904c60a6416d84a522ae01a428b84fd0cf601ba034c4a50b9201a440b816d09f901a62e482630bda12942d68cef00d2004c423854916863d6c1a291c30dda0b940569071206a0f7a034c0870b92098c88a85ed1dc21294034406f842a230a034c4c9099639f48ab82630bda16b46778b6b048621dc376806b015a149c6e4810500d23fcc2174069815a3f0c420825310f1012675e8520808b26dc048403fa2fe22da01dcfd71ab200fc0568069009204040228d8d1ae635640ad8c6f00763d6c6e54049807e01a46c680c11fae35646b4804920b21904335840d1b8e01bc6b9811902b611cc050827506161bfa037cd591ad24164320866b1ba204246e9817d02be375c60786ed1b960da432140499ab20116102820b1f623df46cf403f819e375c03780451ad201246e5801d00363f5c6ac835d017200fc6c140cf80de007460640b980020f9405c8dcb1ab20fec20184011b9a37646eb831f1ea618ec35886c3075a148c8258203057e0aac6e3816b05de0bb413a91b1004d02867eb810f1ab23c6c615407d842606e203cc51d0dae147a03bc6d7002501d62de908480e718448e786290d11019604a8aa2806f15ec370400b83e212b406783ab0bc50026071806c80030004004872101421e24005876f001201cc06b80370e6e019486585511f921d9a039c0d70002002c3b780090e4216dc2e985050f02142c01b873700ca1e6c8ae9105102900de3c480090e42000401b8f4d00ea01dc00580010b6215ec5a340718af63d3201bc0090e42000400587b71e9a1cdc2bd90ca801300240d38072801301cc09f806500160c2c004803702ba01cc01b8f6b028d00de09f803700e100260048e6900021ebc404910105021f0a039c0fd027d002638f8df5027e019400480fd029601c403981f11f721d62038c1a700ca10a4038806508520ee47b58e690de60004136807900fa030c2c39111023603c20a5cf6b00ca002c185814a82bb12c43aa40fd9ed60194005830b01fa052e41287f50962051e3e6906b0f5503f607e8065204a01ca07ec065085201c4824807880e33dac005807500ee0f3c3d24009827e3dac032800100e2) (ReplayFast.packedGroup 6 0x71c0c28c9482bb05341c5838919fe10e49064149911e06da018c0310b5a416c0ae82750512058c0a48c9282c700c413a82890872052464d415d8bfa17d42d582a924f20c620a6c5ad07ea1c341ae4147828e33040a5c0550b5a17f42fd81b70e1a32441a983d706ed051e2d685ab036e2f5c0a38e8519910526116926300c5051e10285ab1f2e18c431e81470292046c49b87091066025460041498b5616b42b28091082624dc2bd8ccd0b5616b434985930bfa1334199856b0f7e362c1178cbc828f17f42fa831c827f148467c413b86f60dc46724139806a00cc63b41298b5a16ac2b241278b5a16ac42441258b561a4a08fc5530765045667c8bef022a021a08cc5ad11a5045623d836d19c9043e16f86fc817b006c05e4105a03e014a07dc415012103e6381873922161fa207bc07f0102310a079c2691af1037e4cc82531575036e7318e570005026682d82fc812f16fc42e406991aa3cec47e405794c63f62029d0cb20ea0fc417182590d821a7c315830f220239140af80ce8087140424b81090e4e1bec81040298a2a171445740218c1a024200dc5c902121c8473485ad094a008402185ed04c616a404b82050036004c0d3827301c604947f9882480371724021809722ae00a42a480530bda16b425282630b52006c26a8847069601a41008099085a456c1e4870f00ae01ec2418d4e81330814131842f01be38ec168887a80d3129400d8029012e08144238043106e01a42e485ed0b5a098c2d48099085e037c06d8285228a20a206dc043012e08142e4809920ba17b42d684a504c616a4014801b108e10bc06d80f30a92046c902925705b615446fd894e81e7098c55b81fd05f6481204cc01b0086025c10280290132041200dc0290086025c10288370a9217b42d684a50b92098c2d48e7d19563dd4265842f0132006c8ad804d0611025e07980971eea409a04bc0f30052008407b88370a92172402180530bda16b425282630b52042439087010236024407c8843020a069c2658219215e161c422801b22b601341f183e1082e0fcc1d3845f047214ba00dc5ed0b92006c0ca80fb012e0f8c1f083f308be047a082c5ed0b5a12942e482630b52152426a80fb206a0c2207cc5c9008617b42d684a504c616a4168809920ba37fc33082e481ef03cc010804302121c847348013034e09cc07188411fe626ea034c5cd09e201a2079c5c9094a0414021922f0b5a098c07b915b01e604ac41440f7836212d2079c0f30042004c7bf85c9094a0414021922f0b5a098c0d8915b034e04243908e69112a0b3c82f815481e71724252804304c616b42f68105002606c401485a90592037c42f40538086098c2f68029094a16b42e4806b243e014c4d782cf03e2419c0b1813d22260f02029c0290086455c441404380520c1c02180290042129408487211cd2046c0798549025620dc07b8f3b034e135404880f900a6094c485891707fe296c4894053808603cc095802102121c8407b8549094a39a479d81a709aa024407c825b0e3e409c029810f0b62162c2138574821f03cc021802102121c8473480f71e76069c0488549094a135407c810e80a704243908021008603cc07b8549094a39a479d81a709aa024402980f99cd23d140718f6b05aa19e455183d109661bf2029c04301e604ac75280f30a92129401081090e4239a407b8f3b034e13541db8043005204ac1a588370b5a172438f8df50236043c07c80531345043e0798043025601ba07cc9e30e5e22fa07bc0f3008604ac04888ad01e6152402185ad11ee17ac263825311e103ce01081090e4239a40098077834e3cec47a4043804204243908e690086004c0d38f3b10d9001e0039232808720d4084811b0a921c9c3138043243e1d7c0f2870e8087010c0d3881f01e601dc41440f38a92129402181a709aa0edc010834b0b5a04243908f6b105217248ad81cf0402077460182db0cad01de2a484a509aa0d2c2d683b70042172408d915b0402077486188208087008408487211cd23cec2e484a50086041413682570b5a01dc0d8875122b621ba03bc043094a041401081090e4239a479d85ad10de04243908e691e761724380826d0b0e095c3a8915b039e3ecc100887303ba464443a4043804204243908e691e7609b412b804310de1d442a484a509aa0d2c01488370b5a17242f58053a2b6080452d81fe8087008408487211cd23cec014826d0b0e20dc2a484a50e4e189c380811b0996010c07b887310ea3d942aa840722f214a2021c02102121c847348f3b10dd00a601081090e4239a42528077034e145c13980e30052152c39d809108a2010c90f8ba514e9010e0108029012211442a5873b040a04243908e69094a01dc0d3827301c609b412b851706ce046c035804300f61d8a021c517023617242a5873b0cb63b8425280770362041485985ad14ea456c06f861f112900a601490b30a2e02442528543027604243908e6900ee069c010826d04ae17a477085c9062a487c79d85ad159605247be81d508be3b0c08f88f48053008403584a500ee32ac7ba851702121c8473481a704da097412b827306ce16b42e4811b04ea02442288d01087637941c380f91a461ddc6dc40218122008416d80290a2e053408d8a5b11ae425c46d4029804212942e488170052010c2a48837053604ac003915301e6)) (q (ReplayFast.packedGroup 6 0x19c25b804b00fe069c4149049125901fe4678f271299019e4a6807f001a253c03388b71072233a033c003129a01fc4a788290142252c0ac858911ee253403f800d02121c847b5811b129e20a446780671ec6069c071806d16bd028600681090e421bcc08d8f7b01a620f203fc829128e03ec4a6894f099a20a416a80910c2246844a54067929a253c4678f8311ed018e16d840708d6063a01acf4d0e423dac7c4803523d501867a6871f1bea1c9c31385b11d1e3d9430282eb05d2035a02fc2d511ae13340d186112341016616890c880a31a5c6fa8eab20e9011619c80868083000c6944007800e209201ac55101a100ce2aa8f7b0dea03e2018c275019220b2016c6971bea15ec30340178a0a34b2007c505001e1c142bd8986801f300c357857b0e7a173a001c017000602441c6800e802f16b42d592170aca005c00185fb0bfa043408985f5039610dc67f40178b5a16ac41f400f8bea1562001c5ab005a005c26c800f000616b42fe85fb006206dc4478185006a00cc64b92111db218bc0338367208e04fa019c0410afe17ec2fe85ad036e223c0c284d900ce18bc76c9211006501062d685ab06ce148411a4035802e000c01a402d80623dfc001819519220154028802d0b5a06dc1028017006a17ec1f185ad0082301c6708bcf06ce0712020c57f0afa010467284e919d1010687e86310c7a319c60484e9181500c600b8003006200d65f1857f0afa2fbc2748bf28063005c00780030062325c2bf80338afa327c2748ca28063005c2d580310066136400185ad242619d476c863d0c5e018c1b390470a4233e402c90fd15aa3392018c00318f615fc2be8c8109d2320a00bc00f000616b42d5851d0d262fbc67c8c9f045a15f4684811506ce005c0188c81052e318c13a86371606188c1858255040a049c02282b4806316b40db8f7f040a1c6c60440178b5616b4349851d19f215f4684822d196e005c0c68031034e00d44b2895f20ee1be434f804104ea499a020c5ab11b22c0c1858f3b0c8900d62d585ad0a3a1a4c65b80170ada148c3828a651e663bf408c4031802e16b42fe85ab0bf6320410f856723aa0a5c02582750019003e00185ad0bfa16ac2fd81c1001e14743498f5119f2005c0188c81043e475445e88bb0afa1382018c5ad0bfa17ec0c98148802f16b410281b71902081c65b400f801e000c27884f919f215f4684400f800615ec2bf84f919f5000e001801700c202840078be7008216b42d59208801f005c03f80a10006003c1b385ad0b56018c3178ed900be00c434984d9146e104c49b85ab02360bf415480348063017c03f836700060284007801700c618dc3628061037a16b42c785f50b5617ec01884d909f215ec6418ce90972144c52184cd082614ec29c8e1d047e1faa02fc07f06ce000c050800f002e018c3178ed900c231f40518ced014a03142bd8d030aee15c4291805f1961031627c857b1a050296001806118fa005c2d685ab19361a4c26c92128147000c0308c7d002e028467184b900fe0d9c007862081430e0403fc129002d018600b85ad0b560e242b24041979a12e45ef4031818a005e00b83890062005c20880908063005c018838b19fd00d6013921318e900c60308031002e0d9c01a800307160e04640800f00c618bc31886511db218f49098c9f008232dc02f85230aee0284684852519e501061228c8100fe02fc020407f80fe140c6258e191a0a30fc3d68c5481430e2c72a804080c300c400b8367000617f42fa85fb09b20e2c1c0920d001e018c31a866b06ca018421c81ca80c31cb45758c09028a31b47288c5480b33204020c0a5181100c600b838b17dd005e2d685ab002e14845f7803119fd005e01a80030b5a16ac2fd804100b21484640806119ca2f3c0cf801717fa13641fa862f0c623b6431e9213014a327c604824509f202fc8e48d09017633cc1188157195d01862d6834d07ae275c60440418b5a16ac2908bee806b000c01a85ad0b563a1201acbef190200cc66d806118d900c61fa80871eb604ea007c13917be01045e640038296000c01a814d028e16b42d5800f01421a4c085836709b200c2050c10b17be10e45f3400f8006038c234814c800700d42d685ab0d26051c0a68035071203d400181030b1e163427f84fd09b206f42d685f50b56003c5f38bc3014602842478beb148610fc2858b8881472f245e88bc30b1a164c2fe85f50b560a7c5ed8319247a09dc051844914d102862fa824902ee1fbc050400f828e05341b38035071203d400181030b1e163427f84fd09b206f42d680670c5e18dc76c86231892036c09185fd0bf6088c6588c871866317c05f92112052056c0078ca9051630e421f8cb281b708140de85fd0bea17ec0ee822b1de2088c12a8c5b017e0c346478c39091e0242001c4d90b5a2f046108c1d18263e5c116862f1db23bc40e38c17030a000c57580da80070814108863f000503d62d684f923e615ec61340c58b5a049201ac14d06ce051c2fe85f50bf60e2c1c4920d17de33fc01a815d0396018c31786310c6e18f431185ad23e6327c11680c50616314412a40c58ca23b640b18103187e16b48f98c9f18da1c2c13a902919b6056c116805902da03d40b080c518aa41340a282ff181238dc65b416d887e45c46828cf320e632bc68441638b5a47cc64f822d09b2) (ReplayFast.packedGroup 6 0x287420389b70f7a104420c80d501463de416a8119022a1ccc04c82fd0e1a15cc85f802b0332065c0c9806b1d5a0d7c2ca82db0596047c74284fd203a2eda035c2d50ae611ac0518f790c220344062807d110a47dc4468fe305b6030480e85af00d62b8c7c08a468233069c17e8936822b257c5bd91a716ed044e09981f10962489c576839712f1043e048810b8a9a0342080c78711be243c4648ffb1221002679d8f45034e0022001c0030201041e00183428207000c25740fb8006091a07cc003031103d60018a6a81e3000c39840ed8006131a072c00318b9036e001896a81af000c70740d380063362068c0031c710316001821a8183000c2d440b9826e18ca01bc49904b600dc8c2405b9f92231a029c05b006a014c048800301ce004c2a484c70b3e16542ce85a1109e0a0c88690651431016e01080351526299c2e98035094e004c029812b0db62a4c34185510122105438f8df5144a01ba029c03500a620a4253829320aa004c0c0868280a7207401a808710620244001801314ce1134073854912d620d45a0881e8077094c4614035806a021c050803b00a6038c06280c30182016c05c40c18186143c22680b91bee0af41f880c0818b00ec07380a10192021c01a805301d6151c07482b7040a038c2878523018603442d88f4d0e421c7c7348f6b1bea1a840628f9121960ce42a88fcd05f2335450040c581860312068c0a1018600d401d8087018a016e043850f0b6e174c3908e691f2228ba029c0c90a1e039c02982051d42187c09080c50b6e174c390871f0e563dac6fa86a102ce11341c9802100b612c456940c581ce032416b850f089a175c5408a890e4227bc2588e691ed6043c528405380a6030c05cc44d0a1e02e485640538192030c28785b70ba61cac38f8df50e423dac37983391f9a130c0108ff300a625d48958a0080a7313402989c4818316dc2e9872b0d821c7c3508df500b625d43d48faf193a093407840b993de31344c24015a062005201ac087014200ec19c844d0042457c064850f01ce030c1a685d10e42297457e86f31ed61b8c5788427087a403c0718af91fe60c04559898b1e5a00d46e18ddb024217fc66940a18076021c050803110c5028607380a1162a11340608eeb1c462e6c23580b88183039c57b86db004102e62a880211d462bda050c0a10f6227dc52382e3089a335c7118b9b02be0fc411880f081430284188405ba02e3ffc01e82590b6e09f486e8df705c6388c70280531c8a0fc4118815f09ba070c060805b15e90286073854705ae02e4775844d01421c8438f872b1cd23dac6fa8923034e087c0ee8c0314b2041457140b981ce12c401040a199e22ae201dc00d09de00ec0688087018a028400688a51ce221c42888e810122000c3088fcb12b9028605080c50b6e003401d808708d63ffc2ea88a50e4e1c7c31386a10a2202443088491113e101c237846d22aa16041188603194e061c05c40c5801a218c01dc0c501a202842e680870aca148401d8375001a23a4001800d01a63d3438f8e531bea16c416a8f8d01c6039422681550122131c1ed834707b20f4c50c910d0876042c2358ddf1bc635dc6c78a310c12110c0ad823d1e09034e55480ed1df9034615a80c58122000c06280650b12133430882d3014203447a687211cd2035c06d91a10006038c2c4800d01a62a9a06dc0030bda019430882d302aa086c17e40d7800603142c484cd01a2019430880d701c6490c44682db0f724074235841f0921035e00180c50b1213340688f4d0e4239a403280a1001a3d8c52c80d3907a434a032c0030b121844169854d00ca383c04a89b514d629c43a681bb044d034606280a10006003455485b70b1213342e987211ef21844169888d05b60444571802102662bb41cd8142818b209400182d30a9a29ac01040a380061622050c00d11a500ee2e6803b0226028a01dc5cd018a0c1c7eb91cb0076041c05040c5821a1594051c521007502861858d611af635b46c8815b02f60acc333406d88ee04d44c440678c22024201fc543094e0c9c721884c80430084485808300cd00864678067129e01b401f802101220b8c12c84531d36014423591010ed2189413c8be91d8e484a01fc067007e253c0488d371d36101c23591e2807f01b44a3809100ce09d41858829014200fa036c06d11c90286001812b0c1a34dc1a18f3d22f60de203fc507010d01b604882a500cf01fc4a5894f014201b44a6882900ce0b5c03f80e702121c7c6fa87210e02028c131856300362522036c94700da28a44a6894f0b62019c03680a100fe039c08487210e021bcc26688290946235a036c07f129601b44a380a11052253403f84cd129e16c403380e702121c7c6fa8e8f05b61c9c3138f65080e3afc235818f02d60fa410287210e022ec40d587e90fe61a12036c94d129e019c41480a105ae01fc07381090e423dac7348f3b1e8a043c0d380e300da2bca052cf4d0e3e37d43908f6b1f26430c801804f02ca08dc1f8861880ff019c4a6807f014a239448585b7119e0c8c39c894f203e432c029857b1dad02964a38067007e45fc4a6807f0a1644942e9894f0e421c7c7b58df50d42242c29188e52196407c2a882f911ee45744a4407f80fe251c41480a10e52028e4a681090e4239a4414812b0026069c4678f3b11ed0286033803e80ff))) (q (q (ReplayFast.packedGroup 6 0xb5c2918023040a019454485b70ba61c8438f86f31ed61a840368ad305f24924896406d82262da2032c0570e6603240138547070a01b47a6871f0d4237d43908f6b00ae03240138733001a008c4c585cf203a1544235904300ca0784540406580ae0034011898b002e16c401387330a46081417c88f480af015c03280270a8e0e1403d802311e901ee01380230042044c412406d8226008202bc02102121c8437980230236019403684bb086210ec01384bd104a0b5c19b833b0e3e37d439386270e0239a41028f5f00f616c42c5818b00ae2b443e5807c80af009c16b813320320b6c02b407b85ae08145698b790ffe28bc131813304de38ec12f81ed035e1c5a036c02302121c84734858709322b4444c8b651fe6038c1b04065804e01942f4854700da0344048406d804624e4032802702121c847b58e6900460084036887905ae01ec11081dd141a3d146978cce80f7069c79d8a0c80db009c084871f1bea008c801804f08d6154482181e1104901960118065126a046c08487210b621c7c6fa870114de3a3c15687e880cb008c5bc80230236042439086f31cd23f1421d8f45145d015e1ee846b0e2a2bba011c0270046024402b80c302362ec40d38263059e48bc032854d00da07b40f48227012602340109149076205e40a180b880db153430d402380da030c08487210de6008c7e3808680db015c06181090e4201947b58e69004e20c400488fe80cb12dc013805700ca030c08d81090e42069c34c8335004203547dd8093037501960139049004e4094060852300ae008c04380c302121c8408d8027040a0ce434c883510421cfc032881e804701b402b80c302121c8473486f30236009c2a6808b00f6024c01180a3034e029405b83b901aa45241da8cfd01f60e5424a84bb08763d1440f40b780da20a2052c0270a9a20ea051c0c302362ec402b402380da030c08487270c4e1c8408d80270a9a20c401188348117022c03680c302121c84379811b004e024421083351f8a20c2045c02700da02442a6841307be0ee4414406d804e3a8401380570186042439080e301d203ac80581a7044a024404a82d702a215342098c71067e0f7c5968e150a6a410a02bc091019a02dc0618027096e015c167808b1ede083c03686710041022e0138057059e033405b80c31eee01b406a802080db022c013854d014600641338853085a01b41dc91af19fa03ec0f58c8918520294777853c80af033405b80c3004e008402b80d583de19c202bc027096e3e5402b854d014601b40f5888e819b093c01340c18bd2043c01340b78186046c08487210de6235c7e2833506ae069c380802709322b1439386270a9a008c42b40a58b2e02da051c10901161c9c313811b0a9a00ac04988530772103c1ef85a3080e42d4341408b876a214a036c0190a9a0ee48a4806d13fe02340bc4057804e10a4429404385aa03c2013c38f001a042438f8df50e421c04379811b04ea0c2c045802709323dec80085b10aaa3fe43f48e8f0a9e11ac0b58191074e162c21280a2804f0e3c00682a1096e0e3c00682b5011604243908f6b004e40041d0804322ae22b445e8057014a22a202bc38f001a009c1d091570e3212dc15a854509f23c3a013c4b7071e003415a81b70116042439086f30236173425e8d9f092a14748ab8057004e1c642758ef9117d015e1c7800d096e173408d81b71b3e14742e4852102121c8437984bd093a1254261907701161c9c31382750382015c0608d950cea3edc06685511d620c1493b8d9a819b0ad40db82f51b3a26dc4e440c182121c84379907704ea0722052c275004e29946678c0302420b6c5b391af0041028e23080208117022c2a8838f0122003408d81090e42313437984b7056a028c1ab84bd0bd2151424a80ed0d06214a051c4b7071e003415a8551023604243908c4d2002010c2aa88d511ae3ef4010408b81160e3c006810902361c8462688da81170e3c00681090e3e37d43938627201211ac1828407071e4434048407d8b623fe47b28e8f0fd205ac1f4868480eb09d44c5888880e709d4073852300e60b8c00b807d00ea048404c8e6f08d6118c2d185230116154404281dd0a7617dc1718017013239bc2358091055e111424740858b6e02146f840998b6e1cdc39c8f6b0d46094c17c408b84c20b8c00b85b70c0e094c4c387370e0a422a03ec27501ce0244039807d05c6022c6fd86650a22021c47a83b9082637bc06e80de81170b8c2a8857b203a11ac75188f480eb16dc03a8f2d010b1aac391857b0ba501f613a82d10b9604cc451807d08ee079c511407d85a21b9a039c09104ea039c039808b096206a2039c27501ce16dc03982dd00fa030c28582530ba6271439082d7022228ba03ec27501ce01cc49c80910b6e04c43ad87f104a61aac39185d30baa13fc24f81d705c101ce56980c307722b8c095828d073e014a035cf4d0e3e37d4082872a80cb06ac0524035812200be16a80d500d601cc032802f13020dfc01a402f80e601ac032834d0c22035410282d5061615942908d8f030619a43338e990c7a01f45518d5d010a00bc1618d1c80fb339c7eb80c51a3a2ff46d0407380d618442a592330256069406d8073111a023c03e823b04a101f6150836a80d703544db806b0146133449b406b88a23b3403580cd246501ae2288ecd08d6) (ReplayFast.packedGroup 6 0x2dc060400b814a0b440a8800b005e172c168808f0112006c05a80190152009200cc00b005e172c047801b016a02241688177003a224c00c8fe88037004c00d80a306dd0076005802f003a155c878400b803a0084003804d006212640528077009243ec4ea800b05b6016400f80c108d610942d386eb05920774849803f04b2008a02cc04d21e1002e024804d0062029403b82d124520b142d380c10036002c1d3846b223201ea024c61301a6013405282d10092085c0a84049814a0b4471d85a70091013605282d103e2150408382c7010202e41d4861280172bb4168800b009343c406040218092172c16885ed014a00847cc8613015202d438a8151011202ec0f480851c760dbc2d3832b01810126168802f014a008487d922b00920ff406085a70146028416287c706de023c1044049804200bc052809f15da48ac16880bb013225e402c85a70b4a09ac13482c70e2a08440608d97050d008605282d1003e004c00d80810b460cc42a5836f0f8e1cd426a401f814a008200ec0a51369006605180c08007000c041806c8007038c3088aa305aa00bc0a7801f092202fc04b801d0be23cd47548e790032026c2098fd7000606fa00ec01f01c62a8c76684510c22124405f802f01da0f6404d801d17d9007e07180490c22007c05680ab05aa053c3cb80ca8093038c16a814f019a2a8c44680d108a200bc3088fd701aa03b43cb8cb5005e01347bc8c3900d200bc3088415008601242b280791e8601ca06ac5e91e6a3eb41af86a90d6e149401840d1819a120c69b404d836e01342a4809a80e701cc6d040cd85aa184418c8aa3143202fc30886a505aa053c0b8802f1ef20bdc066841320d2392400c80fe819b2a8c50c80bf0c221a9416a814f1fae107c08b83d90d2a03b2064c4ff0d2646742e388eb0a0223a2061c07f11d500b67c882e30059021e1be80868043119401040c188ce008205ec3b9004102e61de8020816f0efc01040b588ea0082054c477004102960998020814710ac01040a1885a008204ec5eb0041026616682a6810b0b44042409782de0c62049c06d01220b5407a802080d300fc308806d0062013c44682db00b6009c034805f04b6077a046c50d010d022e5e38008810b09ac0974007800e257a03ec007025901ee003896480f3001c8ea4077800e2ed2039c007130101c6003912280db001c419406b800e2852034c00712d9019600389a880c7001c4f44061800e2c7202fc0071201016e003893680af001c4e64053800e25ea027c007118100fe00388d88077001c48a4031800e25a2013c00703e645344af4025a13e02ea011c007155a1554558401b88c60082009cb090041003e8808f3b10b1003625680f7015602d40fb829c80130dcc04340078012206c006800702121c8473480090026006c38f85cd103e003c413882f1e76025c0d3849500f2205a009c013001a002400381090e3e37d439386270236208441a87430b62003c2a48829004a20c47478f651d7e0b6c2038d6308d6008a012c00d0012206c0078743000e04f405e80fd1031008e59a804121ea200406c40138bda0034166809d001f0024412400d801a20b4004c007001a173400788d30026012c49881090e3e37d439386270e423dac734811b001a002404a88fb12c216c456d895d1d1e3d940318ebe802700340078091000e046c16a8611005e258415a804323422572007c091000e04243908e69001e0b54308802f082a276c02980210bd619e403b82fc801f001c00782d70256004c0118263004204cc71d8f7f02a1008e010800f05ae02442a5812b002606cc0d3887f000e04243908e690236006c0348023004a1f1c66e81f503c623d479d88c9009e236a012c26709e5008e0958013036206cc8a481a50a96173428f80230f8e00fc01240238b9a147c8608307007e11842b681e3090a37b2007c0070036003c00980270026069c00381090e4239a403480231521009e00b813301c1005e168871117b1003e0488433000e006c2a485cd0a3e0fe2003c00f002e001c01d809105aa18440138415099a014c192803106260bf40d38efd11c5014e266815311b500ee00780170122206c1928031136e2092018c08700a614440d3826d1dfa1a7c7aa88ee804f003401d4007801e00340138091000e02844db8030804f00d40074017801e0034013820500ae00bc00b895080af009c00780910bda042c4124031801a225a013c00f001a009c048803b059a17b433c8824804f003c048800d004e00c401dc0a1136e0ad2018c611059a453420a82fd099a069c77e88ef234223b2013c00d11a6236c20a805e802f003c1858017005e1ca43bd88e712b213340308954802f003c003882a801f003c018802701ce003c02b812b0e52004c0d384df0b82077449c8017118a193446e4017802e148c02d88c700760264173405b8b6244040168efc80af003c40d881d06461ce441a810521961cac038403b8aa2021402d40278076009c6b1403b9042009e00780270063232446f8031010e014c28887e08063039c05481a71ffe11244844027804e094c455400f81ce00342e688d311d2012c12c800d121e00c42db8523040a0b5c4b0806b05c600b4007826d11f6069c83e402780e60082011c1090e3e37d401d8a4914210036285802300ae003448380570192009c3998547070a)) (q (ReplayFast.packedGroup 6 0x18bc0ec84410b16126c1908087007600d44ad400584b20b8c2de8063006213fc048800b092611ac20382790c4a1a2c8f0815b0abe033a001c009004600340018e5b08d6002a001c00d000a000c4694005800a0024011800d05c6000427f86b511aa00ec02284c30de237d4138827a800b0024011800d05c616f400084ff118e098400b88d3232e1ad446b88d5000a233200bc00d0007094c00188a8801b012400480530046000427f809122020224036804f0d3a1a5c203846b0152189c6fa8f6523c23b9c1518043006e0034017401384a60122004c0a30012094c00f88aa80130244010800100c613fc001800f0012004c167804101f2238c49889351256098c019401391ea0274053400f813a02ac40d400981220084031809d000e3cec34b8df50d3a189c37b8063006213fc16f864d03ba123c012846b080e182c3048f650aa2160c2dd801d240212f45c64007809a035c0274003812200840008063007e152c00180d31036013440f882f003a156c7f74003800200fc01a80630256041c042856d000e0c0c00f81a08003024400480610026008c00081a70006003c0208824801f026c2d78067003e005c00740038136165403080c500be000c06b82d70e1a055491d807d0141003e030800f0d2e37d47558608802f007c040809b003e165403080d7011d002604d8595002600040d3801f036e005c0048069001e01bc2a18081004d002600f80170096004c000809b00be39f400c8f7d1eea32ac0db90570b5e165c2cc806700c2008c044806d0d4a02a400d8409073e15b412582a30fde0d3c004401b80da019423580890032069c00d80c101c601f48f28273014247dc34b83cb1bea38ac445401b8112019c03090e31a4e489200bc001003600a40528016805300040db809b00be39f400c8f7d003e024c5ea8ebd05b6004c0d3802722022072013c5af00be008c34b8df5000e181a00dc0010136017c73e80191efa06d48fa8d630099004e011801f004e004a00cc04700aa0282009c0910136017c00081a70046004c46986b511a9004e02480910136165413d80851035000e04d85950109000601180030002023428084b70122018403980c9005a0142005c06d0121000e00180ad001641540118001000e006c00980190282233200dc001003e030c0a088e2802700ac86580e30e721a8c0488e2500c2019c0778d270129002e001882d097e41244984003815a015c000803700fe050402740018122026c2cd8023003e000416d80830016027a000c0290006024404d859500be019c030801f0002010406b804b1bba10dc6b5872d00fa01dc63f808a8003024401480030136017c0338023003e004c00d856d000e36946f68253012e026408e84350eca000200dc09b0b2e017c044806d07ee006a014c0030122026c02f8023003e00e441280790112004c203825308f1000e048809b00be008c82a803901220184033806b0a92008c01482e300c2019c0358549013616bc011801f00060224036855b035900a616d809b0b36007c0388059001600a2056c05f01360242019c5bb006502ae06b88cc800702440018a86802b061c00a405191aa00dc45e910300a2254a053c0d7103d028e00f805a810f2ff4043407d821a01f2031c06300f900c6018807c8143019c045405180ce014204fc81d05c6013204cc8bd04a600da01cc039003a1a2c203808880fb0264048406582ea01f2004c41b0c9e0184004805f00c901d604480908027004c0804029802601d2001c0290005026e457800281330ac400140978026203204acd750005024e009879c811f004c4c540899a6e000a042cf3d0005020e0098d8a8103004c0ed407d9a6a000a03dc0130f0d01e675a800280ef2e2c0014073972e000a038c01310f101be866800280db3a6c001406b9c82000a034c01305b1019e229800280cb177c00140638bb6000a030c60d0005017e2e2800280b7004c46f40598026297202bc013121d014e0098774809f004c483404d80262082025c0130601012600988c88087004c489403f8a2a000a01dc519000500de0098910806b146c00140318bba000a017c01311e100b64999049105d00ae2de802c804f004c4d688c8804b46cc001401b8a8a006a011c959004324e441a80030026236c15288ef0c1a245c010890307de01ba010c0e5229a258200fc27f000500762dc85bb1281006603f88d48027020c001400b814a4512003c03922da259a001c03f00da000c01a80128007000c005805a8007006400180310026013c02f805b012600dc2a480068007004c00180908033004c02d80670085004e036805b0042004c00e806a8027008400f80130016096c0118019004a019403e80bd182a341c02b81dd0aa216ec8418b0c804b094c01d401980420062011c04b0043004c01f9049034e3cec34b8f07136a04849168cce803f004c0188071007e0b5c2a6812b012a096c0038091003e069c113401fa3061304340808c8027017c005c00b002500162a280bd095a001429f855103ba115a00ec25300a5006e05e8c98801717dc0058545004d004e05285ed0026020405380af016202cc2e5801f01da1f9a009c0130bda03b400580708033018c12980608027002c0d180130172007c060840514a5004e00581a300320b440798715177a45840158e3b0026411440740198146) (q (ReplayFast.packedGroup 2 0x427f800700121a2c005c40700e900260008023009a018c2aa81070085001e03180830bda001a002c0030002018c00282531156024400580a9103a040c4714005804613fc12c85bd05c60014187876915ae31a435e86bf0d76017473486a30d9a37d47c88e25219600f40b480c70ac23fb400a8ed90022) (ReplayFast.packedGroup 1 0x40318003000a003c45440058026000e00f80030002018c27f8023000a001c03d803f006e01340048083229a013a004c00b1219001e011805b0b7a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30264 : (runProg 6 (evenMask 217) (s30264,get4 s30264 0) p30264).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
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
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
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
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h8 h20 h24 h28 h30 h42 h46 h56 h64 h76 h80 h84 h90 h99 h106 h107 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u88 := (R u24 Z1182 24)
  have u35 := (R u99 Z1765 99)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have good : Claims4 f s30264 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4596 u48 48) u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1074,(R (R Z5329 u38 38) u90 90),Z1074,Z1074⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z6062 u28 28),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u126 (R Z3210 u110 110) 126)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4990 u14 14) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1369,(R (R Z5456 u38 38) u45 45),Z1369,Z1369⟩,⟨(R (R Z2453 u107 107) u127 127),Z6394,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3521⟩,⟨⟨(R u76 Z574 76),(R (R Z5113 u20 20) u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1601 u127 127),(R (R Z5618 u48 48) u107 107),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u56 Z2667 56),Z6696,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3803⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u48 48),Z5209,(R (R (R Z783 u8 8) u12 12) u48 48),(R (R (R Z783 u8 8) u12 12) u48 48)⟩,⟨(R u99 Z1845 99),(R (R Z5792 u45 45) u107 107),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z7337,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩,(R (R Z4171 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4908 u14 14) u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1125 u88 88),(R Z5357 u90 90),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R Z2081 u120 120),Z6154,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3325⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5029 u14 14) u45 45) u48 48),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u76 Z1426 76),(R Z5490 u48 48),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u57 Z2524 57),Z6444,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3572⟩,⟨⟨Z599,(R (R Z5132 u20 20) u84 84),Z599,Z599⟩,⟨(R u1 Z1669 1),(R (R Z5655 u38 38) u45 45),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6876,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3859⟩,⟨⟨(R u65 Z854 65),Z5235,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1861,(R Z5833 u45 45),Z1861,Z1861⟩,⟨(R u121 Z2960 121),Z7544,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4926 u14 14) u38 38),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1169 71),(R (R Z5398 u48 48) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2202,Z6232,Z2202,Z2202⟩,Z3376⟩,⟨⟨(R u71 Z367 71),(R (R Z5071 u20 20) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1490,(R Z5521 u38 38),Z1490,Z1490⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6538 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3619⟩,⟨⟨Z650,(R (R (R Z5160 u20 20) u84 84) u107 107),Z650,Z650⟩,⟨Z1741,(R (R Z5686 u45 45) u127 127),Z1741,Z1741⟩,⟨Z2771,Z6900,Z2771,Z2771⟩,(R (R (R Z4051 u14 14) u20 20) u84 84)⟩,⟨⟨Z917,(R Z5263 u38 38),Z917,Z917⟩,⟨Z1919,Z5958,Z1919,Z1919⟩,⟨(R u57 Z3033 57),Z7674,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4335 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R (R Z4957 u14 14) u107 107),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u57 Z1248 57),(R Z5435 u45 45),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2342 u110 110),(R Z6304 u80 80),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3446⟩,⟨⟨Z436,(R (R Z5090 u20 20) u84 84),Z436,Z436⟩,⟨Z1559,(R (R Z5571 u48 48) u127 127),Z1559,Z1559⟩,⟨Z2635,Z6610,Z2635,Z2635⟩,Z3696⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5182 u20 20) u84 84) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R Z5726 u38 38) u45 45),(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R u99 (R Z1815 u67 67) 99) u107 107)⟩,⟨(R u56 Z2834 56),Z7032,(R u56 Z2834 56),(R u56 Z2834 56)⟩,(R (R Z4119 u14 14) u127 127)⟩,⟨⟨Z1044,(R (R Z5297 u48 48) u127 127),Z1044,Z1044⟩,⟨(R Z1975 u110 110),Z6008,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3119,Z7808,Z3119,Z3119⟩,(R Z4437 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4647 u45 45) u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u24 Z1079 24),(R (R Z5339 u90 90) u127 127),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u56 Z2036 56),Z6094,(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z287,(R (R Z4995 u14 14) u48 48),Z287,Z287⟩,⟨Z1375,(R (R Z5463 u38 38) u127 127),Z1375,Z1375⟩,⟨Z2497,Z6404,Z2497,Z2497⟩,Z3531⟩,⟨⟨(R u76 Z581 76),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1605 u127 127),(R Z5630 u45 45),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2674,Z6710,Z2674,Z2674⟩,Z3823⟩,⟨⟨(R u1 Z817 1),(R Z5214 u45 45),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1849 99),(R (R Z5800 u48 48) u107 107),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u57 Z2947 57),(R (R Z7444 u28 28) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4187 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z4913 u14 14) u20 20) u45 45) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1129,(R (R (R Z5365 u38 38) u45 45) u90 90),Z1129,Z1129⟩,⟨(R u57 Z2097 57),Z6168,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3337⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5498 u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2541 121),Z6458,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3591⟩,⟨⟨(R Z625 u45 45),(R (R (R Z5137 u20 20) u84 84) u127 127),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u65 Z1695 65),(R Z5661 u38 38),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6886 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3863⟩,⟨⟨Z869,Z5245,Z869,Z869⟩,⟨(R (R Z1893 u38 38) u45 45),(R Z5841 u48 48),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u121 Z2964 121),(R Z7588 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4269 u38 38) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4937 u14 14) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1175 71),(R (R Z5411 u90 90) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u42 Z2245 42),Z6248,(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3385⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1498,Z5530,Z1498,Z1498⟩,⟨Z2599,(R Z6562 u28 28),Z2599,Z2599⟩,Z3639⟩,⟨⟨Z686,(R (R (R Z5167 u20 20) u45 45) u84 84),Z686,Z686⟩,⟨Z1754,Z5693,Z1754,Z1754⟩,⟨(R u126 Z2815 126),Z6930,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4060 u14 14) u90 90)⟩,⟨⟨(R Z941 u20 20),(R (R Z5278 u48 48) u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1923,(R Z5970 u80 80),Z1923,Z1923⟩,⟨(R u121 Z3059 121),(R Z7744 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4375⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4966 u14 14),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u121 Z1279 121),Z5441,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2347,(R Z6336 u80 80),Z2347,Z2347⟩,Z3471⟩,⟨⟨(R u76 Z467 76),(R (R Z5096 u20 20) u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1571,(R Z5590 u45 45),Z1571,Z1571⟩,⟨(R u99 Z2645 99),Z6626,(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3719⟩,⟨⟨(R u7 Z723 7),(R (R Z5188 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1829,(R (R (R Z5731 u38 38) u45 45) u127 127),Z1829,Z1829⟩,⟨Z2863,(R Z7135 u28 28),Z2863,Z2863⟩,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨Z1051,(R Z5312 u127 127),Z1051,Z1051⟩,⟨(R u7 Z1986 7),Z6016,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7845,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R Z4467 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4671 u48 48) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1108,(R Z5346 u90 90),Z1108,Z1108⟩,⟨Z2061,(R Z6112 u80 80),Z2061,Z2061⟩,(R u126 Z3306 126)⟩,⟨⟨Z291,(R Z5000 u14 14),Z291,Z291⟩,⟨Z1379,(R Z5479 u107 107),Z1379,Z1379⟩,⟨(R (R Z2504 u80 80) u110 110),Z6416,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3547⟩,⟨⟨(R u76 Z588 76),(R (R Z5122 u20 20) u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1633,(R (R Z5637 u48 48) u127 127),Z1633,Z1633⟩,⟨(R u56 Z2683 56),Z6823,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3828⟩,⟨⟨(R u1 Z828 1),Z5222,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u99 Z1853 99),(R Z5807 u107 107),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u121 Z2952 121),(R Z7484 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4203⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4917 u14 14) u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 (R u7 Z1139 7) 24),(R (R (R Z5382 u45 45) u90 90) u107 107),(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨(R u46 (R u42 Z2141 42) 46),Z6184,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,Z3352⟩,⟨⟨(R u71 Z325 71),(R (R Z5061 u20 20) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1464,(R Z5508 u127 127),Z1464,Z1464⟩,⟨(R u121 Z2548 121),Z6478,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3606⟩,⟨⟨Z632,(R (R (R Z5142 u20 20) u38 38) u84 84),Z632,Z632⟩,⟨(R u65 Z1703 65),(R Z5674 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2746,(R Z6891 u28 28),Z2746,Z2746⟩,Z3875⟩,⟨⟨Z897,(R Z5250 u45 45),Z897,Z897⟩,⟨Z1899,(R Z5848 u48 48),Z1899,Z1899⟩,⟨(R u57 Z3019 57),(R Z7593 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4289 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4941 u14 14) u38 38) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u56 (R u24 Z1191 24) 56),(R Z5420 u38 38),(R u56 (R u24 Z1191 24) 56),(R u56 (R u24 Z1191 24) 56)⟩,⟨(R u76 Z2286 76),Z6272,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3422⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z5081 u20 20) u48 48) u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1536 126),(R Z5538 u38 38),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2608,Z6572,Z2608,Z2608⟩,Z3661⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R (R Z5172 u20 20) u48 48) u84 84),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R Z1762 u106 106),Z5700,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2825,(R Z6961 u28 28),Z2825,Z2825⟩,(R Z4068 u14 14)⟩,⟨⟨Z961,(R (R Z5285 u45 45) u48 48),Z961,Z961⟩,⟨Z1957,Z5978,Z1957,Z1957⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7761 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R Z4387 u107 107)⟩⟩,⟨⟨⟨Z194,(R Z4973 u14 14),Z194,Z194⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5446 u45 45),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2423 u45 45) u48 48),Z6352,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,Z3495⟩,⟨⟨Z512,(R (R Z5102 u20 20) u84 84),Z512,Z512⟩,⟨Z1580,(R (R Z5599 u38 38) u107 107),Z1580,Z1580⟩,⟨(R u99 Z2649 99),Z6664,(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3775⟩,⟨⟨(R u71 Z746 71),(R Z5194 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1833,(R (R (R Z5737 u38 38) u48 48) u127 127),Z1833,Z1833⟩,⟨(R Z2874 u120 120),(R Z7217 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩,(R (R Z4135 u20 20) u84 84)⟩,⟨⟨Z1058,(R (R Z5318 u90 90) u107 107),Z1058,Z1058⟩,⟨(R u7 Z1997 7),Z6024,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3197 126),(R (R Z4520 u38 38) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4904 u14 14) u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1119,(R (R Z5352 u38 38) u90 90),Z1119,Z1119⟩,⟨Z2074,Z6124,Z2074,Z2074⟩,Z3320⟩,⟨⟨Z295,(R (R Z5008 u14 14) u38 38),Z295,Z295⟩,⟨Z1389,(R Z5484 u45 45),Z1389,Z1389⟩,⟨(R u57 Z2512 57),Z6432,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3564⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R (R Z5127 u20 20) u38 38) u84 84),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5648,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2700,Z6858,Z2700,Z2700⟩,Z3835⟩,⟨⟨(R u65 Z847 65),Z5229,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1857,(R (R Z5818 u45 45) u48 48),Z1857,Z1857⟩,⟨(R u121 Z2956 121),(R Z7522 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4223 u45 45)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4922 u14 14),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1146 7),(R (R (R Z5390 u45 45) u48 48) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u42 Z2151 42),Z6200,(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3359⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5066 u20 20) u48 48) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5514 u48 48),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2576,Z6488,Z2576,Z2576⟩,Z3613⟩,⟨⟨Z644,(R (R (R (R Z5147 u20 20) u38 38) u84 84) u127 127),Z644,Z644⟩,⟨(R u42 Z1726 42),(R Z5681 u45 45),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2766,Z6896,Z2766,Z2766⟩,Z3883⟩,⟨⟨(R Z913 u84 84),(R Z5257 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1905,Z5858,Z1905,Z1905⟩,⟨(R u57 Z3029 57),Z7628,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4317⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4952 u14 14),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1239 57),Z5425,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2332,(R Z6296 u80 80),Z2332,Z2332⟩,Z3430⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1547 u90 90),(R Z5562 u45 45),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2613,Z6592,Z2613,Z2613⟩,Z3670⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z5177 u20 20) u48 48) u84 84) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u99 Z1794 99),(R (R Z5720 u38 38) u107 107),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u56 Z2829 56),(R Z6999 u28 28),(R u56 Z2829 56),(R u56 Z2829 56)⟩,(R (R Z4091 u14 14) u45 45)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5291 u45 45) u127 127),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1966,(R Z5992 u28 28),Z1966,Z1966⟩,⟨Z3102,(R Z7768 u28 28),Z3102,Z3102⟩,(R Z4419 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4980 u14 14) u38 38),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1363 u28 28),Z5450,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6380,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3503⟩,⟨⟨Z519,(R (R (R Z5108 u20 20) u48 48) u84 84),Z519,Z519⟩,⟨Z1585,(R Z5603 u38 38),Z1585,Z1585⟩,⟨(R u99 Z2658 99),Z6682,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3783⟩,⟨⟨(R Z754 u80 80),(R Z5204 u90 90),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1837,(R (R Z5749 u38 38) u127 127),Z1837,Z1837⟩,⟨(R u56 Z2884 56),Z7271,(R u56 Z2884 56),(R u56 Z2884 56)⟩,(R (R (R Z4147 u20 20) u38 38) u84 84)⟩,⟨⟨Z1067,(R Z5325 u90 90),Z1067,Z1067⟩,⟨(R u71 Z2013 71),Z6032,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3203 126),(R Z4531 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4619 u107 107) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1075,(R (R Z5332 u45 45) u90 90),Z1075,Z1075⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6068,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z3231⟩,⟨⟨Z247,(R (R Z4991 u14 14) u38 38),Z247,Z247⟩,⟨Z1370,(R (R Z5457 u38 38) u48 48),Z1370,Z1370⟩,⟨Z2485,Z6398,Z2485,Z2485⟩,Z3522⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5114 u20 20) u84 84) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1602 u127 127),(R (R Z5624 u107 107) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2668,Z6698,Z2668,Z2668⟩,Z3805⟩,⟨⟨(R (R (R (R Z784 u8 8) u12 12) u14 14) u48 48),Z5210,(R (R (R (R Z784 u8 8) u12 12) u14 14) u48 48),(R (R (R (R Z784 u8 8) u12 12) u14 14) u48 48)⟩,⟨(R u99 Z1846 99),(R (R Z5794 u45 45) u107 107),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u57 Z2939 57),(R Z7360 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4175 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4909 u14 14) u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1126 u88 88),(R Z5358 u90 90),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R Z2082 u120 120),Z6162,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3326⟩,⟨⟨(R u7 Z316 7),(R Z5043 u14 14),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1427,(R Z5492 u48 48),Z1427,Z1427⟩,⟨(R u57 Z2525 57),Z6446,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3575⟩,⟨⟨(R Z620 u14 14),(R (R Z5133 u20 20) u84 84),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5656 u38 38) u48 48),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2719,Z6879,Z2719,Z2719⟩,Z3860⟩,⟨⟨(R u65 Z856 65),(R Z5239 u45 45),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1863,(R (R Z5834 u45 45) u127 127),Z1863,Z1863⟩,⟨(R u121 Z2961 121),Z7562,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4255 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4929 u14 14) u45 45),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1171 71),(R (R Z5401 u48 48) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2210 u35 35),(R Z6236 u80 80),(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3380⟩,⟨⟨(R (R Z386 u80 80) u88 88),(R (R (R Z5072 u20 20) u84 84) u127 127),(R (R Z386 u80 80) u88 88),(R (R Z386 u80 80) u88 88)⟩,⟨Z1495,(R Z5524 u45 45),Z1495,Z1495⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6548 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3620⟩,⟨⟨Z651,(R (R (R (R Z5164 u20 20) u84 84) u107 107) u127 127),Z651,Z651⟩,⟨Z1744,(R Z5689 u48 48),Z1744,Z1744⟩,⟨(R u126 Z2803 126),Z6919,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R (R (R Z4052 u14 14) u20 20) u84 84)⟩,⟨⟨Z932,(R Z5264 u38 38),Z932,Z932⟩,⟨Z1920,Z5962,Z1920,Z1920⟩,⟨(R u57 Z3034 57),(R Z7733 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4339 u45 45)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4960 u14 14),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u121 Z1274 121),(R Z5436 u48 48),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2344 u110 110),(R Z6316 u80 80),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3449⟩,⟨⟨Z440,(R (R (R Z5091 u20 20) u38 38) u84 84),Z440,Z440⟩,⟨Z1560,(R Z5576 u127 127),Z1560,Z1560⟩,⟨Z2640,Z6614,Z2640,Z2640⟩,Z3708⟩,⟨⟨(R u7 Z719 7),(R (R Z5183 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R Z5727 u38 38) u45 45),(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R u99 (R Z1816 u67 67) 99) u107 107)⟩,⟨Z2836,Z7052,Z2836,Z2836⟩,(R (R Z4120 u14 14) u127 127)⟩,⟨⟨Z1046,(R Z5302 u127 127),Z1046,Z1046⟩,⟨(R Z1976 u110 110),Z6010,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3120,Z7810,Z3120,Z3120⟩,(R Z4439 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4651 u48 48),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 Z1088 24),(R Z5340 u90 90),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R (R (R Z2052 u8 8) u38 38) u48 48),Z6098,(R (R (R Z2052 u8 8) u38 38) u48 48),(R (R (R Z2052 u8 8) u38 38) u48 48)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z288,(R Z4996 u14 14),Z288,Z288⟩,⟨Z1376,(R (R Z5473 u45 45) u107 107),Z1376,Z1376⟩,⟨(R Z2501 u110 110),(R Z6410 u28 28),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3534⟩,⟨⟨(R u76 Z582 76),(R (R (R Z5119 u20 20) u45 45) u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1606,(R (R Z5631 u45 45) u127 127),Z1606,Z1606⟩,⟨(R u56 Z2677 56),Z6713,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3824⟩,⟨⟨(R u1 Z819 1),Z5216,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u99 Z1850 99),(R (R (R Z5801 u48 48) u107 107) u127 127),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7449 u28 28) u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R (R Z4914 u14 14) u20 20) u48 48) u84 84),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u24 (R u7 Z1132 7) 24),(R (R (R Z5366 u38 38) u48 48) u90 90),(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,⟨(R u121 Z2126 121),Z6172,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3339⟩,⟨⟨(R u71 Z321 71),(R (R Z5058 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1447,(R Z5502 u127 127),Z1447,Z1447⟩,⟨(R u121 Z2542 121),Z6460,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3593⟩,⟨⟨Z628,(R (R (R (R Z5139 u20 20) u38 38) u84 84) u107 107),Z628,Z628⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5662 u38 38) u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6887,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3864⟩,⟨⟨Z873,(R Z5246 u127 127),Z873,Z873⟩,⟨(R (R Z1895 u38 38) u45 45),(R (R Z5842 u48 48) u127 127),(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7589 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4271 u38 38) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4938 u14 14) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1177 u88 88),(R Z5413 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2250,(R Z6256 u28 28),Z2250,Z2250⟩,Z3386⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1499,(R Z5531 u127 127),Z1499,Z1499⟩,⟨Z2602,(R Z6564 u28 28),Z2602,Z2602⟩,Z3641⟩,⟨⟨Z695,(R (R (R Z5168 u20 20) u45 45) u84 84),Z695,Z695⟩,⟨Z1757,Z5694,Z1757,Z1757⟩,⟨(R u126 Z2816 126),Z6931,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4061 u14 14)⟩,⟨⟨(R Z942 u20 20),(R Z5281 u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1951,(R Z5972 u80 80),Z1951,Z1951⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7746 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,(R Z4377 u38 38)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4967 u14 14),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u121 Z1280 121),(R Z5442 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2401,(R Z6340 u80 80),Z2401,Z2401⟩,Z3472⟩,⟨⟨(R u76 Z477 76),(R (R Z5097 u20 20) u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1572,Z5592,Z1572,Z1572⟩,⟨Z2646,Z6628,Z2646,Z2646⟩,Z3752⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5189 u20 20) u84 84) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1830,(R (R Z5732 u38 38) u48 48),Z1830,Z1830⟩,⟨Z2864,Z7143,Z2864,Z2864⟩,(R (R (R Z4127 u20 20) u84 84) u90 90)⟩,⟨⟨Z1053,(R Z5314 u90 90),Z1053,Z1053⟩,⟨(R u7 Z1987 7),Z6018,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7849,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4469 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4679,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1109,(R Z5348 u90 90),Z1109,Z1109⟩,⟨Z2067,Z6118,Z2067,Z2067⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z292,(R (R Z5001 u14 14) u127 127),Z292,Z292⟩,⟨Z1381,(R (R Z5480 u107 107) u127 127),Z1381,Z1381⟩,⟨(R (R Z2506 u80 80) u110 110),Z6418,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,Z3548⟩,⟨⟨(R u76 Z592 76),(R (R Z5123 u20 20) u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1639,Z5639,Z1639,Z1639⟩,⟨(R Z2690 u20 20),(R Z6839 u28 28),(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z3829⟩,⟨⟨(R u65 Z840 65),Z5223,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 Z1854 99),(R (R Z5810 u107 107) u127 127),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u121 Z2953 121),(R Z7491 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4211 u38 38)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4919 u14 14) u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1141 7),(R (R (R Z5383 u48 48) u90 90) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u46 (R u42 Z2143 42) 46),Z6186,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,Z3353⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5062 u20 20) u38 38) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5510 u38 38),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2550 121),Z6482,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3609⟩,⟨⟨Z635,(R (R (R Z5143 u20 20) u38 38) u84 84),Z635,Z635⟩,⟨(R u65 Z1704 65),(R Z5676 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2758,Z6892,Z2758,Z2758⟩,Z3880⟩,⟨⟨Z909,(R Z5251 u48 48),Z909,Z909⟩,⟨Z1900,(R (R Z5849 u48 48) u127 127),Z1900,Z1900⟩,⟨(R u57 Z3020 57),(R Z7594 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4944 u14 14) u45 45) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u56 (R u24 Z1197 24) 56),(R Z5422 u107 107),(R u56 (R u24 Z1197 24) 56),(R u56 (R u24 Z1197 24) 56)⟩,⟨(R u76 Z2287 76),Z6284,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3425⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1541 126),(R (R Z5541 u38 38) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2610,Z6580,Z2610,Z2610⟩,Z3663⟩,⟨⟨(R Z703 u110 110),(R (R (R Z5173 u20 20) u48 48) u84 84),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1763 u106 106),Z5703,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u56 Z2826 56),Z6976,(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R Z4075 u14 14)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5286 u45 45),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1960,Z5980,Z1960,Z1960⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7764 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4391 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4975 u14 14),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5447 u48 48),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2425 u45 45) u48 48),Z6356,(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,Z3498⟩,⟨⟨(R Z514 u12 12),(R (R Z5103 u20 20) u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1581,(R (R Z5600 u38 38) u45 45),Z1581,Z1581⟩,⟨(R u99 Z2651 99),Z6666,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3776⟩,⟨⟨(R u71 Z748 71),(R Z5196 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1834,(R Z5739 u38 38),Z1834,Z1834⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z7255 u28 28),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,(R (R Z4139 u20 20) u84 84)⟩,⟨⟨Z1060,(R (R Z5319 u45 45) u90 90),Z1060,Z1060⟩,⟨(R u71 Z2007 71),Z6026,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3199 126),(R (R Z4521 u38 38) u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z4905 u14 14) u20 20) u84 84) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1121,(R (R Z5354 u90 90) u107 107),Z1121,Z1121⟩,⟨(R Z2077 u120 120),Z6136,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3321⟩,⟨⟨Z296,(R (R (R Z5011 u14 14) u38 38) u127 127),Z296,Z296⟩,⟨Z1390,(R Z5486 u45 45),Z1390,Z1390⟩,⟨(R u57 Z2515 57),Z6434,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3566⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5649 u127 127),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2706,Z6859,Z2706,Z2706⟩,Z3837⟩,⟨⟨(R u65 Z849 65),Z5231,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1858,(R (R Z5819 u45 45) u48 48),Z1858,Z1858⟩,⟨(R u121 Z2957 121),(R Z7525 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4231⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4923 u14 14),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1148 7),(R (R Z5393 u45 45) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u46 (R u42 Z2154 42) 46),Z6212,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,Z3372⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5067 u20 20) u84 84),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1473 u61 61),Z5515,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6492,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3614⟩,⟨⟨Z646,(R (R (R (R Z5157 u20 20) u45 45) u84 84) u107 107),Z646,Z646⟩,⟨(R u42 Z1732 42),(R Z5682 u45 45),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨Z2767,Z6897,Z2767,Z2767⟩,Z3884⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5260 u38 38) u45 45),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1908,(R Z5859 u127 127),Z1908,Z1908⟩,⟨(R u57 Z3030 57),(R Z7650 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4319⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4953 u14 14),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1242 57),Z5427,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2334,(R Z6298 u80 80),Z2334,Z2334⟩,Z3441⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1553,(R (R Z5565 u45 45) u127 127),Z1553,Z1553⟩,⟨Z2620,Z6594,Z2620,Z2620⟩,Z3689⟩,⟨⟨(R u7 Z710 7),(R (R Z5178 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u99 Z1797 99),(R (R Z5721 u38 38) u107 107),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u56 Z2830 56),Z7003,(R u56 Z2830 56),(R u56 Z2830 56)⟩,(R (R Z4096 u14 14) u48 48)⟩,⟨⟨(R Z969 u67 67),(R Z5293 u48 48),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1969,Z5994,Z1969,Z1969⟩,⟨Z3115,Z7772,Z3115,Z3115⟩,Z4423⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4983 u14 14) u45 45),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1364 u28 28),Z5452,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6382,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3505⟩,⟨⟨(R u76 Z522 76),(R (R Z5109 u20 20) u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1590,(R Z5604 u38 38),Z1590,Z1590⟩,⟨(R u99 Z2659 99),Z6686,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3789⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u14 14),(R Z5206 u90 90),(R (R (R Z779 u8 8) u12 12) u14 14),(R (R (R Z779 u8 8) u12 12) u14 14)⟩,⟨Z1838,(R (R Z5752 u38 38) u127 127),Z1838,Z1838⟩,⟨(R u56 (R u24 Z2885 24) 56),Z7288,(R u56 (R u24 Z2885 24) 56),(R u56 (R u24 Z2885 24) 56)⟩,(R (R (R Z4161 u20 20) u48 48) u84 84)⟩,⟨⟨Z1070,(R (R Z5326 u90 90) u127 127),Z1070,Z1070⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6048,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u126 Z3204 126),(R Z4539 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4627 u45 45),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1076,(R (R Z5333 u48 48) u90 90),Z1076,Z1076⟩,⟨(R u71 Z2023 71),Z6080,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R (R Z4993 u14 14) u107 107),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1372,(R Z5458 u38 38),Z1372,Z1372⟩,⟨Z2486,Z6400,Z2486,Z2486⟩,Z3524⟩,⟨⟨(R u76 Z576 76),(R (R Z5115 u20 20) u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1603 u127 127),(R (R Z5625 u45 45) u48 48),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u56 Z2671 56),Z6702,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3806⟩,⟨⟨Z811,(R Z5211 u38 38),Z811,Z811⟩,⟨(R u99 Z1847 99),(R (R (R Z5795 u45 45) u107 107) u127 127),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u57 Z2941 57),(R (R Z7413 u28 28) u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4183 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z4910 u14 14) u20 20) u38 38) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1127,(R Z5361 u90 90),Z1127,Z1127⟩,⟨Z2083,Z6164,Z2083,Z2083⟩,Z3333⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R (R Z5046 u14 14) u127 127),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R u76 Z1430 76),(R (R Z5493 u48 48) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u121 Z2535 121),Z6448,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3579⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R Z5134 u20 20) u84 84),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R u65 Z1692 65),(R Z5657 u38 38),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2735,Z6884,Z2735,Z2735⟩,Z3861⟩,⟨⟨Z859,Z5242,Z859,Z859⟩,⟨Z1870,(R (R Z5837 u45 45) u127 127),Z1870,Z1870⟩,⟨(R u121 Z2962 121),Z7566,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4933 u14 14),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1172 71),(R (R (R Z5402 u48 48) u90 90) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2242,Z6240,Z2242,Z2242⟩,Z3382⟩,⟨⟨Z387,(R (R (R Z5073 u20 20) u84 84) u90 90),Z387,Z387⟩,⟨Z1496,(R Z5525 u48 48),Z1496,Z1496⟩,⟨Z2589,(R Z6552 u28 28),Z2589,Z2589⟩,Z3633⟩,⟨⟨Z683,(R (R (R (R Z5165 u20 20) u45 45) u48 48) u84 84),Z683,Z683⟩,⟨Z1750,(R Z5691 u48 48),Z1750,Z1750⟩,⟨(R u126 Z2806 126),Z6920,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4055 u14 14)⟩,⟨⟨(R Z938 u20 20),(R (R Z5267 u38 38) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1921,Z5964,Z1921,Z1921⟩,⟨(R u121 Z3046 121),(R Z7737 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4347⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4962 u14 14),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u121 Z1276 121),Z5437,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2345 u110 110),(R Z6328 u80 80),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3469⟩,⟨⟨(R u42 Z450 42),(R (R (R Z5094 u20 20) u45 45) u84 84),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1564,(R Z5587 u38 38),Z1564,Z1564⟩,⟨(R u99 Z2642 99),Z6622,(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3713⟩,⟨⟨(R u7 Z720 7),(R (R Z5185 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R Z5728 u38 38) u45 45),(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,⟨Z2837,(R Z7097 u28 28),Z2837,Z2837⟩,(R (R Z4121 u20 20) u84 84)⟩,⟨⟨Z1049,Z5308,Z1049,Z1049⟩,⟨Z1977,Z6012,Z1977,Z1977⟩,⟨Z3121,Z7813,Z3121,Z3121⟩,Z4447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4652 u48 48),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5341 u38 38) u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2057,Z6100,Z2057,Z2057⟩,(R u126 Z3302 126)⟩,⟨⟨Z289,(R Z4997 u14 14),Z289,Z289⟩,⟨Z1377,(R (R Z5474 u48 48) u107 107),Z1377,Z1377⟩,⟨(R (R Z2502 u80 80) u110 110),(R Z6412 u28 28),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,Z3545⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5120 u20 20) u48 48) u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u24 Z1614 24),(R Z5634 u48 48),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨(R u56 Z2678 56),Z6725,(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3826⟩,⟨⟨(R u1 Z823 1),Z5218,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1851 99),(R Z5803 u107 107),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u121 Z2949 121),(R (R Z7451 u28 28) u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4195⟩⟩,⟨⟨⟨Z35,(R (R (R Z4915 u14 14) u20 20) u84 84),Z35,Z35⟩,⟨(R u24 (R u7 Z1135 7) 24),(R (R Z5368 u38 38) u90 90),(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,⟨(R u121 Z2128 121),(R Z6176 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3341⟩,⟨⟨(R u71 Z322 71),(R (R Z5059 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1458,Z5504,Z1458,Z1458⟩,⟨(R u121 Z2544 121),Z6472,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3594⟩,⟨⟨Z629,(R (R (R (R Z5140 u20 20) u38 38) u45 45) u84 84),Z629,Z629⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z5672 u45 45) u107 107),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6888,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3866⟩,⟨⟨Z882,(R Z5247 u38 38),Z882,Z882⟩,⟨(R Z1897 u45 45),(R Z5843 u48 48),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7591 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4272 u38 38) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4939 u14 14) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1184 24),(R (R Z5417 u90 90) u127 127),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u42 Z2256 42),Z6260,(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3388⟩,⟨⟨(R u1 Z402 1),(R (R (R (R Z5077 u20 20) u38 38) u84 84) u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u126 Z1530 126),(R Z5536 u38 38),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2605,(R Z6566 u28 28),Z2605,Z2605⟩,Z3654⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R (R Z5170 u20 20) u45 45) u84 84),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R Z1759 u106 106),Z5696,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u126 Z2818 126),(R Z6940 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4064 u14 14)⟩,⟨⟨Z943,(R Z5283 u107 107),Z943,Z943⟩,⟨Z1953,Z5974,Z1953,Z1953⟩,⟨Z3071,(R Z7757 u28 28),Z3071,Z3071⟩,(R Z4379 u38 38)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4968 u14 14) u38 38),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5443 u38 38),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2418,(R Z6342 u80 80),Z2418,Z2418⟩,Z3475⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z5098 u20 20) u84 84),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1574,Z5593,Z1574,Z1574⟩,⟨(R u99 Z2647 99),Z6658,(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3754⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1831,(R (R Z5734 u38 38) u48 48),Z1831,Z1831⟩,⟨(R (R Z2872 u120 120) u127 127),Z7168,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,(R (R (R Z4128 u20 20) u84 84) u90 90)⟩,⟨⟨Z1054,(R Z5315 u90 90),Z1054,Z1054⟩,⟨(R u7 Z1992 7),Z6020,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7851,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4471 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4691 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1110,(R Z5350 u90 90),Z1110,Z1110⟩,⟨Z2069,Z6120,Z2069,Z2069⟩,Z3318⟩,⟨⟨Z293,(R (R (R Z5004 u14 14) u38 38) u45 45),Z293,Z293⟩,⟨Z1384,(R (R Z5481 u45 45) u48 48),Z1384,Z1384⟩,⟨Z2507,Z6428,Z2507,Z2507⟩,Z3550⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z5125 u20 20) u84 84),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5642 u127 127),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2694,(R Z6844 u28 28),Z2694,Z2694⟩,Z3830⟩,⟨⟨(R u65 Z843 65),(R Z5224 u38 38),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1855,(R (R Z5813 u107 107) u127 127),Z1855,Z1855⟩,⟨(R u121 Z2954 121),(R Z7502 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4219 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z4920 u14 14) u20 20) u84 84) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1143 7),(R (R Z5388 u90 90) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u46 (R u42 Z2147 42) 46),Z6188,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,Z3355⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5512 u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2551 121),Z6484,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3610⟩,⟨⟨Z638,(R (R (R Z5144 u20 20) u38 38) u84 84),Z638,Z638⟩,⟨Z1712,(R Z5678 u107 107),Z1712,Z1712⟩,⟨Z2761,Z6893,Z2761,Z2761⟩,Z3881⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5252,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1902,(R (R Z5852 u48 48) u127 127),Z1902,Z1902⟩,⟨(R u57 Z3021 57),(R Z7595 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4311 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4947 u14 14) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 (R (R Z1203 u8 8) u20 20) 24),(R Z5423 u45 45),(R u24 (R (R Z1203 u8 8) u20 20) 24),(R u24 (R (R Z1203 u8 8) u20 20) 24)⟩,⟨(R u76 Z2288 76),Z6286,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3427⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1542 126),(R (R Z5558 u107 107) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2611,Z6584,Z2611,Z2611⟩,Z3665⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R (R Z5174 u20 20) u48 48) u84 84),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R Z1764 u106 106),(R Z5707 u127 127),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u56 Z2827 56),Z6978,(R u56 Z2827 56),(R u56 Z2827 56)⟩,(R (R Z4079 u14 14) u38 38)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5288 u45 45),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1962,Z5984,Z1962,Z1962⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7765 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4399⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4978 u14 14) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1341,Z5448,Z1341,Z1341⟩,⟨Z2429,(R Z6362 u28 28),Z2429,Z2429⟩,Z3500⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5104 u20 20) u38 38) u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1582,(R (R Z5601 u38 38) u48 48),Z1582,Z1582⟩,⟨(R u99 Z2655 99),Z6672,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3778⟩,⟨⟨(R u71 Z749 71),(R (R Z5197 u38 38) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1835,(R Z5741 u38 38),Z1835,Z1835⟩,⟨(R (R Z2876 u120 120) u127 127),Z7263,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R (R Z4140 u20 20) u84 84)⟩,⟨⟨Z1062,(R (R Z5320 u48 48) u90 90),Z1062,Z1062⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6028,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R u126 Z3200 126),(R (R Z4523 u38 38) u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4906 u14 14) u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1123 u88 88),(R (R Z5355 u45 45) u90 90),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2078,Z6138,Z2078,Z2078⟩,Z3322⟩,⟨⟨(R u7 Z308 7),(R (R (R Z5021 u14 14) u45 45) u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1391,(R (R Z5487 u45 45) u127 127),Z1391,Z1391⟩,⟨(R u57 Z2516 57),Z6440,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3568⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R (R Z5130 u20 20) u45 45) u84 84),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5652 u127 127),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6861,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3854⟩,⟨⟨(R u65 Z851 65),Z5233,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1859,(R (R Z5821 u45 45) u48 48),Z1859,Z1859⟩,⟨(R u121 Z2958 121),(R Z7527 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4232⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4924 u14 14),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1149 7),(R (R Z5395 u45 45) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R u42 Z2160 42) u58 58),Z6224,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,Z3373⟩,⟨⟨(R u71 Z361 71),(R (R Z5068 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1485,Z5517,Z1485,Z1485⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6534 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3615⟩,⟨⟨Z647,(R (R (R (R Z5158 u20 20) u48 48) u84 84) u107 107),Z647,Z647⟩,⟨(R Z1735 u38 38),(R Z5683 u45 45),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2769,Z6898,Z2769,Z2769⟩,Z3886⟩,⟨⟨(R Z915 u90 90),(R (R Z5261 u38 38) u48 48),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1911,(R Z5868 u127 127),Z1911,Z1911⟩,⟨(R u57 Z3031 57),Z7659,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4321⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4954 u14 14),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1244 57),(R Z5432 u38 38),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2336,(R Z6300 u80 80),Z2336,Z2336⟩,Z3443⟩,⟨⟨(R u65 Z430 65),(R (R Z5088 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1554,(R Z5566 u48 48),Z1554,Z1554⟩,⟨Z2626,Z6596,Z2626,Z2626⟩,Z3690⟩,⟨⟨(R u7 Z713 7),(R (R Z5179 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R (R Z5724 u38 38) u107 107) u127 127),(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R u99 (R Z1813 u67 67) 99) u107 107)⟩,⟨(R u56 Z2831 56),Z7014,(R u56 Z2831 56),(R u56 Z2831 56)⟩,(R Z4107 u14 14)⟩,⟨⟨Z1023,(R Z5294 u48 48),Z1023,Z1023⟩,⟨(R Z1971 u110 110),Z5996,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3117,Z7792,Z3117,Z3117⟩,(R Z4427 u38 38)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4986 u14 14),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1365 u28 28),(R Z5453 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2451 u127 127),Z6386,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3517⟩,⟨⟨Z531,(R (R Z5110 u20 20) u84 84),Z531,Z531⟩,⟨Z1591,(R (R Z5607 u38 38) u127 127),Z1591,Z1591⟩,⟨Z2661,Z6688,Z2661,Z2661⟩,Z3799⟩,⟨⟨(R (R (R (R Z780 u8 8) u12 12) u14 14) u48 48),(R (R Z5207 u90 90) u127 127),(R (R (R (R Z780 u8 8) u12 12) u14 14) u48 48),(R (R (R (R Z780 u8 8) u12 12) u14 14) u48 48)⟩,⟨(R Z1842 u35 35),(R (R (R Z5789 u45 45) u48 48) u107 107),(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨(R u56 (R u24 Z2888 24) 56),Z7289,(R u56 (R u24 Z2888 24) 56),(R u56 (R u24 Z2888 24) 56)⟩,(R (R (R Z4163 u20 20) u48 48) u84 84)⟩,⟨⟨Z1072,(R Z5327 u90 90),Z1072,Z1072⟩,⟨(R u71 Z2018 71),Z6052,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3206 126),(R Z4548 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4635 u45 45),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 Z1077 24),(R Z5335 u90 90),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2030,Z6082,Z2030,Z2030⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),(R (R Z4994 u14 14) u45 45),(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨Z1373,(R Z5459 u38 38),Z1373,Z1373⟩,⟨Z2488,Z6402,Z2488,Z2488⟩,Z3528⟩,⟨⟨(R u76 Z580 76),(R (R (R Z5116 u20 20) u38 38) u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1604 u127 127),(R Z5628 u45 45),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u56 Z2672 56),Z6708,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3809⟩,⟨⟨(R u1 Z814 1),(R Z5213 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 Z1848 99),(R (R Z5796 u48 48) u107 107),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u57 Z2946 57),(R Z7428 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4184 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z4912 u14 14) u20 20) u84 84) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1128 u88 88),(R (R Z5362 u90 90) u127 127),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6166,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,Z3335⟩,⟨⟨(R u71 Z318 71),(R (R Z5053 u14 14) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u76 Z1439 76),Z5495,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2538 121),(R Z6456 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3589⟩,⟨⟨(R (R Z623 u14 14) u45 45),(R (R Z5136 u20 20) u84 84),(R (R Z623 u14 14) u45 45),(R (R Z623 u14 14) u45 45)⟩,⟨(R u65 Z1694 65),(R Z5659 u38 38),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2738,Z6885,Z2738,Z2738⟩,Z3862⟩,⟨⟨Z864,Z5243,Z864,Z864⟩,⟨Z1871,(R Z5839 u48 48),Z1871,Z1871⟩,⟨(R u121 Z2963 121),(R Z7568 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4936 u14 14) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1174 71),(R (R Z5407 u90 90) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u42 Z2244 42),Z6244,(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3384⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1497,Z5526,Z1497,Z1497⟩,⟨Z2596,(R Z6560 u28 28),Z2596,Z2596⟩,Z3635⟩,⟨⟨Z684,(R (R (R Z5166 u20 20) u45 45) u84 84),Z684,Z684⟩,⟨Z1751,(R (R Z5692 u48 48) u127 127),Z1751,Z1751⟩,⟨(R u126 Z2807 126),Z6926,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4056 u14 14)⟩,⟨⟨(R Z940 u20 20),(R (R Z5277 u45 45) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1922,Z5968,Z1922,Z1922⟩,⟨(R u121 Z3048 121),(R Z7739 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4371⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R (R Z4965 u14 14) u127 127),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u121 Z1277 121),Z5439,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2346 u110 110),(R Z6332 u80 80),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3470⟩,⟨⟨(R u42 Z460 42),(R (R (R Z5095 u20 20) u48 48) u84 84),(R u42 Z460 42),(R u42 Z460 42)⟩,⟨Z1566,(R Z5589 u107 107),Z1566,Z1566⟩,⟨Z2644,Z6624,Z2644,Z2644⟩,Z3716⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1818,(R (R Z5730 u38 38) u45 45),Z1818,Z1818⟩,⟨Z2851,Z7112,Z2851,Z2851⟩,(R (R Z4123 u20 20) u84 84)⟩,⟨⟨Z1050,(R Z5309 u127 127),Z1050,Z1050⟩,⟨(R u7 Z1981 7),Z6014,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3123,Z7844,Z3123,Z3123⟩,Z4453⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4668 u48 48),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1107,(R (R Z5344 u45 45) u90 90),Z1107,Z1107⟩,⟨Z2058,Z6108,Z2058,Z2058⟩,(R u126 Z3303 126)⟩,⟨⟨Z290,(R Z4998 u14 14),Z290,Z290⟩,⟨Z1378,(R Z5475 u107 107),Z1378,Z1378⟩,⟨(R (R Z2503 u80 80) u110 110),Z6414,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z3546⟩,⟨⟨(R u76 Z587 76),(R (R Z5121 u20 20) u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5636 u48 48),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2680,(R Z6808 u28 28),Z2680,Z2680⟩,Z3827⟩,⟨⟨(R u1 Z825 1),(R Z5221 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u99 Z1852 99),(R (R Z5806 u107 107) u127 127),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u121 Z2951 121),(R Z7466 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4199⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4916 u14 14) u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 (R u7 Z1137 7) 24),(R (R (R Z5372 u38 38) u90 90) u127 127),(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6180,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3351⟩,⟨⟨(R u71 Z324 71),(R (R Z5060 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1461,(R Z5505 u127 127),Z1461,Z1461⟩,⟨(R u121 Z2547 121),Z6476,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3596⟩,⟨⟨Z631,(R (R (R (R Z5141 u20 20) u38 38) u48 48) u84 84),Z631,Z631⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5673 u48 48) u107 107),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6889,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3868⟩,⟨⟨(R Z887 u20 20),(R Z5249 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1898,(R (R Z5846 u48 48) u127 127),Z1898,Z1898⟩,⟨Z3018,(R Z7592 u28 28),Z3018,Z3018⟩,(R (R Z4283 u45 45) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4940 u14 14) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u56 (R u24 Z1186 24) 56),Z5419,(R u56 (R u24 Z1186 24) 56),(R u56 (R u24 Z1186 24) 56)⟩,⟨Z2285,Z6264,Z2285,Z2285⟩,Z3390⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z5080 u20 20) u45 45) u84 84) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1535 126),(R Z5537 u38 38),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2607,(R Z6568 u28 28),Z2607,Z2607⟩,Z3656⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R (R (R Z5171 u20 20) u45 45) u84 84) u127 127),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R Z1760 u106 106),(R Z5697 u127 127),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2821 u120 120),Z6955,(R Z2821 u120 120),(R Z2821 u120 120)⟩,(R Z4067 u14 14)⟩,⟨⟨Z958,(R (R Z5284 u107 107) u127 127),Z958,Z958⟩,⟨Z1954,Z5976,Z1954,Z1954⟩,⟨Z3079,(R Z7759 u28 28),Z3079,Z3079⟩,(R Z4380 u38 38)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4971 u14 14) u45 45),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5445 u107 107),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2420,(R Z6348 u80 80),Z2420,Z2420⟩,Z3491⟩,⟨⟨Z493,(R (R (R Z5101 u20 20) u84 84) u127 127),Z493,Z493⟩,⟨Z1579,Z5594,Z1579,Z1579⟩,⟨Z2648,Z6660,Z2648,Z2648⟩,Z3756⟩,⟨⟨(R u71 Z745 71),(R Z5193 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1832,(R (R Z5736 u38 38) u48 48),Z1832,Z1832⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z7200 u80 80),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,(R (R Z4131 u20 20) u84 84)⟩,⟨⟨Z1056,(R (R Z5316 u38 38) u90 90),Z1056,Z1056⟩,⟨(R u7 Z1993 7),Z6022,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3195 126),(R Z4483 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1112,(R (R Z5351 u90 90) u127 127),Z1112,Z1112⟩,⟨Z2071,Z6122,Z2071,Z2071⟩,Z3319⟩,⟨⟨Z294,(R (R Z5006 u14 14) u38 38),Z294,Z294⟩,⟨Z1386,(R Z5482 u45 45),Z1386,Z1386⟩,⟨(R u57 Z2509 57),Z6430,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3563⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R (R Z5126 u20 20) u84 84) u127 127),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R Z1654 u88 88),Z5643,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2695,(R Z6846 u28 28),Z2695,Z2695⟩,Z3833⟩,⟨⟨(R u65 Z845 65),(R Z5228 u48 48),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1856,(R (R Z5817 u45 45) u48 48),Z1856,Z1856⟩,⟨(R u121 Z2955 121),Z7508,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4221 u45 45)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4921 u14 14) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1145 7),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 (R u42 Z2149 42) 46),(R Z6196 u28 28),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,Z3357⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5065 u20 20) u45 45) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5513 u45 45),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2560,Z6486,Z2560,Z2560⟩,Z3611⟩,⟨⟨Z641,(R (R (R Z5146 u20 20) u38 38) u84 84),Z641,Z641⟩,⟨(R u42 Z1720 42),(R (R Z5679 u107 107) u127 127),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2764,Z6895,Z2764,Z2764⟩,Z3882⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5254,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1903,(R Z5856 u127 127),Z1903,Z1903⟩,⟨(R u57 Z3022 57),(R Z7596 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4315⟩⟩,⟨⟨⟨Z87,(R (R (R Z4951 u14 14) u90 90) u127 127),Z87,Z87⟩,⟨Z1235,(R Z5424 u48 48),Z1235,Z1235⟩,⟨(R (R Z2289 u106 106) u107 107),Z6292,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3428⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5084 u20 20) u84 84) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1546 126),(R (R Z5559 u45 45) u48 48),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2612,Z6588,Z2612,Z2612⟩,Z3666⟩,⟨⟨Z705,(R (R (R Z5176 u20 20) u48 48) u84 84),Z705,Z705⟩,⟨(R u99 Z1792 99),(R (R Z5719 u38 38) u107 107),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R u56 Z2828 56),(R Z6997 u28 28),(R u56 Z2828 56),(R u56 Z2828 56)⟩,(R (R Z4080 u14 14) u38 38)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5290 u45 45),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1963,(R Z5990 u28 28),Z1963,Z1963⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7766 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,Z4407⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4979 u14 14),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1358,Z5449,Z1358,Z1358⟩,⟨Z2431,Z6370,Z2431,Z2431⟩,Z3501⟩,⟨⟨(R Z518 u12 12),(R (R (R Z5107 u20 20) u45 45) u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1584,(R Z5602 u38 38),Z1584,Z1584⟩,⟨(R u99 Z2656 99),Z6680,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3780⟩,⟨⟨(R u71 Z751 71),(R (R Z5201 u48 48) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1836,(R Z5748 u38 38),Z1836,Z1836⟩,⟨(R Z2877 u127 127),Z7270,(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R (R (R Z4145 u20 20) u38 38) u84 84)⟩,⟨⟨Z1064,(R Z5321 u90 90),Z1064,Z1064⟩,⟨(R u71 Z2012 71),Z6030,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3201 126),(R (R Z4524 u38 38) u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4907 u14 14) u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1124 u88 88),(R (R Z5356 u48 48) u90 90),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R Z2079 u120 120),Z6148,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3324⟩,⟨⟨(R u7 Z309 7),(R (R Z5023 u14 14) u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1393,(R Z5488 u48 48),Z1393,Z1393⟩,⟨(R u57 Z2518 57),Z6442,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3570⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R (R Z5131 u20 20) u48 48) u84 84),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u1 Z1666 1),(R (R Z5654 u38 38) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6874,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3858⟩,⟨⟨(R u65 Z853 65),(R Z5234 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1860,(R (R (R Z5822 u45 45) u48 48) u127 127),Z1860,Z1860⟩,⟨(R u121 Z2959 121),(R Z7529 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4239⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4925 u14 14),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1167 71),(R (R (R Z5396 u45 45) u90 90) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2196,Z6226,Z2196,Z2196⟩,Z3375⟩,⟨⟨(R u71 Z364 71),(R (R Z5069 u20 20) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1487,(R Z5520 u127 127),Z1487,Z1487⟩,⟨(R Z2584 u58 58),(R Z6536 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3616⟩,⟨⟨Z649,(R (R (R Z5159 u20 20) u84 84) u107 107),Z649,Z649⟩,⟨Z1739,(R Z5685 u45 45),Z1739,Z1739⟩,⟨Z2770,Z6899,Z2770,Z2770⟩,(R (R (R Z4049 u14 14) u20 20) u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5262 u38 38),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1914,Z5956,Z1914,Z1914⟩,⟨(R u57 Z3032 57),Z7661,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4323⟩⟩,⟨⟨⟨Z141,(R (R Z4955 u14 14) u38 38),Z141,Z141⟩,⟨(R u57 Z1245 57),(R Z5434 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2339,(R Z6302 u80 80),Z2339,Z2339⟩,Z3445⟩,⟨⟨(R u65 Z431 65),(R (R Z5089 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1557,(R Z5568 u48 48),Z1557,Z1557⟩,⟨(R Z2634 u35 35),Z6600,(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3691⟩,⟨⟨(R u7 Z714 7),(R (R Z5181 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R (R Z5725 u38 38) u45 45) u48 48),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u56 Z2833 56),Z7023,(R u56 Z2833 56),(R u56 Z2833 56)⟩,(R Z4108 u14 14)⟩,⟨⟨Z1032,(R Z5296 u48 48),Z1032,Z1032⟩,⟨(R Z1974 u110 110),Z5998,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3118,Z7806,Z3118,Z3118⟩,(R Z4435 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4987 u14 14),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1368,(R (R Z5455 u38 38) u107 107),Z1368,Z1368⟩,⟨(R (R Z2452 u107 107) u127 127),Z6392,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3519⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R Z5111 u20 20) u84 84),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1600,(R (R Z5617 u45 45) u107 107),Z1600,Z1600⟩,⟨Z2666,Z6694,Z2666,Z2666⟩,Z3801⟩,⟨⟨(R (R (R Z782 u8 8) u14 14) u48 48),Z5208,(R (R (R Z782 u8 8) u14 14) u48 48),(R (R (R Z782 u8 8) u14 14) u48 48)⟩,⟨Z1844,(R (R Z5790 u45 45) u107 107),Z1844,Z1844⟩,⟨(R u56 (R u24 Z2897 24) 56),(R Z7322 u28 28),(R u56 (R u24 Z2897 24) 56),(R u56 (R u24 Z2897 24) 56)⟩,(R (R Z4167 u20 20) u84 84)⟩,⟨⟨Z1073,(R Z5328 u90 90),Z1073,Z1073⟩,⟨(R u71 Z2019 71),Z6056,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3208 126),(R (R Z4549 u38 38) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30264 ok30264)
