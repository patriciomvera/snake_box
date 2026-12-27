import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s32091 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457381) (lf 57349) (lf 57349)) (node (lf 1026915284114751620) (lf 1116978477548617756) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027382981) (lf 8781397851398063046664) (lf 14027382981) (lf 14027382981)) (node (lf 860261) (lf 936859785516154954) (lf 860261) (lf 860261))) (node (node (lf 221195) (lf 85767678558219) (lf 221195) (lf 221195)) (node (lf 130303739076749) (lf 126456722931776) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 828753600296828940) (lf 1695823) (lf 1695823)) (lf 811059)) (node (node (lf 1712273) (lf 1026922978950807610) (lf 1712273) (lf 1712273)) (node (lf 105015642742935) (lf 8265006138411358617658) (lf 105015642742935) (lf 105015642742935)) (node (lf 1549291054346977304) (lf 6493992586751244533782) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 3285391)) (node (node (lf 1279072873654419468) (lf 14630469656) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 175926223028272) (lf 1117012562812010586) (lf 175926223028272) (lf 175926223028272)) (node (lf 17248821465) (lf 855785095276511268) (lf 17248821465) (lf 17248821465)) (lf 3424567))) (node (node (node (lf 1597573) (lf 3359091) (lf 1597573) (lf 1597573)) (node (lf 2617548809) (lf 11543756844) (lf 2617548809) (lf 2617548809)) (node (lf 15638143185) (lf 972878683709308936) (lf 15638143185) (lf 15638143185)) (node (lf 15235375275) (lf 8781650089261079969866) (lf 15235375275) (lf 15235375275))) (node (node (lf 95118293049477) (lf 12214919222) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468967) (lf 123159932829786) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 909828289194442764) (lf 14966972619) (lf 14966972619)) (lf 8121147447)) (node (node (lf 7748434236364146507923) (lf 1008918473160097803) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576050203) (lf 918839882871832640) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066907) (lf 8781442895090918227990) (lf 122610245066907) (lf 122610245066907)) (lf 3260685)) (node (node (lf 6375858207) (lf 918839882200645656) (lf 6375858207) (lf 6375858207)) (node (lf 17248559281) (lf 936845487771353136) (lf 17248559281) (lf 17248559281)) (node (lf 1876069) (lf 8560081975002093977638) (lf 1876069) (lf 1876069)) (lf 3195205))) (node (node (node (lf 4630585349) (lf 3441021) (lf 4630585349) (lf 4630585349)) (node (lf 10994520702000933650442) (lf 918828890439909420) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 120410282221763) (lf 828743704692031500) (lf 120410282221763) (lf 120410282221763)) (lf 15906676941)) (node (node (lf 647215) (lf 15033491552) (lf 647215) (lf 647215)) (node (lf 401455) (lf 8264979114614571089974) (lf 401455) (lf 401455)) (node (lf 1008921229322190992) (lf 8191327223218675843084) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 136905775456441)) (node (node (lf 86871553228934) (lf 9060728918) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953559227) (lf 1008918473160179788) (lf 12953559227) (lf 12953559227)) (node (lf 69825498701911) (lf 828755800259641370) (lf 69825498701911) (lf 69825498701911)) (lf 3277079)) (node (node (lf 15101075613) (lf 8456421400) (lf 15101075613) (lf 15101075613)) (node (lf 8338874188302428700867) (lf 6493920521460625080328) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616135) (lf 7969786166841337839658) (lf 61029942616135) (lf 61029942616135)) (lf 3457357))) (node (node (node (lf 1105927) (lf 119855827861528) (lf 1105927) (lf 1105927)) (node (lf 11068532859376786292772) (lf 136351656640566) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 100344827939109294114947084) (lf 8781325796003048243212) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7449944113)) (node (node (lf 7600842271574581133446) (lf 100064618528822) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282388643) (lf 9150503894947532996662) (lf 12282388643) (lf 12282388643)) (node (lf 14094467220) (lf 8560036929110215540756) (lf 14094467220) (lf 14094467220)) (lf 2105581)) (node (node (lf 102814874558611) (lf 1117018061242564708) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405495) (lf 1026943867054456918) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843297) (lf 7010510435711887654948) (lf 1843297) (lf 1843297)) (lf 3260711)) (node (node (lf 11476967587) (lf 105563585773596) (lf 11476967587) (lf 11476967587)) (node (lf 1613957) (lf 7010501413119470108680) (lf 1613957) (lf 1613957)) (node (lf 135805726941351) (lf 8191327243009885143088) (lf 135805726941351) (lf 135805726941351)) (lf 3490139)))) (node (node (node (node (lf 548871) (lf 3424615) (lf 548871) (lf 548871)) (node (lf 3691307043) (lf 8412724189696705167388) (lf 3691307043) (lf 3691307043)) (node (lf 14564335815) (lf 828759097586614280) (lf 14564335815) (lf 14564335815)) (node (lf 15638257893) (lf 999913478834339920) (lf 15638257893) (lf 15638257893))) (node (node (lf 1269899) (lf 1116978478823964700) (lf 1269899) (lf 1269899)) (node (lf 8707709976289488486540) (lf 119860458373196) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449747535) (lf 7010528436916257636364) (lf 7449747535) (lf 7449747535)) (lf 2023635)) (node (node (lf 1812111379) (lf 918839882200645643) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925142) (lf 864793391492759610) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843417) (lf 8560027923010472411158) (lf 1843417) (lf 1843417)) (lf 3449251)) (node (node (lf 86322065875085) (lf 16643981336) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691389105) (lf 1035951068054077536) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913040483) (lf 999900283352629284) (lf 6913040483) (lf 6913040483)) (lf 3506491))) (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 7046750217) (lf 7084387488397454164012) (lf 7046750217) (lf 7046750217)) (node (lf 1044953874766020804) (lf 7305766411889671651336) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 129757540335786) (lf 8781695136252470034526) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 6346382602072256233604) (lf 12483387450) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819243183) (lf 14630764634) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 7305766414088694906892) (lf 16040845519) (lf 16040845519)) (lf 7986798679)) (node (node (lf 10537312403) (lf 1035940073810214988) (lf 10537312403) (lf 10537312403)) (node (lf 11585104749883086422042) (lf 918839885556187200) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122060489244826) (lf 936849887629803542) (lf 122060489244826) (lf 122060489244826)) (lf 3211535)) (node (node (lf 1826975) (lf 105561572507672) (lf 1826975) (lf 1826975)) (node (lf 5033730115) (lf 999907976779907142) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076773038304280612) (lf 909828290939273254) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211591))) (node (node (node (lf 4630683653) (lf 3359103) (lf 4630683653) (lf 4630683653)) (node (lf 11611234467) (lf 8412697176895033917484) (lf 11611234467) (lf 11611234467)) (node (lf 14698537163) (lf 7453151215494289850380) (lf 14698537163) (lf 14698537163)) (lf 8523735143)) (node (node (lf 1302673) (lf 15436144742) (lf 1302673) (lf 1302673)) (node (lf 4362477585) (lf 7527136373262611120182) (lf 4362477585) (lf 4362477585)) (node (lf 1794259) (lf 828744804740546580) (lf 1794259) (lf 1794259)) (lf 136904835801273)) (node (node (lf 13745439023113) (lf 1008926172627337306) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559197) (lf 8412697194487219961932) (lf 12953559197) (lf 12953559197)) (node (lf 105785658228184424664186958) (lf 7674638252865355120666) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3195163)) (node (node (lf 123158188507292) (lf 119855223881752) (lf 123158188507292) (lf 123158188507292)) (node (lf 1459221259480481796) (lf 6124994647185017716744) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 61029808136231) (lf 855785096081817648) (lf 61029808136231) (lf 61029808136231)) (lf 3244369))) (node (node (node (lf 581639) (lf 136348502523928) (lf 581639) (lf 581639)) (node (lf 11068532859376786243596) (lf 12482953274) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 130306155323595) (lf 6493947545257412608012) (lf 130306155323595) (lf 130306155323595)) (lf 1657385143260479568)) (node (node (lf 5435957261) (lf 1026920779927552054) (lf 5435957261) (lf 5435957261)) (node (lf 837769598262853778) (lf 100064014549046) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 52232775720983) (lf 936849887495585812) (lf 52232775720983) (lf 52232775720983)) (lf 69826438225983)) (node (node (lf 120409073901723) (lf 126453166358630) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691372703) (lf 1117018059967332438) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332555800657) (lf 8560036937906308562980) (lf 53332555800657) (lf 53332555800657)) (lf 3522857)) (node (node (lf 12013854883) (lf 123155772080156) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311429) (lf 8191093033839028895752) (lf 125907840311429) (lf 125907840311429)) (node (lf 8781695141208057757862) (lf 891817192172601406) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3277151)))) (node (node (node (node (lf 286739) (lf 3309935) (lf 286739) (lf 286739)) (node (lf 100617059360931) (lf 105564659515436) (lf 100617059360931) (lf 100617059360931)) (node (lf 14564253833) (lf 7969786148149640167432) (lf 14564253833) (lf 14564253833)) (node (lf 16040960227) (lf 1071975470918910040) (lf 16040960227) (lf 16040960227))) (node (node (lf 42334217707533) (lf 11543863340) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719403) (lf 136353133035596) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 8191120057635816423436) (lf 6375989319) (lf 6375989319)) (lf 1728691)) (node (node (lf 10403094675) (lf 1008911876090232843) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184567) (lf 1026922976333447226) (lf 136902151184567) (lf 136902151184567)) (node (lf 1794139) (lf 8191102048734865047574) (lf 1794139) (lf 1794139)) (lf 3178761)) (node (node (lf 103914386137229) (lf 918834384642424856) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197744817) (lf 1117019159881777254) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876195) (lf 8191327236412815376420) (lf 1876195) (lf 1876195)) (lf 3350935))) (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (node (lf 7046832137) (lf 8265006130714777223212) (lf 7046832137) (lf 7046832137)) (node (lf 1044953874766020744) (lf 8781623031379431981064) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 893005)) (node (node (lf 7527046286980775231620) (lf 13690830859) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040452267) (lf 15033417824) (lf 16040452267) (lf 16040452267)) (node (lf 12396644407632502292496) (lf 7453376395475658784780) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 16712130743)) (node (node (lf 47830433718291) (lf 119852807929867) (lf 47830433718291) (lf 47830433718291)) (node (lf 105015911276699) (lf 8265123235300205346880) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241869901) (lf 7969903249436533407766) (lf 6241869901) (lf 6241869901)) (lf 3326223)) (node (node (lf 12819095703) (lf 1035940071326973976) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 6051162634893771505672) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132901) (lf 1044936279760633894) (lf 130307766132901) (lf 130307766132901)) (lf 3342663))) (node (node (node (lf 11074084997) (lf 3473791) (lf 11074084997) (lf 11074084997)) (node (lf 12550758563) (lf 102266795671606) (lf 12550758563) (lf 12550758563)) (node (lf 44535388921925) (lf 8559955859918876213260) (lf 44535388921925) (lf 44535388921925)) (lf 13503584176538181550126)) (node (node (lf 1433739) (lf 16643981323) (lf 1433739) (lf 1433739)) (node (lf 864788446912544912) (lf 8412580088802280210486) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569875) (lf 6493992585651732906004) (lf 14698569875) (lf 14698569875)) (lf 1121531562716496056)) (node (node (lf 1269787) (lf 119856096591962) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 1008918475173527628) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025195727) (lf 7674701303260138422298) (lf 123710025195727) (lf 123710025195727)) (lf 3326235)) (node (node (lf 1335331) (lf 1035953265466703896) (lf 1335331) (lf 1335331)) (node (lf 15369543875) (lf 8781325793804024987656) (lf 15369543875) (lf 15369543875)) (node (lf 128108608643239) (lf 936849889374634032) (lf 128108608643239) (lf 128108608643239)) (lf 3490135))) (node (node (node (lf 1630343) (lf 10469212171) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 126456320278586) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 7453178237092054122508) (lf 114912724033677) (lf 114912724033677)) (lf 958547)) (node (node (lf 9731940489) (lf 100064618856502) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578646) (lf 9150593966940080570422) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511432038939215151174) (lf 7674755343157132083220) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 14093884496544365527102)) (node (node (lf 8043618172539944263818) (lf 11543085080) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 864796144299327662) (lf 136347898544214) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1585320401323098192) (lf 7969759141945038684196) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3260715)) (node (node (lf 8338730055520019054755) (lf 10470015004) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027664488512300269574) (lf 828753600028393480) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1908841) (lf 891820490707484740) (lf 1908841) (lf 1908841)) (lf 3408225)))) (node (node (node (node (lf 1106053) (lf 3441009) (lf 1106053) (lf 1106053)) (node (lf 1035927981061849222) (lf 123156845821996) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027366537) (lf 855785093397463048) (lf 14027366537) (lf 14027366537)) (node (lf 15906463915) (lf 8781695118660283990078) (lf 15906463915) (lf 15906463915))) (node (node (lf 81000834017446539126980612) (lf 1026915282369413164) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 15301640278) (lf 3154468903) (lf 3154468903)) (node (lf 14027448519) (lf 7969786150348663422988) (lf 14027448519) (lf 14027448519)) (lf 2023543)) (node (node (lf 12013723795) (lf 112159246434380) (lf 12013723795) (lf 12013723795)) (node (lf 16644513974) (lf 1008908579568877626) (lf 16644513974) (lf 16644513974)) (node (lf 104576584825608357357895706) (lf 828759098526138390) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326217)) (node (node (lf 4228112411) (lf 102260353220632) (lf 4228112411) (lf 4228112411)) (node (lf 12953559217) (lf 101165405528090) (lf 12953559217) (lf 12953559217)) (node (lf 15504007363) (lf 828759099599880230) (lf 15504007363) (lf 15504007363)) (lf 3473729))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 864785694911365164) (lf 1400875) (lf 1400875)) (node (lf 12175202411205714526218) (lf 6051198665889813790732) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 7315497005)) (node (node (lf 90119) (lf 1138774) (lf 90119) (lf 90119)) (node (lf 8781505959783715651750) (lf 136354877866086) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101206733) (lf 7969903243938975268876) (lf 15101206733) (lf 15101206733)) (lf 13872496543863466164312)) (node (node (lf 84023517438318590189256710) (lf 125353386082390) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 855787295844221082) (lf 1008911878103760960) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6241755165) (lf 6272631660065350516762) (lf 6241755165) (lf 6241755165)) (lf 3326229)) (node (node (lf 15100797085) (lf 123151745466392) (lf 15100797085) (lf 15100797085)) (node (lf 14161600707) (lf 7453115184498247565320) (lf 14161600707) (lf 14161600707)) (node (lf 1062977070778040484) (lf 8191327237512327004198) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3260747))) (node (node (node (lf 13221601413) (lf 1138712) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 119858981978166) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132727140421) (lf 6493929530858903093260) (lf 51132727140421) (lf 51132727140421)) (lf 7449976937)) (node (node (lf 1695879) (lf 1138814) (lf 1695879) (lf 1695879)) (node (lf 105564995944592) (lf 918834385313693750) (lf 105564995944592) (lf 105564995944592)) (node (lf 14564237461) (lf 7231871355800711905300) (lf 14564237461) (lf 14564237461)) (lf 1007675)) (node (node (lf 85232590957989897410068490) (lf 123154363039840) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216705591) (lf 1026940568519524438) (lf 69823216705591) (lf 69823216705591)) (node (lf 123160269373598) (lf 8781587012478017601562) (lf 123160269373598) (lf 123160269373598)) (lf 3490077)) (node (node (lf 3422871587) (lf 8043555121041219354652) (lf 3422871587) (lf 3422871587)) (node (lf 1679557) (lf 6125057697579801018376) (lf 1679557) (lf 1679557)) (node (lf 128108608413863) (lf 1071957878195994672) (lf 128108608413863) (lf 128108608413863)) (lf 3359067))) (node (node (node (lf 9739988966106397196292) (lf 837755296490422283) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130304007577765) (lf 12885606464) (lf 130304007577765) (lf 130304007577765)) (node (lf 936861435992506508) (lf 6493992581253686394892) (lf 936861435992506508) (lf 936861435992506508)) (lf 974899)) (node (node (lf 1187977) (lf 981886979388424203) (lf 1187977) (lf 1187977)) (node (lf 101717107859607) (lf 1035927978309894198) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769431) (lf 6125012669280108625942) (lf 66526963769431) (lf 66526963769431)) (lf 141303889002688)) (node (node (lf 51129237020685) (lf 12482723864) (lf 51129237020685) (lf 51129237020685)) (node (lf 860289795624386718) (lf 8486529214475047567450) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 141302345490641) (lf 7453277329477995986980) (lf 141302345490641) (lf 141302345490641)) (lf 3440941)) (node (node (lf 125905692565667) (lf 8043645193033766928412) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893165251) (lf 7674593206973476683784) (lf 13893165251) (lf 13893165251)) (node (lf 8121032807) (lf 972886383511928902) (lf 8121032807) (lf 8121032807)) (lf 3514795))))) (node (node (node (node (node (lf 90117) (lf 3539301) (lf 90117) (lf 90117)) (node (lf 125355399856260) (lf 8265123215508996046876) (lf 125355399856260) (lf 125355399856260)) (node (lf 14564253893) (lf 6494019600652427411464) (lf 14564253893) (lf 14564253893)) (node (lf 8121032805) (lf 999910180299456586) (lf 8121032805) (lf 8121032805))) (node (node (lf 352267) (lf 981870486713761803) (lf 352267) (lf 352267)) (node (lf 6936768500368374268044) (lf 136352327729216) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465227) (lf 8191102043237306908684) (lf 5436465227) (lf 5436465227)) (lf 679987)) (node (node (lf 14027202705) (lf 1035930178205564986) (lf 14027202705) (lf 14027202705)) (node (lf 135802505322663) (lf 8412580091001303466042) (lf 135802505322663) (lf 135802505322663)) (node (lf 1549304248486510616) (lf 828752501456273430) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 3318163)) (node (node (lf 10537361557) (lf 15033171992) (lf 10537361557) (lf 10537361557)) (node (lf 21475369008) (lf 8486529217773582450784) (lf 21475369008) (lf 21475369008)) (node (lf 17248821457) (lf 891813892295540772) (lf 17248821457) (lf 17248821457)) (lf 3522871))) (node (node (node (lf 1138823) (lf 3391859) (lf 1138823) (lf 1138823)) (node (lf 7046750245) (lf 6863008545114027376684) (lf 7046750245) (lf 7046750245)) (node (lf 14564335753) (lf 999900281473581064) (lf 14564335753) (lf 14564335753)) (node (lf 130857723248842) (lf 8560289163674697580624) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 112710479093893) (lf 12214255627) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449600047) (lf 125358956118106) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 936849886958714892) (lf 16040714443) (lf 16040714443)) (lf 8523800679)) (node (node (lf 1220629) (lf 1008918476045942860) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909034) (lf 8043699256020504772672) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610245001371) (lf 855785094336987158) (lf 122610245001371) (lf 122610245001371)) (lf 3293453)) (node (node (lf 1302683) (lf 105558888153112) (lf 1302683) (lf 1302683)) (node (lf 9445602264933595545776) (lf 999895882152001584) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 55531981545509) (lf 855785095410728998) (lf 55531981545509) (lf 55531981545509)) (lf 3227973))) (node (node (node (lf 1409392645) (lf 3473789) (lf 1409392645) (lf 1409392645)) (node (lf 102816082665643) (lf 981879282807259180) (lf 102816082665643) (lf 102816082665643)) (node (lf 13758980291) (lf 7010429357724455305228) (lf 13758980291) (lf 13758980291)) (lf 15906676909)) (node (node (lf 81605370723245044590002182) (lf 15033524320) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362477613) (lf 8412553067204515938358) (lf 4362477613) (lf 4362477613)) (node (lf 1728595) (lf 8781650055176219508748) (lf 1728595) (lf 1728595)) (lf 141303956185305)) (node (node (lf 100065692762246) (lf 8456421387) (lf 100065692762246) (lf 100065692762246)) (node (lf 12685107373) (lf 1026932871938097228) (lf 12685107373) (lf 12685107373)) (node (lf 53332690001951) (lf 7010528444612839030810) (lf 53332690001951) (lf 53332690001951)) (lf 3293463)) (node (node (lf 15101075601) (lf 1008926169741606936) (lf 15101075601) (lf 15101075601)) (node (lf 1613893) (lf 828743704423596040) (lf 1613893) (lf 1613893)) (node (lf 61029942616103) (lf 891813892698193962) (lf 61029942616103) (lf 61029942616103)) (lf 3490125))) (node (node (node (lf 73735) (lf 125353386082328) (lf 73735) (lf 73735)) (node (lf 90673421184014633310388236) (lf 12214845494) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100344827939107644646129676) (lf 6051225687487578062860) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7449747505)) (node (node (lf 1187857) (lf 981884783653765174) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 1008906378532274230) (lf 12282388627) (lf 12282388627)) (node (lf 14497120404) (lf 828759098391920660) (lf 14497120404) (lf 14497120404)) (lf 2105533)) (node (node (lf 120407060603027) (lf 125353654730852) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691405487) (lf 1035951066443415638) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690051161) (lf 7305658340891777351716) (lf 53332690051161) (lf 53332690051161)) (lf 3309863)) (node (node (lf 12013838499) (lf 112160655638556) (lf 12013838499) (lf 12013838499)) (node (lf 15369543813) (lf 7305649318299359805448) (lf 15369543813) (lf 15369543813)) (node (lf 131407143297191) (lf 8781623053369664536624) (lf 131407143297191) (lf 131407143297191)) (lf 3539291)))) (node (node (node (node (lf 155659) (lf 3457383) (lf 155659) (lf 155659)) (node (lf 6912532515) (lf 9150593952646429409308) (lf 6912532515) (lf 6912532515)) (node (lf 15638077639) (lf 7010555456314998652936) (lf 15638077639) (lf 15638077639)) (node (lf 16712016103) (lf 1044949475108126800) (lf 16712016103) (lf 16712016103))) (node (node (lf 1400971) (lf 85770362912779) (lf 1400971) (lf 1400971)) (node (lf 8707709974640019669132) (lf 123158993305676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302214727) (lf 7305676342096147333132) (lf 5302214727) (lf 5302214727)) (lf 2023603)) (node (node (lf 1812127763) (lf 105562176667712) (lf 1812127763) (lf 1812127763)) (node (lf 9076626847213796245654) (lf 918836584336949306) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711950553) (lf 6494001593950499291158) (lf 16711950553) (lf 16711950553)) (lf 3482023)) (node (node (lf 10537312397) (lf 1032216) (lf 10537312397) (lf 10537312397)) (node (lf 12953575609) (lf 1117015861346893920) (lf 12953575609) (lf 12953575609)) (node (lf 6778806339) (lf 1044936279626416164) (lf 6778806339) (lf 6778806339)) (lf 3522875))) (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (node (lf 3288637449) (lf 837764097147093036) (lf 3288637449) (lf 3288637449)) (node (lf 972891882010476680) (lf 7453376393276635529224) (lf 972891882010476680) (lf 972891882010476680)) (lf 130857051963562)) (node (node (lf 7526974222789667537028) (lf 12886007872) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040468655) (lf 125359358771296) (lf 16040468655) (lf 16040468655)) (node (lf 8781650092566125297862) (lf 7453340366678639755276) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7986798647)) (node (node (lf 10537312389) (lf 1117004867103031372) (lf 10537312389) (lf 10537312389)) (node (lf 94905178124557991190806554) (lf 981890277923536960) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122060489179290) (lf 972878684648833046) (lf 122060489179290) (lf 122060489179290)) (lf 3244303)) (node (node (lf 10671579287) (lf 112155958018072) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 999910175803162698) (lf 5033746499) (lf 5033746499)) (node (lf 107598678058756990325784612) (lf 936849888703545382) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3227975))) (node (node (node (lf 4630814725) (lf 3383707) (lf 4630814725) (lf 4630814725)) (node (lf 12550774955) (lf 8412724198492798189612) (lf 12550774955) (lf 12550774955)) (node (lf 14698504387) (lf 7674512144379207122956) (lf 14698504387) (lf 14698504387)) (lf 7449927727)) (node (node (lf 1433745) (lf 15435874315) (lf 1433745) (lf 1433745)) (node (lf 532529) (lf 864791189785149494) (lf 532529) (lf 532529)) (node (lf 1728707) (lf 7453160227091591118868) (lf 1728707) (lf 1728707)) (lf 1153058410315186392)) (node (node (lf 48929945346069) (lf 1117012563684425818) (lf 48929945346069) (lf 48929945346069)) (node (lf 12684992669) (lf 981896877409255500) (lf 12684992669) (lf 12684992669)) (node (lf 105784551419033653416149022) (lf 891813891624452122) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244315)) (node (node (lf 1008911880251736208) (lf 1026943867054456856) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1459221259950268420) (lf 6493929528659879837704) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 108203214782563847118798918) (lf 882806693846089776) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342673))) (node (node (node (lf 1122439) (lf 9060728856) (lf 1122439) (lf 1122439)) (node (lf 97318390292645) (lf 119859250413626) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 828747003226963980) (lf 114912724082829) (lf 114912724082829)) (lf 1657385143260479536)) (node (node (lf 3288473609) (lf 1035927978913873974) (lf 3288473609) (lf 3288473609)) (node (lf 1499191) (lf 8265123229802647207990) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 972878684514615316) (lf 48934106488855) (lf 48934106488855)) (lf 14093884496544902529118)) (node (node (lf 120409073868947) (lf 136348502573176) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911309487) (lf 125352782102614) (lf 105015911309487) (lf 105015911309487)) (node (lf 12986944728738600517712) (lf 6494019616045590200356) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162411)) (node (node (lf 15235080355) (lf 125354795368476) (lf 15235080355) (lf 15235080355)) (node (lf 15369543813) (lf 8560027915313891016712) (lf 15369543813) (lf 15369543813)) (node (lf 9076843046387410583718) (lf 972881985465417790) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3318163)))) (node (node (node (node (lf 548883) (lf 3342703) (lf 548883) (lf 548883)) (node (lf 127005875298467) (lf 112161729380396) (lf 127005875298467) (lf 127005875298467)) (node (lf 15637995657) (lf 8191147077034557440008) (lf 15637995657) (lf 15637995657)) (node (lf 16040960203) (lf 1044957171689521246) (lf 16040960203) (lf 16040960203))) (node (node (lf 42334217805837) (lf 837764098019508268) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719399) (lf 13691240524) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 8781415867995595816972) (lf 7449731143) (lf 7449731143)) (lf 135255098540210)) (node (node (lf 12013707411) (lf 1026926277485690944) (lf 12013707411) (lf 12013707411)) (node (lf 12886417590) (lf 102263037804602) (lf 12886417590) (lf 12886417590)) (node (lf 52232909840411) (lf 8560036930209727168534) (lf 52232909840411) (lf 52232909840411)) (lf 3211529)) (node (node (lf 846763051944411276) (lf 100061329932312) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 17248559295) (lf 693631316280950796) (lf 17248559295) (lf 17248559295)) (node (lf 15369789635) (lf 8560289139485441769508) (lf 15369789635) (lf 15369789635)) (lf 3375425))) (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (node (lf 1333122667527847972) (lf 8412580083304722071596) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1044953874766004360) (lf 8781650052977196253192) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 892973)) (node (node (lf 139275) (lf 13691347020) (lf 139275) (lf 139275)) (node (lf 12819226791) (lf 126459138850916) (lf 12819226791) (lf 12819226791)) (node (lf 14027448525) (lf 7674737324360576057356) (lf 14027448525) (lf 14027448525)) (lf 16577781943)) (node (node (lf 47830836387863) (lf 119856096297046) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015911211163) (lf 8412697187890150195264) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241869853) (lf 8191291199919214952470) (lf 6241869853) (lf 6241869853)) (lf 3178773)) (node (node (lf 14966579351) (lf 1117004865827602456) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 6124949611188743929864) (lf 14161584323) (lf 14161584323)) (node (lf 128108474179749) (lf 1071957877524906022) (lf 128108474179749) (lf 128108474179749)) (lf 3162443))) (node (node (node (lf 13221568645) (lf 3506559) (lf 13221568645) (lf 13221568645)) (node (lf 6862972516324592599178) (lf 105565330604086) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 59928820162635) (lf 8781316788803793485836) (lf 59928820162635) (lf 59928820162635)) (lf 16040911055)) (node (node (lf 1695883) (lf 16644137080) (lf 1695883) (lf 1695883)) (node (lf 105564995961004) (lf 8486367065097252634678) (lf 105564995961004) (lf 105564995961004)) (node (lf 14564352197) (lf 828752501322055700) (lf 14564352197) (lf 14564352197)) (lf 1153058409375531192)) (node (node (lf 50031738724379) (lf 1026943867054456843) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956087) (lf 8486529206778466173004) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025195679) (lf 8781505947684724785178) (lf 123710025195679) (lf 123710025195679)) (lf 3375389)) (node (node (lf 2617548835) (lf 1117018059967332376) (lf 2617548835) (lf 2617548835)) (node (lf 13758931139) (lf 6125012661583527231496) (lf 13758931139) (lf 13758931139)) (node (lf 135805726957799) (lf 972878686393663536) (lf 135805726957799) (lf 135805726957799)) (lf 3178841))) (node (node (node (lf 1122313) (lf 10470121500) (lf 1122313) (lf 1122313)) (node (lf 130303739125901) (lf 136351925076026) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323533) (lf 8191048000041778364428) (lf 130306155323533) (lf 130306155323533)) (lf 958515)) (node (node (lf 1187981) (lf 918836583665713163) (lf 1187981) (lf 1187981)) (node (lf 101717107957927) (lf 1008906380545622070) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151126) (lf 7969903248337021779988) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17249018081)) (node (node (lf 8043618172539877081226) (lf 864785690750451736) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 864796144299327646) (lf 8412724223781565628506) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123710025179345) (lf 828759099465662500) (lf 123710025179345) (lf 123710025179345)) (lf 3309867)) (node (node (lf 1351717) (lf 8412535038512355262492) (lf 1351717) (lf 1351717)) (node (lf 12027736546106338197510) (lf 7010510420318724866056) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047274597) (lf 909834889216999492) (lf 7047274597) (lf 7047274597)) (lf 3440993)))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 1138821) (lf 1138821)) (node (lf 1035927981531652230) (lf 125355869110316) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15638143173) (lf 882806691161735176) (lf 15638143173) (lf 15638143173)) (node (lf 16040878283) (lf 8781650085962545086532) (lf 16040878283) (lf 16040878283))) (node (node (lf 95118293082253) (lf 1035922481624170540) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243499) (lf 15435874390) (lf 4228243499) (lf 4228243499)) (node (lf 14966989007) (lf 8191147079233580695564) (lf 14966989007) (lf 14966989007)) (lf 8523817079)) (node (node (lf 14161207443) (lf 112155958018059) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261814) (lf 1026922978078392378) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584816600607743361050) (lf 7305703369191469744150) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3178765)) (node (node (lf 6375596059) (lf 1008908577555300376) (lf 6375596059) (lf 6375596059)) (node (lf 12953526449) (lf 101166479269930) (lf 12953526449) (lf 12953526449)) (node (lf 15504007331) (lf 7305703377987562766374) (lf 15504007331) (lf 15504007331)) (lf 3522881))) (node (node (node (lf 872488965) (lf 3375485) (lf 872488965) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 918828887755554860) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175256455500754599946) (lf 6124985642184786214924) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1941733)) (node (node (lf 253963) (lf 14630838362) (lf 253963) (lf 253963)) (node (lf 1450033) (lf 15436071014) (lf 1450033) (lf 1450033)) (node (lf 14027432081) (lf 8191264172823892541452) (lf 14027432081) (lf 14027432081)) (lf 1693419988264583272)) (node (node (lf 84023517546408279848181766) (lf 126452897726550) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 855787295844155546) (lf 1026926276613275712) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1826911) (lf 6493992588950267789338) (lf 1826911) (lf 1826911)) (lf 3162391)) (node (node (lf 15101075615) (lf 125351037157400) (lf 15101075615) (lf 15101075615)) (node (lf 15235342531) (lf 8190984947447971807240) (lf 15235342531) (lf 15235342531)) (node (lf 1062975421309026468) (lf 8560262118987189125158) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3342667))) (node (node (node (lf 11074183301) (lf 100064618266648) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 123157516910646) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 7010438364923710062604) (lf 44535388872717) (lf 44535388872717)) (lf 7449976913)) (node (node (lf 1433759) (lf 837769595577647158) (lf 1433759) (lf 1433759)) (node (lf 1466419) (lf 8043699250522946633782) (lf 1466419) (lf 1466419)) (node (lf 14497235140) (lf 7305658332095684329492) (lf 14497235140) (lf 14497235140)) (lf 1007725)) (node (node (lf 87421711769747) (lf 123153758814219) (lf 87421711769747) (lf 87421711769747)) (node (lf 96111964126363120197550110) (lf 1035947767908483158) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1008928926708908190) (lf 6272640672762163413028) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3522845)) (node (node (lf 6644097059) (lf 774704906270769180) (lf 6644097059) (lf 6644097059)) (node (lf 15369609413) (lf 6272631650169745866760) (lf 15369609413) (lf 15369609413)) (node (lf 131407143526599) (lf 8191246178216592326704) (lf 131407143526599) (lf 131407143526599)) (lf 3391835))) (node (node (node (lf 79174032212100) (lf 837755301926486044) (lf 79174032212100) (lf 79174032212100)) (node (lf 103915728511117) (lf 119859653066816) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062963875027697804) (lf 828752500785184780) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1007715)) (node (node (lf 11879456905) (lf 981886982677020730) (lf 11879456905) (lf 11879456905)) (node (lf 135802102669479) (lf 1116992771602710582) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348761) (lf 828747003898052630) (lf 53332287348761) (lf 53332287348761)) (lf 3195139)) (node (node (lf 1279072873654468628) (lf 12885426200) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1581121) (lf 9150612001129799385178) (lf 1581121) (lf 1581121)) (node (lf 15101321425) (lf 7969786163542802956324) (lf 15101321425) (lf 15101321425)) (lf 3457325)) (node (node (lf 125905692565637) (lf 8043699236229295472668) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503777987) (lf 7969741112153366380552) (lf 15503777987) (lf 15503777987)) (node (lf 860263) (lf 999907981276201030) (lf 860263) (lf 860263)) (lf 3375461))))) (node (node (node (node (node (lf 155653) (lf 3359079) (lf 155653) (lf 155653)) (node (lf 1026915284114751620) (lf 8412697168098940895260) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15637995717) (lf 7305676339897124077576) (lf 15637995717) (lf 15637995717)) (node (lf 991337) (lf 1071967774337515594) (lf 991337) (lf 991337))) (node (node (lf 614411) (lf 1008892084880637963) (lf 614411) (lf 614411)) (node (lf 8707709976289488486564) (lf 12885934144) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465223) (lf 6494019602851450667020) (lf 5436465223) (lf 5436465223)) (lf 111830139851395718072385586)) (node (node (lf 1204243) (lf 1116994971498381370) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 8486367067296275890234) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691900407449987498008) (lf 7969732112650693017622) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3326211)) (node (node (lf 10537361549) (lf 15301640216) (lf 10537361549) (lf 10537361549)) (node (lf 106115691421881) (lf 9150612004428334268512) (lf 106115691421881) (lf 106115691421881)) (node (lf 1153045214564909264) (lf 936849888569327652) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3359035))) (node (node (node (lf 1204359) (lf 3424627) (lf 1204359) (lf 1204359)) (node (lf 3288653833) (lf 7084369473998944649260) (lf 3288653833) (lf 3288653833)) (node (lf 15638077577) (lf 1044936277747367944) (lf 15638077577) (lf 15638077577)) (node (lf 130857723248810) (lf 8781650092559614853200) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 112711552835717) (lf 12214951990) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702699) (lf 126458467762266) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 999900281742016524) (lf 14966972615) (lf 14966972615)) (lf 8523800663)) (node (node (lf 10182728842672787832836) (lf 1026932871938015243) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11585104751532957909018) (lf 8265060184905422045248) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 120410684874907) (lf 882806692101259286) (lf 120410684874907) (lf 120410684874907)) (lf 3326221)) (node (node (lf 1302679) (lf 981890277923356696) (lf 1302679) (lf 1302679)) (node (lf 1597507) (lf 122058139672670) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 882806693175001126) (lf 57731139018789) (lf 57731139018789)) (lf 3342661))) (node (node (node (lf 2483134469) (lf 3506557) (lf 2483134469) (lf 2483134469)) (node (lf 11745468587) (lf 1008900880974135340) (lf 11745468587) (lf 11745468587)) (node (lf 14698520779) (lf 7231790286609372577804) (lf 14698520779) (lf 14698520779)) (lf 15906480301)) (node (node (lf 1187979) (lf 15301640203) (lf 1187979) (lf 1187979)) (node (lf 401453) (lf 8486340043499488362550) (lf 401453) (lf 401453)) (node (lf 6107619411) (lf 6051207677487115059220) (lf 6107619411) (lf 6107619411)) (lf 141303956185273)) (node (node (lf 100066162565254) (lf 9329164374) (lf 100066162565254) (lf 100066162565254)) (node (lf 12685107357) (lf 112158642454604) (lf 12685107357) (lf 12685107357)) (node (lf 69825364451415) (lf 7674611231267590848538) (lf 69825364451415) (lf 69825364451415)) (lf 3326231)) (node (node (lf 105563720745104) (lf 1035947767908483096) (lf 105563720745104) (lf 105563720745104)) (node (lf 1459208065340948484) (lf 8781316786604770230280) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 57731273252903) (lf 999900283755282474) (lf 57731273252903) (lf 57731273252903)) (lf 3178833))) (node (node (node (lf 188423) (lf 126452897726488) (lf 188423) (lf 188423)) (node (lf 11068532859376786292748) (lf 105565599039546) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 100344827939109294114897932) (lf 6125012663782550487052) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7315726417)) (node (node (lf 1140957193) (lf 1008906381149601846) (lf 1140957193) (lf 1140957193)) (node (lf 12550824099) (lf 1026920777310191670) (lf 12550824099) (lf 12550824099)) (node (lf 48934106587207) (lf 7969786154746709934100) (lf 48934106587207) (lf 48934106587207)) (lf 1941693)) (node (node (lf 120409073885339) (lf 1117019160754192486) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691405471) (lf 1117015860944044118) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690051153) (lf 7674593222366639472676) (lf 53332690051153) (lf 53332690051153)) (lf 3408169)) (node (node (lf 15235063971) (lf 10469687324) (lf 15235063971) (lf 15235063971)) (node (lf 15369609413) (lf 7453223270889304653832) (lf 15369609413) (lf 15369609413)) (node (lf 9076870068535266394310) (lf 8560289146082511536176) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3162463)))) (node (node (node (node (lf 286731) (lf 3260783) (lf 286731) (lf 286731)) (node (lf 6912663591) (lf 100067101294636) (lf 6912663591) (lf 6912663591)) (node (lf 14027382921) (lf 7305703361494888349704) (lf 14027382921) (lf 14027382921)) (node (lf 16712016101) (lf 999917876880851032) (lf 16712016101) (lf 16712016101))) (node (node (lf 1663115) (lf 11543830572) (lf 1663115) (lf 1663115)) (node (lf 8707709976289488437388) (lf 125358016593996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989323) (lf 7453250294686092181516) (lf 6375989323) (lf 6375989323)) (lf 1859795)) (node (node (lf 3422773267) (lf 105558888153099) (lf 3422773267) (lf 3422773267)) (node (lf 9076653869361651826838) (lf 8412634134196832010298) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2040025) (lf 828753600967917590) (lf 2040025) (lf 2040025)) (lf 3547567)) (node (node (lf 12684861589) (lf 837769590141796376) (lf 12684861589) (lf 12684861589)) (node (lf 141300197744825) (lf 9150621013826612281444) (lf 141300197744825) (lf 141300197744825)) (node (lf 6778806307) (lf 1071957877390688292) (lf 6778806307) (lf 6778806307)) (lf 3162431))) (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 7046832165) (lf 864785692227010604) (lf 7046832165) (lf 7046832165)) (node (lf 1044949476048404616) (lf 8191246156226359771144) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 1941613)) (node (node (lf 7527046280383705464964) (lf 12885426187) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 126458870415456) (lf 11745452199) (lf 11745452199)) (node (lf 1712209) (lf 8191210129628363997196) (lf 1712209) (lf 1712209)) (lf 7986667575)) (node (node (lf 85771907383428) (lf 112158642372619) (lf 85771907383428) (lf 85771907383428)) (node (lf 105016045559963) (lf 1008911876090413120) (lf 105016045559963) (lf 105016045559963)) (node (lf 120410617757850) (lf 999900282413105174) (lf 120410617757850) (lf 120410617757850)) (lf 3260687)) (node (node (lf 12819095707) (lf 1008918473160097816) (lf 12819095707) (lf 12819095707)) (node (lf 6644359235) (lf 999913474338046032) (lf 6644359235) (lf 6644359235)) (node (lf 107598678076773038304034852) (lf 972878685722574886) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3260743))) (node (node (node (lf 9463472261) (lf 3408255) (lf 9463472261) (lf 9463472261)) (node (lf 11745452195) (lf 9150611975841031946284) (lf 11745452195) (lf 11745452195)) (node (lf 8043708269824413548682) (lf 7969660049559096819724) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8523735119)) (node (node (lf 1695889) (lf 15436177510) (lf 1695889) (lf 1695889)) (node (lf 106114751783085) (lf 8043645207327418089526) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728659) (lf 8191029990041315360788) (lf 1728659) (lf 1728659)) (lf 1153058410315186360)) (node (node (lf 48929945346057) (lf 119855828156506) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564735) (lf 8412724216084984234060) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424664121374) (lf 936849887898239002) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3277083)) (node (node (lf 123158188507280) (lf 1117015860944044056) (lf 123158188507280) (lf 123158188507280)) (node (lf 13758931139) (lf 828744803935240200) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798886) (lf 891813893100847152) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359063))) (node (node (node (lf 1237127) (lf 9329164312) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 123157785346106) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 7010456379322219577356) (lf 112713566560397) (lf 112713566560397)) (lf 1657384043480219696)) (node (node (lf 5435957257) (lf 1035927979182309430) (lf 5435957257) (lf 5435957257)) (node (lf 34638307581975) (lf 8412697182392592056374) (lf 34638307581975) (lf 34638307581975)) (node (lf 47834326425623) (lf 999900282278887444) (lf 47834326425623) (lf 47834326425623)) (lf 14093884496544902529086)) (node (node (lf 6862900449933387776138) (lf 10469212184) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911309471) (lf 1117019159478976598) (lf 105015911309471) (lf 105015911309471)) (node (lf 1585320401457348696) (lf 7010528450110397169700) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195179)) (node (node (lf 12013887651) (lf 126454307012636) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 6272640657369000624136) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 999903583229689918) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342687)))) (node (node (node (node (lf 548899) (lf 3375473) (lf 548899) (lf 548899)) (node (lf 819750800901554310) (lf 11543429164) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14564335813) (lf 8560081958509419560968) (lf 14564335813) (lf 14564335813)) (node (lf 16040960171) (lf 1071978769453793374) (lf 16040960171) (lf 16040960171))) (node (node (lf 80999653353768227677749252) (lf 94567328825388) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 14630469718) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 828759097855049740) (lf 7449862223) (lf 7449862223)) (lf 991349)) (node (node (lf 14161191059) (lf 1035933476740448320) (lf 14161191059) (lf 14161191059)) (node (lf 136352328261814) (lf 981886981804605498) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608357357961290) (lf 6494019608349008805910) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3227913)) (node (node (lf 1302559) (lf 100064014286872) (lf 1302559) (lf 1302559)) (node (lf 106115557171377) (lf 747674511809495052) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369789603) (lf 828755801064947750) (lf 15369789603) (lf 15369789603)) (lf 3408193))) (node (node (node (lf 1597603) (lf 3539321) (lf 1597603) (lf 1597603)) (node (lf 1333122666856742920) (lf 8486367059599694495788) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 1663051) (lf 5534689831825006821388) (lf 1663051) (lf 1663051)) (lf 7315693645)) (node (node (lf 253969) (lf 1106006) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 136354743648356) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573325) (lf 8191246158425383026700) (lf 123709085573325) (lf 123709085573325)) (lf 136356019617974)) (node (node (lf 47832447000599) (lf 123151745466379) (lf 47832447000599) (lf 47832447000599)) (node (lf 102816351084699) (lf 8486484164185122619456) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321741) (lf 8191327228716233981974) (lf 6510321741) (lf 6510321741)) (lf 3195157)) (node (node (lf 14966841503) (lf 112158642372632) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 6272523563778688778248) (lf 15235326147) (lf 15235326147)) (node (lf 130307497435301) (lf 7969885243834116915238) (lf 130307497435301) (lf 130307497435301)) (lf 3195211))) (node (node (node (lf 10000375941) (lf 3539327) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 112162400469046) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 6051207673089068548108) (lf 44535388921869) (lf 44535388921869)) (lf 16040911023)) (node (node (lf 1302663) (lf 1106046) (lf 1302663) (lf 1302663)) (node (lf 97318457409680) (lf 9150449851752004452406) (lf 97318457409680) (lf 97318457409680)) (node (lf 14564352149) (lf 6494001592850987663380) (lf 14564352149) (lf 14564352149)) (lf 1040507)) (node (node (lf 85231410240267290920763402) (lf 1035951068658057312) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956063) (lf 9150611993433217990732) (lf 69823350956063) (lf 69823350956063)) (node (lf 123160269373646) (lf 7674755346455666966554) (lf 123160269373646) (lf 123160269373646)) (lf 3391773)) (node (node (lf 2885984291) (lf 125352782102552) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311491) (lf 6493947543058389352456) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777095) (lf 999900284157935664) (lf 131407277777095) (lf 131407277777095)) (lf 3277145))) (node (node (node (lf 1677795333) (lf 819740897712504843) (lf 1677795333) (lf 1677795333)) (node (lf 103915728511141) (lf 12483280954) (lf 103915728511141) (lf 103915728511141)) (node (lf 130305886822541) (lf 8781343810401557757964) (lf 130305886822541) (lf 130305886822541)) (lf 1007735)) (node (node (lf 11879456909) (lf 918836587893719098) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091751) (lf 1026920779055136822) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038389123694614) (lf 8191327227616722354196) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 17249018049)) (node (node (lf 1286173) (lf 94566456066072) (lf 1286173) (lf 1286173)) (node (lf 864796144299262110) (lf 8486511200076538052698) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 141302345490649) (lf 7010555471708161441828) (lf 141302345490649) (lf 141302345490649)) (lf 3375405)) (node (node (lf 6778298403) (lf 9150404801462079504412) (lf 6778298403) (lf 6778298403)) (node (lf 12027736550504854511622) (lf 7305658325498614562824) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 66527500755045) (lf 936856486981271620) (lf 66527500755045) (lf 66527500755045)) (lf 3473761)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 126455380754476) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564237449) (lf 891813890416492552) (lf 14564237449) (lf 14564237449)) (node (lf 16040878251) (lf 8191291226307494019142) (lf 16040878251) (lf 16040878251))) (node (node (lf 112710479126669) (lf 1116987274916986924) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468971) (lf 16643981398) (lf 7449468971) (lf 7449468971)) (node (lf 16040730831) (lf 882806691430170636) (lf 16040730831) (lf 16040730831)) (lf 8121147495)) (node (node (lf 12013756563) (lf 981896874993221643) (lf 12013756563) (lf 12013756563)) (node (lf 16644571321) (lf 1035930177333149754) (lf 16644571321) (lf 16644571321)) (node (lf 104576584825607806998102042) (lf 7969786155846221561878) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3195149)) (node (node (lf 4228112407) (lf 1035930175722176536) (lf 4228112407) (lf 4228112407)) (node (lf 141300197695665) (lf 101166881923120) (lf 141300197695665) (lf 141300197695665)) (node (lf 1859779) (lf 7674638259462424887334) (lf 1859779) (lf 1859779)) (lf 3547567))) (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (node (lf 10994466657705893576714) (lf 8412634126500250615852) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 120410416455883) (lf 6272559594774731063308) (lf 120410416455883) (lf 120410416455883)) (lf 1941709)) (node (node (lf 385035) (lf 14630469643) (lf 385035) (lf 385035)) (node (lf 3288719405) (lf 16644030584) (lf 3288719405) (lf 3288719405)) (node (lf 123709085556881) (lf 8560199054298754662412) (lf 123709085556881) (lf 123709085556881)) (lf 1693419988264583256)) (node (node (lf 84023517546408279781031942) (lf 126453166162006) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 846779546229620890) (lf 1035933475868033088) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332690034775) (lf 828752501724708890) (lf 53332690034775) (lf 53332690034775)) (lf 3211543)) (node (node (lf 12953297041) (lf 126450683002904) (lf 12953297041) (lf 12953297041)) (node (lf 14161633475) (lf 6051198663690790535176) (lf 14161633475) (lf 14161633475)) (node (lf 1062977070777794724) (lf 8560289140584953397286) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3375437))) (node (node (node (lf 13221666949) (lf 112159246352408) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964941) (lf 125356540198966) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132458639373) (lf 7453160222693544607756) (lf 51132458639373) (lf 51132458639373)) (lf 7449976881)) (node (node (lf 1695903) (lf 864791193073483830) (lf 1695903) (lf 1695903)) (node (lf 3959873587) (lf 8265060179407863906358) (lf 3959873587) (lf 3959873587)) (node (lf 14497235092) (lf 7674593213570546450452) (lf 14497235092) (lf 14497235092)) (lf 893021)) (node (node (lf 102815008792731) (lf 123154631475296) (lf 102815008792731) (lf 102815008792731)) (node (lf 96114251527134608856825886) (lf 1117012562409111638) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123160269275294) (lf 6494001601647080685604) (lf 123160269275294) (lf 123160269275294)) (lf 3211559)) (node (node (lf 3422904355) (lf 100066027552796) (lf 3422904355) (lf 3422904355)) (node (lf 13758931077) (lf 6493992579054663139336) (lf 13758931077) (lf 13758931077)) (node (lf 131407143526567) (lf 8781541988576371720240) (lf 131407143526567) (lf 131407143526567)) (lf 3440987))) (node (node (node (lf 1138699) (lf 864776894657298443) (lf 1138699) (lf 1138699)) (node (lf 130304007577741) (lf 123158187999296) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062962225558880396) (lf 7453223273088327909388) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1007667)) (node (node (lf 14026940553) (lf 1008908580441292858) (lf 14026940553) (lf 14026940553)) (node (lf 135802102669463) (lf 7527136375461634375738) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426882073) (lf 6125057705276382412822) (lf 66526426882073) (lf 66526426882073)) (lf 3219847)) (node (node (lf 1279072873654468620) (lf 13690830872) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 175926223028272) (lf 1026940570264436826) (lf 175926223028272) (lf 175926223028272)) (node (lf 17248821471) (lf 8191147092427720228900) (lf 17248821471) (lf 17248821471)) (lf 3522861)) (node (node (lf 94569074278532) (lf 8265060165114212745244) (lf 94569074278532) (lf 94569074278532)) (node (lf 15503843527) (lf 8191102041038283653128) (lf 15503843527) (lf 15503843527)) (node (lf 8121032807) (lf 1044943977549987910) (lf 8121032807) (lf 8121032807)) (lf 3391845))))) (node (node (node (node (node (lf 548869) (lf 3408231) (lf 548869) (lf 548869)) (node (lf 125355869642884) (lf 9150566931048665137180) (lf 125355869642884) (lf 125355869642884)) (node (lf 13356277897) (lf 7453250292487068925960) (lf 13356277897) (lf 13356277897)) (node (lf 136904835916005) (lf 972891881070067792) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1155211) (lf 1026906483658555403) (lf 1155211) (lf 1155211)) (node (lf 8707655931444491223180) (lf 13690912844) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6376005711) (lf 828755799320117260) (lf 6376005711) (lf 6376005711)) (lf 2023651)) (node (node (lf 1543675923) (lf 102263037575179) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 9150449853951027707962) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549304248956297240) (lf 8191093041535610290198) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 3350935)) (node (node (lf 12684861595) (lf 15435874328) (lf 12684861595) (lf 12684861595)) (node (lf 12953575613) (lf 1026943868799320160) (lf 12953575613) (lf 12953575613)) (node (lf 1859683) (lf 972878685588357156) (lf 1859683) (lf 1859683)) (lf 3391803))) (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 7046832167) (lf 819749698637578284) (lf 7046832167) (lf 7046832167)) (node (lf 15638143113) (lf 1071957875511640072) (lf 15638143113) (lf 15638143113)) (node (lf 130857723052202) (lf 8560289168072744091736) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 112711552966797) (lf 12482723851) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702695) (lf 136354072559706) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 1044936278015803404) (lf 16040714439) (lf 16040714439)) (lf 8523800631)) (node (node (lf 10182728842672787832836) (lf 1026932874555457612) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11585104751532957843482) (lf 8412634137495366893632) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 122060489244874) (lf 891813891356016662) (lf 122060489244874) (lf 122060489244874)) (lf 3162383)) (node (node (lf 1564831) (lf 1008911876090232856) (lf 1564831) (lf 1564831)) (node (lf 4765294659) (lf 999903578733396030) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280644) (lf 891813892429758502) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162439))) (node (node (node (lf 4630618117) (lf 3539325) (lf 4630618117) (lf 4630618117)) (node (lf 102815948431523) (lf 8265123224305089069100) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198019) (lf 7305577262904345001996) (lf 13893198019) (lf 13893198019)) (lf 1957999)) (node (node (lf 1187975) (lf 15301959780) (lf 1187975) (lf 1187975)) (node (lf 4362477613) (lf 9150422830154240180278) (lf 4362477613) (lf 4362477613)) (node (lf 5839151123) (lf 6124994653782087483412) (lf 5839151123) (lf 5839151123)) (lf 141303956054201)) (node (node (lf 819742003734659206) (lf 1008926169741606923) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559213) (lf 8265123241897275113548) (lf 12953559213) (lf 12953559213)) (node (lf 69825364451407) (lf 828759098794573850) (lf 69825364451407) (lf 69825364451407)) (lf 3162395)) (node (node (lf 123155906789520) (lf 1117012562409111576) (lf 123155906789520) (lf 123155906789520)) (node (lf 11953940561512599404548) (lf 6051207670890045292552) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 56631493189671) (lf 1044936280029069354) (lf 56631493189671) (lf 56631493189671)) (lf 3211601))) (node (node (node (lf 319495) (lf 126453166161944) (lf 319495) (lf 319495)) (node (lf 11068532857727317475340) (lf 112162668904506) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912724082885) (lf 6272586616372495335436) (lf 114912724082885) (lf 114912724082885)) (lf 7047094321)) (node (node (lf 3288473613) (lf 1008906378532012043) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 1116992771199778870) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721031) (lf 8191147083631627206676) (lf 52232775721031) (lf 52232775721031)) (lf 17181802684)) (node (node (lf 120407194820755) (lf 126452897923174) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691372719) (lf 123153758814294) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690018385) (lf 7969741127546529169444) (lf 53332690018385) (lf 53332690018385)) (lf 3457321)) (node (node (lf 11476983971) (lf 119857237147676) (lf 11476983971) (lf 11476983971)) (node (lf 13758931077) (lf 7969732104954111623176) (lf 13758931077) (lf 13758931077)) (node (lf 9076870068535266394278) (lf 8781650074967428808752) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211615)))) (node (node (node (node (lf 548875) (lf 3285391) (lf 548875) (lf 548875)) (node (lf 88859811120685952352403462) (lf 102266124582956) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15638143175) (lf 7453277314084833198088) (lf 15638143175) (lf 15638143175)) (node (lf 136355080093924) (lf 1044953873154637912) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1155085) (lf 11543085067) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 126457528238156) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 7969759128750899150860) (lf 7449731147) (lf 7449731147)) (lf 1859763)) (node (node (lf 10134659219) (lf 981890277923356683) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 1008908577555529786) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711950553) (lf 7969741119849947774998) (lf 16711950553) (lf 16711950553)) (lf 3383707)) (node (node (lf 12684861581) (lf 864791188308672536) (lf 12684861581) (lf 12684861581)) (node (lf 12953575601) (lf 1117018060370149476) (lf 12953575601) (lf 12953575601)) (node (lf 15504023779) (lf 8191291207615796346916) (lf 15504023779) (lf 15504023779)) (lf 3309887))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 7046733833) (lf 8043645201829859950636) (lf 7046733833) (lf 7046733833)) (node (lf 1044953874094915720) (lf 8191327221019652587528) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 893029)) (node (node (lf 7527046286980976582794) (lf 12886040640) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819226795) (lf 136354475212896) (lf 12819226795) (lf 12819226795)) (node (lf 6510223437) (lf 7453367388276404027404) (lf 6510223437) (lf 6510223437)) (lf 16712130791)) (node (node (lf 1237015) (lf 119855827861590) (lf 1237015) (lf 1237015)) (node (lf 103916399648923) (lf 105561572687936) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510321755) (lf 7305766419586253045782) (lf 6510321755) (lf 6510321755)) (lf 3293455)) (node (node (lf 14966579355) (lf 1026932871938015256) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 5460866824533992112136) (lf 13356277955) (lf 13356277955)) (node (lf 128108474425509) (lf 999900283486847014) (lf 128108474425509) (lf 128108474425509)) (lf 3293511))) (node (node (node (lf 10000343173) (lf 3441023) (lf 10000343173) (lf 10000343173)) (node (lf 12550791339) (lf 1026915281496997932) (lf 12550791339) (lf 12550791339)) (node (lf 1679437) (lf 8191020978444014092300) (lf 1679437) (lf 1679437)) (lf 8523735087)) (node (node (lf 1302667) (lf 16644104312) (lf 1302667) (lf 1302667)) (node (lf 106114751766673) (lf 8265006136212335362102) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569923) (lf 6125057704176870785044) (lf 14698569923) (lf 14698569923)) (lf 1153058410315055288)) (node (node (lf 48929945329673) (lf 119855223881739) (lf 48929945329673) (lf 48929945329673)) (node (lf 35738356244535) (lf 9150593979034708475980) (lf 35738356244535) (lf 35738356244535)) (node (lf 105785658228184424395685918) (lf 999900282681540634) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3293467)) (node (node (lf 123158188490896) (lf 123153758814232) (lf 123158188490896) (lf 123158188490896)) (node (lf 1614019) (lf 8191029983444245594120) (lf 1614019) (lf 1614019)) (node (lf 131407277777123) (lf 909828291610361904) (lf 131407277777123) (lf 131407277777123)) (lf 3424599))) (node (node (node (lf 1368199) (lf 10470088732) (lf 1368199) (lf 1368199)) (node (lf 130304007577771) (lf 125356808634426) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886871693) (lf 7305604284502109274124) (lf 130305886871693) (lf 130305886871693)) (lf 974965)) (node (node (lf 5436219409) (lf 1116992772475125814) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503578662) (lf 8412724203990356328502) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232641372183) (lf 8191246162823429537812) (lf 52232641372183) (lf 52232641372183)) (lf 14093884496544902398014)) (node (node (lf 8043492070650799079562) (lf 85770362912792) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 7084410014100092207262) (lf 126452293746774) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1585320401457348688) (lf 7453250307880231714852) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3244331)) (node (node (lf 15235113123) (lf 136349911810076) (lf 15235113123) (lf 15235113123)) (node (lf 56630687883331) (lf 6494001586253917896712) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870067985174806694) (lf 1071961177267748926) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375457)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408241) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 119858310889516) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638077637) (lf 8781442887394336833544) (lf 15638077637) (lf 15638077637)) (node (lf 15906660555) (lf 1071984267011932264) (lf 15906660555) (lf 15906660555))) (node (node (lf 81000833945388945089052676) (lf 1026915279751708683) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 15033172054) (lf 7449485359) (lf 7449485359)) (node (lf 14027448523) (lf 7453277316283856453644) (lf 14027448523) (lf 14027448523)) (lf 958565)) (node (node (lf 10403111059) (lf 105561572507659) (lf 10403111059) (lf 10403111059)) (node (lf 136352328261814) (lf 8412724206189379584058) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608357357961242) (lf 8191120063133374562326) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3260681)) (node (node (lf 2080595991) (lf 864793387331960856) (lf 2080595991) (lf 2080595991)) (node (lf 12953559225) (lf 101165137092630) (lf 12953559225) (lf 12953559225)) (node (lf 1892579) (lf 7453250308979743342630) (lf 1892579) (lf 1892579)) (lf 3440961))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1333122667527831560) (lf 9150449846254446313516) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 99739700883462732043010058) (lf 5682263784414951669772) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7315693613)) (node (node (lf 647185) (lf 704523) (lf 647185) (lf 647185)) (node (lf 16040583343) (lf 15301853284) (lf 16040583343) (lf 16040583343)) (node (lf 15101206735) (lf 8781541968785162420236) (lf 15101206735) (lf 15101206735)) (lf 2039929)) (node (node (lf 84022336846697872777953286) (lf 123154631229526) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 855787295844221098) (lf 8412724209487914467392) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6510321693) (lf 8781650060673777647638) (lf 6510321693) (lf 6510321693)) (lf 3227925)) (node (node (lf 12953313437) (lf 119852807929880) (lf 12953313437) (lf 12953313437)) (node (lf 13624729795) (lf 6493884492663606050824) (lf 13624729795) (lf 13624729795)) (node (lf 1062977070778040516) (lf 8191246172719034187814) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3244363))) (node (node (node (lf 11074117765) (lf 1105944) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 12214517814) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 6272568601973985820684) (lf 42336231399437) (lf 42336231399437)) (lf 131407076245678)) (node (node (lf 1433735) (lf 1032203) (lf 1433735) (lf 1433735)) (node (lf 105564995960976) (lf 864791192469504054) (lf 105564995960976) (lf 105564995960976)) (node (lf 14161584277) (lf 828753600833699860) (lf 14161584277) (lf 14161584277)) (lf 1007707)) (node (node (lf 85232590831888008332066826) (lf 1035951068926492768) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576148527) (lf 1026932873683042380) (lf 34638576148527) (lf 34638576148527)) (node (lf 1008928926708908190) (lf 8560226083593100328986) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3473693)) (node (node (lf 2886000675) (lf 94568469331996) (lf 2886000675) (lf 2886000675)) (node (lf 15369543875) (lf 7305604282303086018568) (lf 15369543875) (lf 15369543875)) (node (lf 131407277777063) (lf 1044936280431722544) (lf 131407277777063) (lf 131407277777063)) (lf 3342681))) (node (node (node (lf 1677860873) (lf 819740903416971292) (lf 1677860873) (lf 1677860873)) (node (lf 97318390243469) (lf 112163071557696) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062963875027697860) (lf 6272631652368769122316) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 974947)) (node (node (lf 14026940557) (lf 102260353220619) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091735) (lf 9150620988537844842550) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 8781650059574266019860) (lf 1777753) (lf 1777753)) (lf 17248821441)) (node (node (lf 15944730714125) (lf 12214255640) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144030826654) (lf 9150593986731289870426) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101321433) (lf 7305703376888051138596) (lf 15101321433) (lf 15101321433)) (lf 3391789)) (node (node (lf 6778363941) (lf 8412553052910864777244) (lf 6778363941) (lf 6778363941)) (node (lf 98531217821735768159698950) (lf 7453232278088559411208) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274597) (lf 909835988728627270) (lf 7047274597) (lf 7047274597)) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3539313) (lf 1335429) (lf 1335429)) (node (lf 3288653861) (lf 136350985551916) (lf 3288653861) (lf 3288653861)) (node (lf 15637979273) (lf 936849886690279432) (lf 15637979273) (lf 15637979273)) (node (lf 16040681643) (lf 8191327255104513048646) (lf 16040681643) (lf 16040681643))) (node (node (lf 112711552868493) (lf 94566456066059) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243495) (lf 1032278) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 891813890684928012) (lf 13893198023) (lf 13893198023)) (lf 8121147479)) (node (node (lf 14161240211) (lf 981896878281670732) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 1116994970625966138) (lf 1531963) (lf 1531963)) (node (lf 122610245066955) (lf 8191147084731138834454) (lf 122610245066955) (lf 122610245066955)) (lf 3244301)) (node (node (lf 6375596055) (lf 102263037575192) (lf 6375596055) (lf 6375596055)) (node (lf 17248559289) (lf 936845487368699952) (lf 17248559289) (lf 17248559289)) (node (lf 1859747) (lf 7969786164642314584102) (lf 1859747) (lf 1859747)) (lf 3178821))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 10994520702001000833034) (lf 9150503889449974857772) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 13893214411) (lf 6493920523659648335884) (lf 13893214411) (lf 13893214411)) (lf 1941677)) (node (node (lf 647199) (lf 14630871130) (lf 647199) (lf 647199)) (node (lf 4362477615) (lf 837769592020877366) (lf 4362477615) (lf 4362477615)) (node (lf 15101206673) (lf 8781559983183671934988) (lf 15101206673) (lf 15101206673)) (lf 1693419988130267224)) (node (node (lf 819742003734659206) (lf 136348502523990) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 855786745484361882) (lf 1116998269160849472) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825498701915) (lf 828753601236353050) (lf 69825498701915) (lf 69825498701915)) (lf 3227927)) (node (node (lf 15100780689) (lf 136347495612440) (lf 15100780689) (lf 15100780689)) (node (lf 15235375299) (lf 6124985639985762959368) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 8781695105466144456742) (lf 1892455) (lf 1892455)) (lf 3391821))) (node (node (node (lf 13221798021) (lf 9060401176) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 126456051843126) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947140) (lf 8191029985643268849676) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7449944145)) (node (node (lf 1695919) (lf 918834388870463542) (lf 1695919) (lf 1695919)) (node (lf 12550856883) (lf 8412634131997808754742) (lf 12550856883) (lf 12550856883)) (node (lf 118761350267028) (lf 8191102047635353419796) (lf 118761350267028) (lf 118761350267028)) (lf 1711434936395595868)) (node (node (lf 120407194837147) (lf 1035953267949748324) (lf 120407194837147) (lf 120407194837147)) (node (lf 96114251522628260181950494) (lf 119855223881814) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122610177917086) (lf 828753601907441700) (lf 122610177917086) (lf 122610177917086)) (lf 3227943)) (node (node (lf 11208532131) (lf 102265050841116) (lf 11208532131) (lf 11208532131)) (node (lf 1876165) (lf 828752500516749320) (lf 1876165) (lf 1876165)) (node (lf 135805726941383) (lf 8191291214212866113584) (lf 135805726941383) (lf 135805726941383)) (lf 3473755))) (node (node (node (lf 106507) (lf 918820090991050763) (lf 106507) (lf 106507)) (node (lf 103915460010125) (lf 125357211287616) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062963875027648652) (lf 7969732107153134878732) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 811091)) (node (node (lf 1450129) (lf 1026922976333217803) (lf 1450129) (lf 1450129)) (node (lf 105015642841255) (lf 864793388808405050) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769369) (lf 6272631657866327261206) (lf 66526963769369) (lf 66526963769369)) (lf 3260675)) (node (node (lf 10478164980977407000588) (lf 704536) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 21475369022) (lf 1035947769519194202) (lf 21475369022) (lf 21475369022)) (node (lf 15101272273) (lf 8560081973902582349860) (lf 15101272273) (lf 15101272273)) (lf 3359031)) (node (node (lf 125355869642914) (lf 8412634117704157593628) (lf 125355869642914) (lf 125355869642914)) (node (lf 1035941177349128326) (lf 8560036922513145774088) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121032805) (lf 1071965575314260038) (lf 8121032805) (lf 8121032805)) (lf 3424613))))))
set_option maxRecDepth 524288 in
private def p32091 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x902396c0511d15030e39680c29dbf01340358ede9f2701447344f91820612640704f8f82063dae24d80e09dff3bfc04c413f827e0074765473f85560b5a395c0630186018c39588270e7e3dac09b4f8d81063c2a7c5c7b90e213e2603180850e0e3dc27c3c7490f511ca606187b50e513e161d5843a9f071ea43dac8390f693e0604582a501c13bb60618eed02713dfe07a8f7d80de0a9c0704f77833202047bb4f7b819a037c16a4f798952157a7bbc10b05da3c2a7bac03b01313dce06682d69ee3120c03183ab07e51cc639880c29edf03247b6c0db05a93dae17582149ed31c543e447278e4e030a3d3c7a7106e1e7c1e24823907e208c3424f6780c6010403c4f6581b60b5a7b1c25505a11d2e777874a8ee71fac3b94f61821e3d7a0a1c06d02853d7e03681b302813d460cc80811ea13d5e036810f1ead1e8e41387a29ebb080c7adc1e105113d660368f57834a05023d8c7910f613d5641387a307953d4e0c58e889ea30d6c0aa878f0fd61d3a77fceff01853d3e02b82711e9b07840fe47358e52030a380c32101861c040aa41258e6a0492774c1df1dd13d2e38a871e84770c8411d4f498a5e131429e85169e8f14f45c34ed580de3b527a2c1ad05520dd2799c0db1e653d0e041823a9e833c6c79fc2330ece20c278dc6951e353cf616183829e7703fc1cd8f289e730d441be4f3787be16da79ac285051603d47944787907e1e1a3b8c80f0ee13cce06482d69e6301ac0278eca9e4f03d47934f2f8d920c72796c0ff05ad3cae3e587910e491c8e3b987eb0e453ca615382d69e0b021c07a82771e091e5e41687969e4f09dc16a4f25854e0852791c6bb1e431b7c415883f10793c7e1f285ba8ecf20743b3407b8192035403d4f1d80da043c0a14ed5854e3b523f9c7f30ad93c6e34d86ba9e3321343edc83f0fb53c5e165837c905b20bc416472f8e5e030a377c6a50a821bba78ac5f51c953c4e16e835906493b660798ed89093212c4248ebc8e6b1cd441c87129e2312740704efd81e23bf2787c05309c11db611e86fd81861bf43b6476b906e1daa786c1d70b92083a3afc8270ebd1c564138714828b01b40a24f0b80ca030c776813c8f0b212c3c24f09820215fc0e6471d90721c72783c70f0ddd1fee71e87fa9e0b015c0544f038eba3c0641c876c9dff1c9c41b871a9dfb021c02680a89df7013402781928e0f1ec406187070e613be639580c29def030c1f9872b0f57209c3d547638ec61fac3d74ef583160712779c3ab09de0fda03dc04f00f53bc6046849701c13bae77580c29ddf209c39f4eed8e7e209c3954eeb8e5a39ec09b4ed9810e062c76c473b906e1cea76dc0c31db61c42774c2b300de0bd410a4ee7901e1d32772c41f084e136a771c197026d1d2641c87488f7320dc3d347018e921bf641c87288013055c3a4874d0dfa1c0439487b90186002421b4ee1871e0dd20b8c08902e13b7e078807a8ec3043c09f47418e82203c3b04edd90721cd2381c7030ec5081e3b180c30e061cba0ffc1ff003e081a0b9c089022e05ca76dc8370e4d3b6602a80a89daf01bc1598ed583be0852769c06f0566077c10b481b90a219ac385c70b10353b4671f86b89d9f008401a81fc9d9b1bb4387c8490e1e20ee41d86de9d9703e403d4ec987be136a763c4ad08ed3906044817286e71a6c720437186e6036c1b8478381ba0dd2386c70d0f053b160f481eb0d25343e1068d0e9d871434760c60b0d953afe29b856c813b027423f4ebd8d363aa275dc4c91d730f6426d4709905a1c243cb837c9d6f132426e4eab8dbe15bc755883c9d6b1ac437a83110d9d3ace73a80369d63078402b82009d5f1a9c37747938f261dfe425877e9d5b037c2ae4eab907e1fc2754c6d50ddd1af634a86bc9d4f04d41784825904a1a123ecc7d910961d4a752c7e10ff21e22751c84b0fb13a86384878105e11f3642587cc9d3f1ab427d8e9d826a13ca74dc64107ca11da74cc50b0de61b2a74bc63d088a11da74ac6d50dd619a4424884b10293a4e35c8e918ad61fce416882f0fe53a3e0f181e106793a362528e6e9d1701ac07d807a9cbf0edc72f4e89821e04b2743c6f30da53a16096803104053a0e1a1833c9d0312940d985568f1b20dc3c64e7f868e1b9a002c0cd01ba071a000c007000a000424284eb07e204e473ec7ad1cf7203c3a04e7981a6036401b4e778dbe1ffc41788409ceb078c0f286929ce701c436586af07fd39c607c81a5038933be25480e0999b33d466684eb19dd39be0d485569cdb1abc3684e6b81f206940e34e6981f21f96035807a839f20dc3f241c9839e03240e44e678a1e1b4a732c0ff1cc70e6c16b4e618556195a72fc08d093e11322c1c5830dcd396e37b86e68ab302341d88e5a8aab156406e85549cbb06a42bd849b0ab5396e23384970899396636f837d107a20fc3ca4e578d4213fc35e4e558c8a394e1a586e69ca30d243734e4f8a2a1b7c3ec884b107539360f382529c971a5435d85a91c9320ac3fec83f0ff9391e36f877b103a210a722c6450dcd390e25b84bf01c1390635d86ed1c7f20a471ec84b109138ee08f816e9c731a5435086bc9c6f132c26680369c6b18cc163866c9c671b6416e834f064538c60f382ad043938be29786d70a7a131428a445f8c6214d422f4e2d858e18cc1304e2b841a08ca35cc6950d71) (ReplayFast.packedGroup 6 0x3b22837c34d06fd41b61258624a0d71f8428d506986821b9a833cf210d71419612583368fbf1f043ef50639e421af2830c08100fe05f282fcf490fba20b435e432b85ba0d64195505d810e03cc070505b803a07f282cc05901550d7e190835ea0af016c10150558e3a1ea2829c1a902023daa828c06509de20bc73e813ca09f165c311504d809a02aa825c1ab022e05b2824c64508f914862908e3aa08f06741768136a08b106c26e50438222068c0c1816c8e470a640eb8722a08303a4023845b01313fde31d8ff6a07f05b40b8811f0a4d40f607f8cf31de940ee0d2838f039940e60d881409f7f167c7df50378a22155a81ac49b0ab940ce0198113022a0ffc2edc5db0bbe1a4a818c5110abd34c6264852c99e73b6413e902c9997332c0a4814f1a61332e665814d19e53d967b281c48e03143c18e43bb87760ee4349427b9db2062c13e827a8dfb020c14d87008b07020c14d83210df909ee13d8583205a0722817c2a90712409a815d02b205b0e841cc86e6a057063c2c182d705b2037c05384c09fa309f47e850299cd2069400e8140a04f040c16b50258af60732811c03102590e561ca86e6a04300ec22d8079203f3d2c04b501d8366051a80dc63d0c5140662c885b6a0170dd41bb83452015405e2978704a02b0aac16a4f9580da3e52809c0db038940461c7900f85523cb2806c32103320552805c2df067940261c4900785520b5a1b2c36501c1401615481b51f1d33be0da8ceea007195c800c5970c513ffe1d383f09ffb18fc1454fc3836201b47e14ffb89523f8a7fcc4a507fd33be15b8cee9fef16443144ff58b2e17aa7f9c45b012d3fc62ea83fe9fdf1d0410746ff827239ec37f4fed8a5a157a140c0cb01920dd213fc28104fe1b9a1c6c38d06393fae1c686e69f9718f47e54fe98f42113c1e34fe78f420f227f2c4ef02793a3e74781fc9fc70adc32b474b82721d2c0ab4fe1875e0ffa7efc31f06dd3f762df83fe9fb739d41024fd980a21f927ebc5c51fab0e9c1f94fd38b0607327e8c47301593f3e31f82849f9b129c0704287834e0712141c2870dca0a0a7e5c1fd03ca18a27e4c62f0f7d3f1e15b83749f6b18f43734f91806208127c4c12500f13e160d881449eef18fc1444723812a1c8c11e4f758e3e1cdc09343b58f360dfa1d9c3b507661a4a789c057050211d40564f0d83361c9a783c2b706ed3bfe02787e49de721043fb856a9d5f043c03d81409d0b1f0c420484b821e0502186c05503163ed2182c3050d160c323b1c76307e51cae037872a80130214004484780fe3bfa422c6d51e0d210e2458f888477020c11d483f81da12c241ec0851f0920e614f8f76906f01a4786482f891a3bca1b9c6d506e5209e02d8e84904b01c47c8481d80fe3dd2409c6d91e25204602d81fc901f1b54757407980c601e228ec6d70a39146636b85188a2b1b5c28a45ab8d2e16aa0aac08102a9026603f8098847b020c11e41578102055a0acc08102b10fce03483f2812b01fc04a4439810a10e21f8c06907e10fde03483f687eb01a41fa420f80ce083a09ec065027904e603281388277019409d413780ca04da21bc085086d025e03f809688bf12bc22f42418106090221dc08508751aee34a86ba8dd71b5437543238db20c8a28dc6d70a35145e36b851686571b6419543298db20ca2193c6d9064d0c9636c83248d7f1a5435f46ed8daa1bb2378c6d50de108fe041823e8b5b1a5c2d645a78d2e169a2d4c6970b51202641788248fff20bc40447cf905e1f3a3c0c82f0f011fe641787fe8f7f20fc41e47b3907e1efa3bbc83f0eed1d5641f87548e6f209c39b4727906e1c9a3cec8370f651e6e3ce879a8f171e743c5477d8f3a1df23b4c79d0ed11d6e3ce875a8fef1fe43fb47e18ff21f823e8c7f90fa11f0e3fc87c28eb31fe43ac480b903a202a3e0c81d0f81200640e88008d0b212c3424805909620123c8c79110251fb63c887ec8faf1e443eb47cb8f221f2a3d2c7910f491fae3f588108fd3203c3f447d5901e1f5237dc8390df51e8641c87a08dbf211c36f4841908a1b7a41ec83d0dbd208642186de8e0b210436f468590421a1200bc705002d1bfe37f80168df71bec00b4fc58642066414d835a9dc7042c0328ee29e4b01bc7924f498dae3d22377c6d50ddd3b0e3578ec2889b023422640b1810e02c2056c087015908560378214843b01bc10e421980de086210bc06f042d086e037821a84a7022c1294e4d811639320a3c06d028d02ae04380aa8153021c05440af810e02ba0a0c06d028138ee0448e3a82df02240b7416d811205b2718c06f1c613f0e15b8f109f8319043734ecb80da3b2a3b0c06d0ec13efe2ce80368ef720743bd4fbd88e6160a7dac0f3010e02ac05481c51f6a3eee322834705093ee60e38fb103893ede0d281449f6b03cc04380ab0152071c0e2864504fe396a7d9c645050904fe03681a5027d3ec637b8faf868e3912765c04d1d953eb632284768e9b02043a64fab835215dc0e34fa98aee07221ffc07107fd3e9e0d4855e8e9b05643a682409f4b15dc7d1c1a90ab93e86002855c8ee30d0c19d474d8ee21d323c7c7eb0f1d3e7e2a08a428f771e443dd4747906e1d1a022c07f01ce097c02280949f3b0a2c7cdc0f505ad3e6604481af1f1d3e5e08880369f2b06940704e8b819203342af46fd8dfa)) (q (ReplayFast.packedGroup 6 0xaec335467d811a022c33e8ff70c1d19f64498d610cfa09741a3886d0d7620ac3fe808d010e022c7fb863f0c52257c14585870c5e07cc2d4486d8cfa0344016821504ba0d1c45c808d011622247fb886d0c5e23a2436c86d011a021c0458ff70c7e23a4144828b057607cc3359121112b1fe440c486d811a022c323886c912719f4068802d042a22e44b288ef111308346d8486d8c7e189a33ec605111217c433e88b922ba034c06880cf0bf6259447686f51cce24f41bc89690aba255c2a0886c9113023404588890d5e18143008ff712c1222630288b90be21d3412e860112c2190c2c78f3690f71abc3a6c6f50d9919f612e8347010e022c7fe808d0116438c00d802d0b42080a12ec25d1112241445c88db0d42457444a834d215621ec35086951126457c0458089105620a43bf87bf0dae19f45cd8b9717320bbc14c81d7032e042c3a6489584ba22e446d889322ba0344062802d126521ee47d88fd038221ec299889492670b1410a82d5124f34646cc82ed1b9123ee2978895a2c223ea444c25d11b622e437a8891113a1b343058903011a022c7fb890111260344062801b005a0b5410082c503ee08346ae425d9172225437b825d1112227606980d1011a022c34386af22d9222628586ce84bb22540e0825d117222744448927011a021c31e84b908f5249e04380891256024c8b0894b02a631aa46fc6090b6d22960fb85ac912b22e445288df01a6033c043808b0112458444a8557194a353c6e2832104b237b41c78dd491bf45844528933126e14fc4a248a5914a14ec46f88e3811a022429548a5914a22e48ae80d301a2033c1bc855d10db022c0448d4f1bda0d64190886d026a345a46fc8df129215044a848df8a7a15144ae489181a221de016821490e744242b6425d91722244493916904ba21dc8b088e302a60234043801b011602246a08c6b0126096c46f8fcb1a7909768ae88b91122249c8b4887304ba458445f425d8d2a0344043808b005a0224299815305ba1b646a08c6b19f6097436f878b064a0bb410a8d3ea2df38f437651698382230a493c891114a458434a86d9117e14bc49387bf1056395c42c4927811a021c316863922d2249a8b6c6570c5545ae32386eca2d30f6423e5167810e022c14482830c8645428b2c50909b5457e046808b0c6e438e7fb89009adb1a541ac83729ac31a8434e88ec9ab7400c3134cf981a6033c04680890aba14aa45cc8b90631231e0fb88c698c71a5479090aa924f02340458637124d22e68ae80d1018a023400d808b005a1bd43f2821511720e6c1c588a5115233e40fe889118c607dc7fb88c698c7022c6314cf987360d2404590e3003600b48af86430405318e6318cf9064235845f082251ae933e66b68cff05da356a45cc0d1005a08548ae8873114a1bd442c9161115222fc0a98cf9026a22e267cc08919f2083476188cc9d4f1ab475351639296458604680891a6134e629a870498c7021c045808918c634e412c8d3aa2bf021c045839b05054576067802b028d456e42987f70add45662e78692a2af20843858668a2ab208440085a6a2a70a2406880c505ad454600d802d0405249e7fb8926a29f1b643df4ea19d42213a420c63110810bc6178870d8e1a20d27a5c03b00f23d2c40e514d8dae1efa8a5c7fd0f7e19ec2d45149855a079c10b5147854e44fa8a2c059015907b60f681ef0d25450e3ed87f10ad9450604182910e5d44fe0ef8216a27b157489dc0c909813e0e7c1843aa273040c26051378b920fd289ac2311b6144ce07a826d015944c635186eca25f03fc896c1a701c144ae1cd82d2a25303fc893c1a901c14496152826b2247078412951218c5e4372424c849105139262ff85ad1c921aea88fc45508a2311288ec2c71cb1446e33591198e1620c288bcc4d029a30d288acf190a2d444e315863d0899444637983130d9d443e08080f3189544362898436a217065c0858154a2131fdc42051078092049a882c08b055e0382881ce5f220318f431250ff820e042c61b50fd88e6130287dc11d1c813bb60328eeca1f3017c01b50f78b3243d63598692a1e70b3c1a38645013e0a22878c29103aa095c11e50ef892617041f950ed8356045c0a350eb835a0ccc157836ea1d30d34873c239066d439613e82d981ea02b2169c2d901960b4a871c28504fe0a22870c36105be0cda86fc6050c022ad286ec5890b51436e2b690d98fee214a86bc6f50dcd4356088816ca1a70f6427150d18c5e20ea867c68d0b6d43361258c66a1970abc1bb50c98992136a863c4a90cad431607b84c0a187190c37350c1869642fe31f86e6a17b2084385866ca17714bc2b650b98a12137228ec5450a3942de26484e0a16b0d4419350b38c621c12854c69b0b22111429390a90c4542c61ef84e2a15f1bdc2c250ad8d3642ae30286baa153191c29d86eaa14f092c74150a58a7614a2851c09f08f542862c88622a13f0d3419c509d888a149a3acc7591081426e3f8856aa133059429450978cbe1baa84ac53f0a31424e41986bc8d071a0c19450918d361af2847c3db08fd42361578374a1171e843e35089895e18c423050878786169a842c12b09c1420e2ca8593006d418629b9060a1031324293507f82ca41f62648528a0f71af483cc79706fd41de0df81b901c141d61638264a0e70d0c37350718a12) (ReplayFast.packedGroup 6 0x4086074902084770a6c11d483d891620f241bc29d106d20be034882e86e71a541b9521983d248628fec48323f947de0d791f6a3bf06bc8ef52358556399247ec63f11f945d608b9174a46717cc890523186a6203a917c1b51e0d3f4607b8fd0903b039440e4e678de6399a72bc6951cad428631d90a0a3e317448f84521835e1482726c2ad1c9948b62978535123948ae0b2852aa45314a4348833ca44f12a4607c2b101c12f966078be5044a35e2607c21f0442303a912c4af0ad5225e31f863b112d488e2848584a44317e435d50dd83be08523bcc2df060d1dd637084db0d121b3a131c2630c7e0b1444742638dc218b413188d10c7e18ec3ba888f118a1de40fb86010ff2437476188ca8eeb18b403f80832441098e302862d0102021403f8083243e18fc31d863d111e231445881f704c61de43ba877d105a1fe4751881f0d7222942d4866d09ee0f0c22c867f0a36432445e52218c7e18ec44788c503ee098a90fc69f116d48762fb81f70c6e43723b2c2a7043508d62fb81f70c6e08d486e87fd0ec9486e018801d040548661798218a42f077c10c5215889a3fda909c62f0b4d484634785eaa41f164431d85b8a227444c312520d8cda446435f520b8d220c2a904c0f7015d33ee0eb8cfa97231aa434f86a51721481e359858f0bc9481644a866aa09b03c4826520383c20802900c1af21a947fe2cd80369da31a6c76886eaa3fb0ea42288436a3f70de41bb83410679474e08f85251c81358e6b1822523a547e616982a505153bd60d280f31de947de25085230ab547d631e859d0886188a8f9c24b05091e0632486ed109e1e043ff82ef0d0217328f8c6870d1a3b148f7c2a7042d422e02c80a88f4f116c0238485074e422c3d38ffea117116c02380e909f60f1484584b0a3db071c4ab81c4a3d718d42d3495d8d3a16244ae86baa3d303540638183038d479e3ce8438a3cb06140554e3f8dd638fc35e51e3872a0c728f0c573206d477e291816ea3bb239443451db8246138a8ecc6890d220c3a8ebc19f09de04e28eaceb70ab1424e0c786e68fa31a7c27887d12125474e1108d76a3a30f0c85b51cf8d1213728e6c5b7207b1a34270430da07a3b64139830ca397163c2db51c990621afa8e3c7a9238b1ed421c439da3160e561ce83948b9719242e551c38c920d4c89851c1868a05ba8dfc7450fda153a8dec69f0d791a164248f1a83b3076c0ec8684a3771eb43d58e7b1df2002c09c51b98b1e16e260acc1517fd17b63da875c8bd317b434385e8a36f1a6c37551b5888a188a8d9c645014e11fa8d8c3511d7946761d584369eeb3dd404b48a58c6e2292704c52f1089367682a80969b3718bc43948e58a1a23923a6c6b106221d32472c8e5095a01c403584310c1a215c8d08d9b1c1201bc00c8027233a080c6ce8d67073608ac6cf4d9d844208941cd8d7a9b373824035919f185d3596165838299fb13ac67e4d639ac608ac6cd4bf980de01ac5fc8d650456367246ec2cb11b946be10f8221182146b61d383c4a3570d3418751a9977a052c5e351a7844a053c66851a59796052c5e04e1d80de01b40358e1d1792053c6634e1d80de01ac0a6814b177d34ce037806d00d634ca704c8b510ae13ec4604d3397b2242e0a68cfc91cb467c286806f0032009c7048bcf11ca36e411482211c4e3644306820291cb1434704806d1c3a34cc472890aa3471c4c8c6c7a10789242e5e7806d00de344406b8225204e347a472c06f00da3874688850d1c12242c37a831111ca25563578ec091cb463427d88e5041a25528c6d18d10b538762868e09179e242c038806f09d605346db8e1d0dea0c4442d820d1d86219270ec0711c1213ac70e850d179e01bc0388db701ae08948138dda979f01c4036806b185e2f3c2758c2c9c1314344858e0900e201bc8d0831111c2083449d86af0c163fd28d0c0d5018e0732704c06d00de01ac6dc8bfd1a22053442f490b8a1a467c036807100de38347048dfb1a5a36bc275890b0d5e1ac449d820d11c1242e70680711bf601b469684eb01ae1b3c37a890b204e0b2c6ea519f81b203542ae519d81b20354036919d233e05342ae8d2ca33f036406a855d1c19467606c80d500d61574611519b841e1d0409e4ced984634b40a48ceca33337ec2e48e14a32f01c46fd51958c921baa8c9c353101e46461be918f8f36215260ac21f182945fe8bf8e9ea31b0834432518b81ae031c16b5189844a08846b9518780e201bc8c2c58f0bd5460e1128dcca30300640138202a2ff1f343f7517d8fca45ee00f8214a2f31a3434881f0a2ef0d0c19c5175835605028b9c7a30f6d45c62ec913ea2d3037406681cca2bf194c8aec5970bc9442613782d4a1c711b4870c3b108994006084817702ad3f2e1a286e69cff144c0ac4d61832e042c09e4d4180ca067c3974d3d877e1a4a68bc5231cbd33ee14c820e994b13642184c6b833a04f25cdc3eb00b616ea5ccd0790d7d2e5e1a090e092bf01bc10b802d01c1257641587fd0b4d1f663ec817c92af1bdc73f49518a1a3ae24a2c1a7220924de34d86b89267111423e48df8b1e237a47ec591048a1892232c639012620843e0846491f714bc29f851491df14d4742845e91d30d2c32280a705110f8e1e883e3006d236e02c80b09127023404590008cfb19f444e88b90cfa1bd428686ce90db))) (q (q (ReplayFast.packedGroup 6 0xdf274ec4c51d394d6e9ad883aa6db4db4134537fa31e1bb29bec7b50f8d4dee35786f30a1e3b0288ac6a50a8a131488a86eaa6f312f425a80e0a473272c27e8b60a3ff13e427f89baa3571a5491c50e9a1d20df22ccc59923fd13ce3e68e3d098a15142798ea9025e46aa75ec5451d794dde27e89cea6070f4c2704ebd905620a43ed8e3d1d7a145a938c5112659497e34d925e900320042d4505f89f2417a8e4c4f9260538ae79584b08e1317fc384480190024722401c69724e11da640187691c5545be8b78814a6eb030c3f4854aa6e71a942628545222a3aa25a8cb410a8a2d423fcc7f92465436e86d8ea8a28714bc27d91431c5d4dc616586010cd54dbe3ca8f3c9a3b052468e4f9f8a7e3e7a4dbc53f0a8226da9b6c77d10054dae9b2837c846b083411a5369841a173293fc4b324fd3f360388fcca6cf059469852f1898a14f49788f4887770eec1ff53658e161e6282fc69f20bd4d8e08d8142a2ff45fc2b553618202073406e84c09d8f10d4763523d8d2a48f284dc52f213614529afc2c50cd54836162920ca6bb3b743d4535b9d46145a9acc54123294d5e9a2935580b2064a9a9c4c50a7a3a7a9a8c2f5066d4d3e998852ca1970cf48658338a69b0b1c3354a31858a0b2c518534b8f7e21343755349895a14ec2b55347856a0852748ce910d794d160c980f3015943d62c790f48e130b1c384524d8c82028c92653438d4e1bb2130c2c504c11e063538780a6830b0c1be533f893610f423b533d8112008c990533ba6360cda99ac52f26694ce634d86a10d3a2be299bc14106094cd67a4853d21354cce09484e0a66312842ae532f89b61b84867532da6562aa429e8a9ea657150429f8a94a6534c9c4c184fd152d4c9e27f84f912fd4c961a29315034e0ce2790c6951e414c8e29a852f15114c8619c833b01164c6a98fc08901160cea4e3c9c709f62d7298ec0c5019e073298dc2e505ce00da912c53524494c6635e93178d421a7c5655315832603cc0e653138a6a14bc56d5311878200da987c4af0a6a3bca986c53d213638ba985c4ff13814c2630386d0a60f1bd476153058a8213e494891b6a60713fc4db53018c923a52269c68909a61b2a8c8d1910dd94bfe2a291b6a5fb446c78d52fb8c9217e433450e785be439a93bc64124ed4be63208fca95d7150427c8ed095bb2bac2988adca5ef39d40fe5295898a4a5297ace2d0ef61e641be4461895e024c23052f38a823afa978c7dd0f9e3a7a977c05501514bb629b817aa5d718dc4ae52e9898a14525acc53f16b14b9e29a852f16914b961a986eea5c711b427152e18d66166c3494a0b8a8a14fc5b24a07940e2ddc2998a0a940f14bc29b8a06a5bf2a2c2988aa0a4af028c92b52dd8312138296dd2db13d214cc55052db8a5e14dc4f350638d2a418a96ccdab044a307a591cb23164a14c45984b238a5e14d45914b4d969a14c45b94b5f8d361a7c5af52d78d3a1a7c5b750678d2a419a96ac68f066d4b4e3f986bca5a30b7c1b58336a59f4b3c29a853713fd4b3e5a6853914114b365c3853516ad4b2e9658a8b0a7227a2965c5350a6e278a964ca8d0a7227aa963c4c9213f017c02d84e09d7b3af40a8909ea58b0b7c35886928e131c2435d52c39d2224da960c2df067d4afe31b87bea5334a6435c52bd8a8a2d8295dce2f153d4ae607980a8a46f03ec91b52b78a821baa402c80510513c562c4869d1e294ad616f86b306154ace3cd8f3c8a4b14943494d3d877a34f2958c4a301c14abe1a082df06c20ce2133ce4704cd0e0602b80aa82fb1d6c3cd83431d060cdc0a8834d02fa0e0404782bb05114ab607b80aaa55718d44ae52a98a8221ca953c42900a610c21dac3b510a94a9616f836d066d4a8e34d86a317194a86741929f866e06b40b7529d9cee16a294dc0a505114a6641587db1c5d4a5e0468e3709b613741d88129006d4a562a28514a5271a942a28844a52343642b5528f81ba0dda7cbc08d09b613741d88f9696b315045ac528d87ce421286bc34721ad4a2e2709289822204b2943c6950d2e2ad2942c35320f148e634f9238a5070abc940c1ad06e9426e3ed909aa4e318bc938527f8976038293ec6f30dcd49ee35383530dd90efe1df83b10b6d49e62fc919524a34944427527787b6237a93ac30924e706ac08b816ea4971b5492552718bfe3c823acc6070b1e49a20c0c759030149be2c485f30c5e45528e5c607239546563519194a4db48cc335926b843e1732934c6af0bc9499e3f2842a96c715145b147ef9d461fba932c0210405498e167828ca4c3036c0e6525f90921af292ec69f153d496e30585e6a4b3017c23f525787ba11fa83cd0791c7149561f4925383f616ea928c82d1e3544c63249130a49f068c070524d87d211fa925c7bf10563c6a924c5c51da1491e36a87bf105624da922c62f0dbd490e15282d6a483108420485e88397068c0e5523f8c9235b291ec6d50d36418a790cf210d7d48ee34d86a114c548e627c906288cb14e42324b9989fe2e62854c63d21511bf60cc86fc8b0706642c1495d8bea25722e5c6a30b9522262fe8888a27b126c89e5051833e41421afc29b06bd40ce2539032908703b442151f38c7e47ca81dc0ff207548de153917c9cff066c73f50fd81ee43f289bc493226d3fce0748ff2a25f0aa4897451d898a147284ac52f2129) (ReplayFast.packedGroup 6 0x2352497c8c112b2150429f892ea83721ac2a0885e9b6b01c4037854109de13a44b3820d1b692386470854111e150663c38322a233446435d541780de01b43478687061550565f885c91839504e20d84e0a0cb0d0c832519f8b1e01c4037919ea4db1624317884d109e21443fe87ff0e1649b2a08d06d04964b52a07c605058a18cc97e506d8c7e41b2a06c3df11bd502e2f193c086bf06641af5049814e412292ac64524a93c7e3208f1ea3e70d0c8f949338c7a24ca58ac6d51629366e34b8d9a9dd70194775502b81ee40aa8ddc0652375469e11091a6a57f1a5c95f54098ad64364754514b8d2e452aa03c2cf059a0382a02c5310e09500e1e19164a8030aac8944ceb99d630840a48d2a9093212449b53ff8a7e203a931c09b24c54ff631293fb9c9a17ba9fcd3db05a94fde043808d08f94fd6044808d0a594fce344868b02414cf61a280890116033c068900b26794c8e07880aca5bf4c8c96f53f18b260f5c2db53ef8e921c4a2f0c5e10d2526361a8898ca7db06d41ba53eb8d6617aa9e4d31b27912b563598e3715a946ae29a91aaa7d3069c84653c9a79200da9f3c0cb24c14f960d18e40967f0b8c7204afb95f62cfa933c03702c24c825c8cb9124cd4f8e2a08ef2a61b14bc98653d58db229d258ac6d70db22c526e0c3d7099613826c0c6e91b0135c6044808b0679326604693d4991f06d419c4c7f98fe370464c825b1af531fe63f825704be323a63fcc7f04b235c2511c35306a2288a9f0c35106494f7e81a852aa7bb031406882d0a747058c9d153db854a0aac31253d9a49a3d329e1c5910b724f0c9ebc05f0b6d3fce0238ff2a0b700c482d53d5876200da923c695248d40e60838138877b0ef42264b77861640e418342e98b220ba25aeca0b16ba15045bb53d39842374c1128dac963f0acc10b415b82b606940904afb963e0d3c57d53d186a20dfa9e7c44b21414f366f58e0d0dd238429e5c15f0a514f26094816126490bc634d82f121214e7e3598ad5a7721a4a563cac715a946269cf8bdf2312357a9e3c30b278b046c34953c38b2218a47a685b8a7730b849e153a580de035c9d2539fa7724e7a174c2e90c494f0e1718036a7830ad410b4e3f8d3638fa583ce1f0b9236e256acb0706b22b529dfcdad1b0e088461053bd83620dd29ddc22518454ee6115821f17e125664ac894d0a7a25029dbcc251bae08946d853b59c6e00dc09484dca76714ec1c853b1814e11ea9d7c691060d4eb61a88353157d4eae4c0854512fd270e1a88322933f0d3c4cf49b7936e270c2a289b8939327244e0c53d13814e7e6cc918918112b1e1a98351158d4e760d98304a733057c29651878d62461a089c113022a1a4a8cfc6070d5e17aa8c3c2e3060d3cde0d383748d874e646cc822918110ba631f85910d8616e40fc85b700be18a41d882e9094602341a5919f1e6e1b9c37c939d0b221abc32a91870d2600dc089811d032614a40d4905ca73b0ba431f85910c521b0c2db85b900be07e48cf83b11e6e128c046865701ae036c01b8163273d464e1659192a33f0ec4251919f08991b0e31f939d05d218fc1a585b30d86472c9d4c6f90dcd1b0e2c8863f0c52128c32b81fb03f20ba42c8863f0c52128c04680d701b60aac361844b006e058c268939f8aba14a2361c63f11d21644314844d077a18fc1a582890b661b0c2bc539b86a244c2361c6c30dcd15e637c827e85d3164431f8629094602341a586e7273a07e40fd939f05d215e49cd86b30caa461c83b539b8b6e0ec4251844d1e6e4e6a2bcc63f0b2218a4251939d0b6615e446f8656a74f14c49494b9f973e42f29d2c06d01aa0dd418253a389a214a29cbc6bb1e3649722bcc63f0b2218a4251834b0dce4e742d9939f03f607e406b80cb0caa15e49cb844ca7430c7499b52678d3a2dba2bcc08d089600dc0b184d10a5215d42bc83ff24cd4b5e35d8f1b25ad4e7e47482ab037e0b5a9cec34b05160a1404d873e9e6f128c046868909a200dc06b91870cad0ba61a5863f0b2218a4014927d0dce07e40fd82e91e6d4e66113823117e10ba6251808d2732112c17484d1006e035c304865685d3112c251808d0b224e7432a85d30d260ba40129076a73b128c9cdc08d0cae035c01b81630afa14a29ccc4a30b22113401983bd05d21a4c2e986b4a4a3083452852298c62318a014c34b0b2218fc1258625005249440b2922906760adc0da900aa4a34e6401485910c7e092c31286290946494422683bd076216dc1a586e70df21b0e36184daa733494431f8591049618a431284a3089a0ec49cbc3bd22c94b761658a82a4a300a42c8863f049618948cfc8e905563cb21c8d251236d0d9631f86b70df241ca014c5910c7e092c3128629011a4be48cf80290496164431f86290c4a128c9cb83910d16023492a88e908864c6c7308609230d00a612585910c7e18a431284a3272e0e44348834b011a113401483b106c60cec0ae80e1059a4b74144436386c60d928cfd39706960594914833b233e33ba97cc63f12ad0e46046834b1d060cdc0ae816506c60384014844d25f20e4447453978696026c1678288a72b015c0565393894a10c29c8c5ff06a60dca9c7c1650a594e3634484daa717374c70386631c214e26265938787a6136a9c2c0cb01920dda279c6a509e53a762a28e9ca7070aa41bb538186a6)) (q (ReplayFast.packedGroup 6 0x252e2958c2b1295529e068801b005a085c5fa94a58446080c5f154a38a1a434aa50c6410b6d40f61f2903d1e3d527e01984cf293b14b4a168526a9370d0c0b58247267505ae01b816b264110f621e85510a4d52662c8803304960b9c8368ff71d06128c0b5844ca92f022c0468ff6a4a7190c1f59252a92b092c1a191f3051603d405554938b2a07e478f537f86a24dfc9e854918a6e1efaa47c43f08ed523615b8624a917128c7f154898a764272a43caab290b07dc50c4e498c5e3922a41c7b90fa552060b292ae9f173e2c4a6547f84962e5aa3ec561098151ee3dc879ea8e310bc218947128f311c482c54778c5e16248aa547581fe0a32a39c0ed1ecd3a861ac8ea0a8e303dc0788430939301248d649b7936e27244e7546f8d4e1b541ac8ecca8db18fca35c5970c490806125825104014da635593689cb31b6472c4113822600da9e3c307061606c49e38140a40314b49008526a8d3091c74154678c8e19a217fc2ff042902c602a80b0a8cb07cc72554638b1e518632083e50b6d517e36b8704a803190c2dc522b81f2071a6d0c3e509b535a6254940090931114915470d86b21a842fe88490e1a3c6a647c4a90942413a60ac1af191d2126106884897d735a460a8bea9ad335a411282211afd35a66b4822b1b410e36363838ca8bb00d40168027003e0d1499d545b8a7e46da749c69f0a7a3a4a8b9c3a9087245cc1e35323809a4c8aa2cc05d09b50c8e1ac82dd06451496292833ca8af1a8485554558c8216f2a29c111022a14a29d7c5f3167b19243518e94960b1a249d74ad3967a2c141ac8ad2a8a30e6c39f544fa89e362c6eb821f1b61513ea27822d04463662a27cd73044e357aa24c605289151360fb8ab4a2334464336544b94ba07dc50654498c0217ec5c6487790ee0382a23c03b012951160858138a887044c09654419cea415aa1fc10b02ad50f632a824d0c4950ee74580e083db07b412954398942148c8704c2d835a0ccc81f4c2b985a144c615543789424382a1ac3ab0a2610eaa19c4eb0a0150c61d5848b07e550be01d8078864b0b74192542d835e05b2a15c1b3028950a6041808118cd32ce24484931965509e6d382ed1bd150961a5863f24f947e636586e10dc647e416b5423930625fc2a0898aa84303e40d281cca83b079c1568214a837086c06d8144a7df03e40e652d3893e0edc1ff43b5876a44c2924c2ab1ee63982464c63b1191125624a8650a467111429651dd856a086a85dc53d2175468676183df0dc2472a881c4a108991f9e2a581570e921f9a58bcb1706b22bba862ce3709b521464058850a12f112c29347fba2621fec9194fef8d2a14e49254fe580be32627c4c46b21893dae3f8884d212e15aa770c5c90b8637f2750c6a71d42203a70fc63d1f9536de0d38ee09a23055c9f7807899eb48641ff83bb006a0bec10c4cdf833e13a481c4ccd89223ffa5e7c48509d63ffa4b3c0fd00d606d47b54959876e440c2cb83fe929b122c1d583f083df094c0f78622927f045c8ef492f807a3e221c3c393070e1b9a470c19f1fc9235607b849708d602ac010844c91931644312456d9b5a0bb46f541d98ada2304038806f00da076427b8959116a46f44148e3d11aa15043778e3f069a191c47088a1061e1a3c2f791951191238646080d901aa15740ec8959116a235427b91bd105238f4470895905d61adc18c48e180de150496986ee9177165c83644ed8992337a0ecc0d901aa15742b688c100da01ac45d81d909da2384497886911cb506c472492f89f633aa470c93f0d9e1bd48d044ed80da01ac276885f09fe33aa276c06d00d613e4675941b1c19076645d80d901aa1574460807100de01b447086d5129a1a5434d8967212220a471e892f0a821bbc5e78e1f1b7234d46668d11053e13b49248107033a052409b81d91fdd25ae381820e925f253447089671176036406a855d125e01c4037806d00d6387c6dc8d35185e33d471f925f2492124c1fa8107033a05243d68e7b0271259e6db894d918223844b3894d0a8213ec8ee494d917625324b3c8e11176036406a855d12ce25364a6893e92cf2304038806d0a8223945e78d35199a052443448e1917615b4470494d91ca24be75b892e91c3250446080d5018e21ac27d81cd073e23844b591bd10661fdc75b892f21762532470c9411182239418886cb11c2182c4b348bb91762352477c63111dd22ee45d88b4a5a750746d748bba84224bc35288e51182233c45d84f90a5e4b4aa10c0d901aa15740128019099214a40c1812c9b6f36dc4604db5a31e4f42687cdf90b8a36b24b3c54112ce01bc0368db51a1d507e29a87be8adb15b48d04def9bde17246f451e982ca465e1a283389b6f13e427f885e9a2301bc0368db905da34d266fc3d909c124e60a98f48926f4aac49c484985ba0bba2b6c8c1116a036406a807100de01ac2ae88d50a8215b46168db7232e0e6c1128dda8adb230445a88d50a82036406a855d12b213e4344806f00da2124688941f126e20cc3fb88c1116a23542a0806f00da036406a855d1a2201ac5fe88570292337c2b691e90a5e14a445d541f916a23542a084f910ae04d44508e3f0d661704464484980e201bc92488c90d6621242f885e90c8e38fa424c8a10d6e212418c941ca4931724924541d80da0bb469649599182233c45a88e50a82) (ReplayFast.packedGroup 6 0x314c9e2cf93278a30e29eecc4105660bd48bd8e68a78b087c6209235187d45062df801118960ab461e82a7187e0ad46298065051e45043f586512337037c06d86e9189e15ec2ae4011854e30fc15a8d3a801b067403282ed00163be4785875f0022083a005c00b001a466a9dbc28f054e0aa461d8c4303ae0bb46b0c20f0e823582180cc350602310a960c1192789484632f8c50a38b120c242916d98924b4c62351678b7e0fd27f6c1b50c3e3fb28b1cc411dd230e2801c0fd189603ec61f8413200545762068c4aa2b316fc32b511d80d603ec07050f981060a6c77c4beb890a120c2438489188e31246278c53011a4b4c6b48beb187d43be1108c4105f230ea1d9c3b321f142c662082f91869400e3338c509feb045c0a04f87a2ea30da7a5c0cb019a195a58ec19f03362c7461a4e838cc630fa72cc0f91c7308ac5d74d5d87123102659c1471869259e2488967189d2fce5f68c53056a175c10b801f1cd12fb63238bed186a32cc5f98c3e9967107c622849319663ffc3d787030e5a30e46ae8d79854e35c26aecc3b054217240e9820f18820bb41cd900f18852fb65f68c5301f2069469d8c3f1cd2006c6ae8d7581be35c67968d6b873631026aec06b1efa3e0461d8763187934ee3318c5299e3198c6254cb3884e31342759029186931e63338c3e98b308bc1168baf187e310462c82ab01f2398a62cc65f18a531562f883ed095a13dc2148c2b80a639a2612c2f91881302e17a8c40980319846284bf7844e08946288baf17e7198c5f6c4251895259e24584851892312c046896697d7175462881a9094a15742bd866718952f861158c38963b43b461b4b03832a05123b1c76318a22bee111872d18711d8e20f8c45082610946238cb30b920e9c3b1883705d604fa57cc5d322b12b4e31b863514812b165698b1d069e2be2515caf516760d3c58d4a2994522b441ac8b0294530d4c1a88ac294472b4c1a983511589267e4cf8a2514520d6451c499f9446289c1a78a2a932b258c4cf89a892c7258c4ca4ac7958e2bea580ce3915e925a656783591601096e1a1896884af2f8412d825718b12f8662a82591a012f7e5ef8cf108ae312a5efc45b08a231225ecc3a721dd2f5e0728f4a976f47143e34bb185d620da597c4a707fd2c4e8a4914705152ba677691bb1583004c1f8498f931a362c6d88221184926364c6822904462f7a4c6cd5f045e2fc24b4ce83035a0cda361c6c3276d258e4c6898e92c30d441a98ac08ab7156c67c80e092032fac4b1890112c22fac4b1890117b925965898ae9069e2cba4b1cbeb045a08bc1118bee92c3089c5ec494b86a239624a4c4010b6d24f62578570925302340458089067e1a4429640238c0a008a48fc641123d248e1ef90cf22c9247e1f293f6922b142485849058d363b32466c8cd124614bc48f48cd8a6214d44a44023919a008c069802f120a0ffa489c08701161b84371828a920b4f747614903868235c244ec53122c5224631f889290ef3a9428d467d8d161a3c2f240918c664472011c09101a203144668023112219f416b91668cfb19f401180c501a20b44117823100c60234043807d0036022c016808903fa21dc6b98d791a7635dc63c8d6b042e0be417a848b075603942df8d011aea0fcc0cb829b0e0d224633e86b10dc617c428686ca8cfb008c189867c90ef0344062801b005a0b440fe89008cfb17c433e889d0d9919f606980d1011a022c3708d5a804717c43a68023117221ec33e40238046033c06980c501a217c43a688770116022460291fb0d1e0bfc4484901845208c41178d5c91db190c4ab48cda92e2f5a463c2df1ae12266045808905be3a0a433c94b10ce2ec412b8bb690cf096412d8bdc8123525c04842ff8d164842102cc390b4a3112048c091018a006c3f2409181220bfc06880cf0be20814433896512d2240c3a68375122a0d44068801b005a085c1018bf304462f82433c20501220bfc48285f10b8a17dc06880cf005a25844b189010e9a0dd44898351042e2fca102c09105fe2414068801b011600b404482df1d06081446685c50bee2264463821717b1024617f8905019e00ac00d802d012217144768867028e080c49e813504462f1a44dc3591089024606880d30cae0344016821d011a2fdc2458087176602245e9808b17da01a40678c010b82189c315863f0c7a1a3c44d892923f6302c04980910dfa2fca49ec5c51279302e0448bd3019e00ac08581471791224606980d1011a022c8b642ff81a2033c045808911220bfc34586b323f50bfe2f8915d0be23fd444880d1005a0bfca5580d301a2023404585f120061b843668bd6912322445eb48a98f560fca448c5f111521abc4488ff49153022404592c10be21d3460588d911520d444574c0b803600b41018be101a2031411682d7181530a61a98c18980b022c0448bda8ee3022c044877097b70d0419d482f905e3e1c73f4bd78c0225824a5cbb517b6097c60149058be2529c6158c1d129624149fa80d3019e157a482c0d1019e022c04486890d1a1a442f594a901122f5c0458c0518520cfc48254ab81a2033c045808929530bd48fd494b81122f5c046894a920b0c8448253dd8dc2224a615c08701a2031400d808b005a17c4615874d04062f8c9ee94a585ae0a0a9eed3dd045a3032615c0d1005a08545fa801b2949)))) (q (q (q (ReplayFast.packedGroup 6 0x2c0a3f4c481019a074c6218c251876019c08b8c370102030439887bb05fa314c5fb8c3f1aba0b5a17ec481094e12a42518c47189e50d462441d3984a30ec0338117186e0204060819903a6080417e8481094e12a42518731188e313c62487bb28690bf60e98c251876046c08c802b05fa2be424a8c508a9b3c041204495825e089c1148c3f223a2eba17ec65703a50806012802b025e038ca5c80e1093a312a0e9c117186e06646128c3b01820414012802b025e314c0e980e32972038462584990936311c62785c90dd208044068494840352e4625849b189e125c6248513016e3b9c3f481570a9a05d42b0800483a7314c8078117186e02040608199184a30ec033848f0e621eec39787eb03a6313c10085c90b86311c62892d3081631242028c4b0a2647f462242018dd2030424a41d3891e00cc7fc8c47188250ac6128c3b0b92019c08b8c37010203040cc872f0e06046c08c801d05d60bf467d820f0d2630f40e98bf7187230fc2c882012249123e249848f22d9403e097900f0d660512807c11b0232165c3494c25984a403a150c12f0289030614780310542030410a45e19896040c07e94a6818352b46299207188e0a840608105025e0bac17194bd0b7e194c2f0811b09a230d42af8c4f29522382a5ec2a1051e52ee0188216a95b0a841478031042a0a8ca5d8c42a40f0a84a5690b1054200cc151920718a552ee60582a0a95b0a84147900f8062085273fce7f18913fb609e8e7d129917862ee85e09b6f157c62747519fda13442af42a198760a7c6218293187e00ac1508025225d0a8661d8293187e0a7c621828f1b6e0a8462984a31892129c62383ab0952313c14c8c3d053e310c0608105063e0ccc61b85131cfe1d443dd843a97bf068458182f718852ede24484ad18922f7c80783a9176d447e01a83ff25a62cbc6248c53094a313c2409211081e104c2028c4d175e311488f856707522edc41f512b8c1e51246284d61854213bc2e48d60904b1224249848f1896311c624808d10493e1e621819d186a06647c350f5825e0502877c5d525a5403ea5c84ad18922f7c24184b09e230aac7884fd3844e10946284e659cca30ec62c8f3b97ee30fa732c041074e124c2df83f30f621c643d5806909ee3cec61f80eb045601e461c91171dd20be4621941d160643e461e427584f209d47e94c598c8e3104732912b054a51b25d8cbb10342310c6ae900e976352e42498069053a020c06187311cf61ec48778bb10b9230ec3b282eb18b230d42778ac111c12ec6041829d092643bc03494b90e5e1c0c39887b1025e52b461a8c5918762ec40a250ef80d252e439887b1025e16fca568c3502820514171811b21de43d490d8c38a9630a7411e51bb8b7e46ec61d82a70eca0b5c16a83471626190c3078311188146ee2df85c918a612a473050ff987e31443308c5297e746ec1f84afb8e0633ea097cafb189604bc24394b082773d9c622412f95f6312ca5c813b187606545f981a50346069c5d78c35186e43fc6218081053e0bb47758225188204bc61f923518a552e6076917ca96f103c1148c509faf2ebc213841d18a23f5c62254b5884e31426b8c7450fae140257dc13b187635c45d794b518a22beca5a8c510276089c61d54b59ae210945d754b38816311aa57c225187535c609d8c3b01b608946b88c3ea817187c62451c581d645f61028baea163302c6214ffd8bb2085a09dc0c901b63ff409d917d238a42c27fed1c5186a032406d8ffd175e1f9400f8c2504293ff68e28c3501b604bc6298c411ffa0be486e51c581b647141758205175e04ec0978c531ffa068c0d481df227e43fc627940b0b7e311c47084ef092252ae3a287b107e9471606480db042a007c0ef91c50fca2ebc0978ffd18a5471606d8215003e03243f2813a9cc7124c629413b832a036c5d7813b227e452410d8c391ffa30f4175822b21de314c041829d187e30d4a5590271896471407681a321fe3baa09dc13b034a30d209dce6318a2175c62985d9188e124ca57813b296306a462754af975e032406d821503be30e41158c3f05ae52ae5d78c4104560e6c61f413b988e13bc2df819505d604eaa54c74523f31ec4a564e63975e032406d82311cc6310209dd4ad1cfa04ea7fecc39045e08ac6288ffd187d153e2738ccd0a9e1fa43d6412f825e069488b43b987721382097c12f18a252ac620412f9882036c1148c3b025e30d417c91f8825f310409794a9222d52b627783f4a95352a462894ab81b6399461f86630842312aa54c0c901b61984731ce63187d3ff606480db0bae405416b9149068e3ff2a53cbaf046230fa135c26b05a951461758214a78b01c401180e105524f129eecc4b020608ac61f52378fca2eba903c5e3165d47e610a8031028531661539147043643bc61c4c5581fe3e525f6c483075210e2116d3c518a5081662094a7186a47e46238bf327ba310c5f68c51004603e40358f931cd2315461c8205003e08b462c8c3f18960a9c91b94510846414c10b8c53189a313c90384eb0dd22daa8fccbf317da314407c8c411f2630e4208822d187e48dc1cd82fb23f20c72a53cbf3184a04fa9e2c661187d315620e8c4d17da314420c8407189631546234bf398762fb46288bf318a6300457dcafb187d30065f68c0097e74f1461d4bed8826311c5f98c3b17da) (ReplayFast.packedGroup 6 0x4c6c3a8833c8ba301dc61a801118760d6c1768c4305d630fc0e9823b18a6054405b8c4700660074012802b025e122c624861f0a9b0de498d91fa86b730fc0e98011187602dc62382fd18860d6c247c967091d0d6e61f82fd1886471411d8c5300ee30d40cb8081016e311c06081051e1613bc7fd8c4e85fb074c8e2823b18a6004461d8077186a065c04080b7188e01940608025005604bc1ad8735107215343da84ef187a313c17e80e10c3e31241d5843b06bf1444745435b816e311c012802b025e120424280e1189603f424741d3a38a08ec6298011187601dc61a8197016e311c082812f01be0adc1588c43187a0bb419081d30a9a056424885111b6d08ee0088c3b00ee30d41ad85d1187e4714600835f175e0bb411d8c428ba30d6c06f80b7188e004461d85c900ee30d40cb8105025e0a941548c3d1886075c9db832105da3584275883706be313c626875d29721d2462591e102b10d6e05b8c47002230ec2e48077186a0414012802b025e0d6c2e880e32972471409d80e1189630fc176849b092e310c6208c4f18920e247ef882e8ba3004461d8f3b00ee30d40088c3b06be31041768c4306b604bc3f5435f816e311c2498077186a065c060808100ca1cc43d8872f0e06004461d85c902a90d6e05b8c470926004461d85c900ee30d40cb808100ca0304175813b05ef1cbc39887030f620556107801507e504ee05b8c4700ee30d40828025005604bc07194b901c2312c24d8497189e414462440118062004409d91c523de30fa09dc151002204ec0188155055a0acc61e8c4305ee15320aac011297504ee05b8c4700ee00940158031025e1204249849118a6313c15a821d01c20b8c09084d11d15004601880110566030e6058214802301dc0a893f300620044a5c91c5189630fc79282a7204e0b8c1cd83088023030c62885d100660074012802b0062004461f8ad51e49004603b8c351886030c62885d718a6174409d8065016e311c249819701820204397878f020a3c2c00884eb189a13bc62780310a9a30f40aa831f04a618fc647812f0cc615742b98c4a82ab02dc6238077186a02040cb810501823c2c2758c4d09de313c032872f0f1e1cd43a4835b06be05522a6c0b7188e01dc61a8081032e04140608f0b09d631342778c4f00ca1cbc3c787350e9240347e2835f82ea0dec7d44011855a004461e8c4b23360d7a09dc0b7188e314c2498077186a065c040806501820414019803105d61d3c61f91c5042a507439a80df187a1d2419081590a22444a061c151016e311c03b8025005604bc2f8813b056a030c24084850bc20382061c077016e05442f8813b056a08042ee8c35032e0204623806501820414019801d004a00ac018812f018639ec2a688e1189e12a42af84d1273e085209dd3f30cfa17943468120817f126462540b780ee30d405b80bf187631041768c4302762ebc175812f04761d8c61f87eb87120dda3b1c13b091f08945d7423b855208b61128c3e817f02fc05b82eb0062178c2ec8f2521fd04ee05b82eb00ee30d4018822d0276310a116c0bf004a00ac09783fd0826400c62880e1056e0aa4116413b85da30ec10a801122b904de03b8c35004a00ac0978136817f00cc05f83fe826f40140818c431efa0bb461d40bf816e0bac03b8c350182041401880df0902129424f8499043a313c6248c4b1876067c04294b9017e3bb41028baf296e445a05fc499189652e403b8c3500ca12042528c4f033e030424f8c49010a1c9c38880b7026a13a46268403082231147b38bae816f01dc61a80c1020a02dc24084a5093e12642538c4f1892312c629819f010a52e478584e9189a103c90840b780ee02fc73d8717040a2ebc05b8c3b026e30fc09d9117081e08ea09dd1c51ece08c4622840518a104de018812f091e0a9c3b140b7840a2ebc05f8e7b0e2e089409b8c3f016e123a09bc077045231442078405222e04ea05fc077186a00cc09787eb188604dc05f8197186e047408f83ff101a176c625910f18a6102c9e28c50901b123c61f803307fe176c69d41378fd6310c03b8c35020a00940158137040a2ebc88b8409081e312c628912f18f11fae03b8c35020a00940ce8137040a2ebc88b8409081e312c6288beb18f2123e03b8c3500ca030408280330fd60aac15382a9054a314c61d8c43187a0674041848f1df252e46258409081631442e18cfb0e0610343a18baf222e411a3a0c74119f51fae012802b025e1fa607f80e08ec7209462985e3042d1d3e153854d80625142247c75f1fba33ea17bc2eb043108ee1188c5083a71d3c3c7877303ae0bb411d82c31f8901de0e9807718a60ad461d801d01960aac61f82a1844a48da03bc2a1187e31642a681d3054230fc1538c3b00ce045c61b82a918860a9461e832102320cfc17b80810182123c39a87e9188e17243b18baf00ee26723f4c1d301be00cc1ff454d822e30dc0e982a1187e0aa462182a5187a0c841538c3b03ae03042a642a197ee30ec62082f905410bde0e980df022e30dc012802b0332310c102912f05662ebca578c3e83a700ac012812f0fd203840e98c43184a30ec3f58c5317ee30fc62082f707124e123f5c02b184a30ec3f4849518a2046c08c8af90cad1fa63f481d31886309461d94b90402312c6298bf7187e40bc62047e983a6310c3f48c4105ee)) (q (ReplayFast.packedGroup 6 0x2ebc5d891bb189d089e153901505ae0d1c31f8b12817f0a9c08280be84170aac7e64209840a2ebc1148d791875081e762821680a7014c3f24201987e30e40acc2a504d5055616a8255296104ee2428fd4826f314c2518c490952313c0428069297212040ef81e7187230f414881370e5e1dcc8784137963a067c0d08300820b04142538c53242204ce88f8ffc820b03fc097895e81fb04bc25280fd054e03fc4af40fd894a30fc1ff8035278234ea061c493052e471407e8c3d0106030c6268ee9242e310c17c8c35222e13ac0ce8ae881fb452406140c18b2216ea03bcc51018203f45d78077187e1274a5780cb0bae195a060cc5100ee30fc24e812f016e30ec1128fd3175d02de15a85d712bd01de91a8c4080eb000c87a40118c7e0a32006c1031e21002e5d7800b001a30fc0378c3b1882035c063822118720b5413c839c80170044097800b05563e3a008c08d00463124628848b2965003603794ae801730fc5d78481025e002c2ae812f1c85002e15a94ae800700cc05b8c47002230dc00184810922122c2428c4f1892312c291844d097247da001c00d18a6000c61d800b189e009401582051ad208b45d7400d801a002c6278105187e01d403b8c35000630ec09d80c1016e311c2e4823a820b000c061cbf71875003603a8003187602dc6238077186a030408280c318a617240068c4305523cea082c0df00ea000c61d800b189e02dc6238077186a041405a94b9238a312c61f813705560a9409e8c53187a1d0c2e48afa818701d40018c3b00ee30d40608105056e0ac46218c3d033a0bb47c64075800630ec0058c4f016e311c03b8c35025e13ac62680752972471409d8c4b187e037c2b9813705560a942ab8c53187a172467d85ed018501d605b8c4700ee30d42758c4d000630ec0058c4f004a00ac03a819d188608142bb8baf0266089461f9129071e45a2099c0df1f4901d60018c3b00ea310c09982a9056e30fc5fb8c528267080403b8c35000630ec0998c4105d601d462180b7188e13ac6268011186e0194060812f0e6a3c041048155187e0e24875836f187a0c7c7a1825505a5055611282270ba104ce0058c4f0266081c6298159095245640aa4075816e311c03b8c3509d631340018c3b00ca030408282ed040e314c0ac8ef90e6a3bac3d5815507de000c61d80b7188e01dc61a8065020a082c37d80751fad055603b8c350182019477c875f0f56000c61d80b702aa311a103c133000630ec05b8c4700ee30d403280c10b920bdc100c00b189e004461b8025005604bc0428c490942148ca1d4133826630fc0658003187600741504133800630ec05b8c4700ee30d403280c105560a946298c3d0b92020c1038cfa8007002c6278003055a30f404180c1054e30fc8e28077186a01941598c43033a1cc43dd80c301be04bc2af40c3802230dc05b8c470a22148c41e8c488007000c05b8c4700ee30d40828031297616fc1fa87ad1cf608541758c6b2161000e100800b189e004461b80b7188e01dc61a80c1006213ac6268003026608145d7857723ee31241ad8842800745f403b8c350402002c627813b0182041401880030e56067462180310185000e0058c4f002230dc019812f010a000c62480790942148c22687190aae113c3e58561096108060058c4f004a00ac8298c4a82770094015812f01c652e4070849b1895002e018800b187608041599451001630ec10082b300ee30d40cf80b7188e13bc0088c37023e04740608105006223843a287b102763c2c0418085001e30f462483f70b7e087431083030d2504ee018813a8403002c61d80311886080417e91c5187e0a9c09dc13b06b716fc10b42fd988602dc623810500ee30d4100819f09de0304785815918a61ba44a14201801630ec3a78c3f238a0bac03b8c35033e00c410c91410429002e03b8c3500160bb41ad8c428017074c61f80b7188e080462985c905fa01dc61a819f09de0304082813b00163c2a1adc1d3187e02dc623820118a6172417e812f05d61fac62042fd816e311c03b8c35020a0a941548c3d18860bb43a088e0847700346218c4107123cb2100c1d3187e01dc61a819f016e311c2778011186e0304082812f055608040ac8f0b05d60bb4621838f01fe0dbc0b081c483a708948be415981060214a058c3c802302dc6238077186a01940608081032e08ec61f835b238a16fc0088c4f092247e4398401185fa310c11d8c3f03a6004461d80b7188e123c17e8c43005608ec61f81d3004a04bc8e2854d01c201dc61a81970102019406081050e6a1d242ee82eb06f20c7c1af81588bbb02040088c3b00ee30d40cb823b187e471405b8c470182041478584eb044a089c62685d1a96a2eba17ec23b187e004461d8077186a0bb417e423b8476314c012802b025e0aac10087e90a9b08ec6298077186a065c04080b7188e01940608481094612a43988c49189e1ec42a6435b8476314c03b8c35032e020405b8c4700ca030461f91c50ba21cc43d8835b094612a46248c4f0a9b0eac27783f086b730fc03b8c35002230ec1ad82ed18860bac0e9815100660074012802b025e153403b8c35025e054411d8c53187e074c1ad82eb002230ec1768c431882177462791c5032e030404080650ba21cd43a48105025e0de430f831f1cfd17760158025006600749178379070a) (ReplayFast.packedGroup 6 0x3c8a060c63b01812c4e2c3867722d61892581c15515f71a349194af9a1222b5641a879b27a11c1e0348706959703f42f3499d89f246f24cbc3510ddd1bc640d86f0932b04ac26c931092cf1324222920109c104de2c881550c820304499805704e204da4b1c5d723b9257e047825719fe097c68a492f81d200ec6ce8f7091c3032c80940af81e602ba45cc6f720d122a607c894490db397c2158843892e113241ec109125d20e6246910c906f037489d482f80b6015c0c9467b8e0a19ec2d348258686092ca4c80292541203631f90d68fd704440b747e980aa4ab23ddc111034605ba3c8c0f30f1f01540554763a75a2b2a3afc6290516128c871475196ba2e2a3a7c55327951d2e31e91b48e8700d412982b123e91d062cf81548e0f2f6424987068e5f18043198649240a4872395d36d0b511c0e31f824b06860a2a33ec4af0cd119465518a17243a2a922f6c67b1c95178629c90b28bbb4dac33545d1a3820cda2b9c033004204b22abc08d00de0ad4958454d811a128489344958a7a450a247c4b908fd0fde5ad854116e90fbe0d1922a873b0b7c59f438f99d60e3c664814f17990e3e0a6814b17850de6344869106110d7e9e0862486b734dc619814919ed0c0e3588301a2ea0c2217ec62f0be6162433488950b4d099e31c80930a72099a150c6430b7508ee55885bf0d121a2c34c823b152e0a841048aa085f32dcc17bc63b28190bc632388c885430d14262854505e2424492f8e3f105620a4150834d0fb61f34298833909e20544249851d075610e445487b685e313f44c142a1898a3af211dca9714da08ec5588275130508261a2820884f3042c3a5427586b20b7409a84fd05e109ae31f946d050a191c436423b8d66296a116c4dd082a1382113c3fb0781082684c938f182a4cc2102c647086a4282100c1b50ab9074e31f824b0c510556222901a826f02a407b8e96826703dc054412f8c8a4ec207ec68f0d0e0c1a061c48703421c9a05bc2b7225901de4b1899506a60d644cb40758cae128c314400b8c7a413a001c07701fe30fc001829518860a4c61d8e5922c5000e001800b188e01dc06680cb018a01d461d80b70912120c6298c49076e12547f88c50816f01dc1028baf1896040c116407580ee08145d7807518724f740058c47090e12246278c530bc603f2005c205090a124c2488c4b18a6002c627407583be01dc0658205175e085c03a8c3f046231448b885d71cc6311a03ac077019604bc08188251896314c24285e3188d000e00180b71876302c03b8205175e3b5c61c822b00e9000e03b8075040a2ebca57800300ee032c86e80c31871000e62180b7000630ea082c57723ed030e1028e38800701dc001807581fe30fa001c003010630f403b910f040a2ebc1188c51020a4522001c075186a067403b80e3019608145d780631df21eac09980c3000630fc62282310456314461c9171227e311c2df813a8267443c03b4003840a2ebc03b80c7018a000c0618c3f18820bcc17d8be103be0eca061c0ff00ed02de03b8205175e03fc1164077816e01dc0e98c3a80ef02dc03b82b518a633c403b82b518a602dc1028baf045630e41188c511882102c2108417188e31346228e65018502fe2bd91f680ef01bc05b91c5040a2ebc031812f017e312c7788c49010a04cc623848b075608c4115807718723104629913f1dd2437417c82970b7e310c61a819d1ded04ce05f8c4b00de04bc24c80e10046102c62840bf816e0aec05f8c7918a102fe05b80bf020b175c69d40bf817e311c05b82bb025e3a0c10b813712bd02fe2ec8132816f30fc1048c51016e089c62580bf18760a9c2ec8104817f089c6258c3f016e01c4097823b017e12242418c5318920aac04680e0817f09ac11d8201187a0a640418205175e31041138c4b297230fc05b8071017e018c0978ef90ebe33ec175815518a60aac39f80e111720e246024155987e02fc1008c3d0532089c62594b9040a2ebc031826b01063be43af8cfb0e5e1dcc398879103ae0554154865104820d64621426b988230fc8048f868477080461e81d7053208145d78c41044e312ca5c8c3f016e018c06f8481094a129c6278c5302aa2f7c0cf8c3482ab020c397877302a908061028baf04420802113cc3f0412314420580b79ad60bdc05b8205175e04bc11082d304ea30e205bcd75188e02fc0978c4b04f2312405b8c3d01163e047be8c3b04d601b461a8205175e08ec421829f044d08ee0ce8226816f311c05f8205175e312c13c8c491ee21ebc38182a1016e30ec14c8cfb0476210c1758b03186902de11c82791aea0824628812f23e202dc31542a184f231246238c4b05420bde7948c3a854302fc1028baf1ee21ea478081d70532210c39f8c531f0e52c41548f6284f3311c6258485040a2ebca5c8d7500c6000c097808d1efa30ec6b5826b187a0b5c39f82a918a6310c7c390f90ebe20dc17582ed196509ae097918b1f0108ee2428205175e52e40318c410712310c7c382ed21f21d7c67d4229a83a3b541454227871e310a05fc0bf187635ac39f8c530b92311c1048c511ad61cfc629840b080a31142df92d3189604bc5db8561039902fe2df820918a20a9c8a391490eca02fc625902705aa0d1c14586432256108475a40bf8b7e08246289149187a04bc1138c53054e257c05f8c47040a))) (q (q (ReplayFast.packedGroup 6 0x190c93e485d816a01e22b6c0d901ae01c403686490cae3482217c8dd00e201ac2b6886903b2142442f869f11e210ac21790c9097217c4430885d0c621b5c2988b1c91e323742b6886907860f7c1ec886310ba4aac432856d03b2217c284806f00da21ac478885b256a4e9248cc635163915b646e856d119d23c645580d701aa0bac1a9837711e1228628481d88adb035c06a80c700de01b40e6850911420bac1bb89190ada34aa48cc0d701aa22841758377115613f4036806b128230a41a9814d1a45228645080d5018e01b40e6850900de0c1468a93a5069a136c75c92b507860f7c5c88d2f09fa24ec49b89189a5f41ec45548f180da23c469184eb1bd52376037806d11ba3454a0b92c52749249e8a08d8291e301c4037806d1a5d23ae35786ce91bb035c06382d711560354037806d06ee23c48a1860b01ae036432b80c705ae249c475864911ba3762493c8ab01ae03541bb80c705ae0d4c8ac48f191e20b2c4934d219a4237742758de2a2b30b2c6e44d2fa84e34ba8a1ce6703b145062e48d8ca27714cc8a751358e961a3484e512d84562fea895c5890be6169a893c2510679447e02e9354836b092c853833b0d1e0b7c0da8f0720d9447634b926ea237132471d41ed8c4618a415881eca22f0b7452d510f8c820f948e6510d8c1a0f7c286932f0d953b26344850d1d9144162c98ecf07ae16ea87fc59503be16e2802c455103931c6044924e97e74cb48028aa095d3116c02383a7027651ec1e3400f95d2003c5f9433f8a460cfa28fc07f010a31c21cec51f09420ef219fc39d067e390287ad4ab02712d6e3028b5aa1d7054c9b950b386860cda04cc48308aa12c47958098a16314242714ef79c6e13826edc4eb09d2376a249c06909263bda693c4e71a4d429626884cf006d423e322848ea11737342758d18a11301441014f8d8c1a3e3282bc1a90b0941562c890539ece3002828c6d70a6251da823c1d3094641b2817c0570405409671d8692a027075c14c823c98a30334628500f8c7e167c12486248ba30d0c1258f76867f174419f500d9d664154820500b8116489a786c0811e1940262748d5ca00b2ac42a28a96a0074af45c34efb9d2e4d2484e4ee186820cda089c06b009e044a454c1f71441185e70b8ee11b6106360c68f310992054407c85291f5613720c6c0f900d605444548b031ffa400c04680b7031a14a43468efa831b0544454806b01f2400c28f90050c2e0e1c0d393ef0aee15f4373818d09b940160a8806b01f222a48018ffd011a02dc5818efb9df61892801cffd034e14b4346862b056e02dc67c81c120153ff606984490a5614b4677868d0c5522a607c806b011622a4224852b0a5a33bc346874b0c463bee372863f1df63cc49a24e7d9cfa35727efc08305223be2645c08300fe322a395c24b11910b0e31b82c303ee1caa7eec47b211611da7edc4a321c13f5e222800a9fab13340964fd39b421a3478f4fcd8492167c0f84fc58d2e18bc8a74fa994f627840a98a649f4306bc0b84ea59d4a42527c7d3db204d19b6257866c9f1b0f6c73f4f898d3a48827c3c3510f2d3dfe6c38dd3043e36b27bec4a308991e5e1bf87971e353dc6318862f16ad3d9e32a904e9293102c4a44f6394ca204c5294f4386a21b5441d88450f0a19e49f04325869e0c9279dc6490cf928ae3478bae853f1884349429b853e0a6c6ca4a29945228aa794c15121493c96262854509e13c8e1ac86ee9e230d644074b8196ba2e02785c6332699172e2f985ca9e131a9495b4eeb8882527a774c62f275d3b9e0d4902492b3127c4ac4ed78692498a76ac641211d3b1e11291349d8b122c8ce4ebd88a22fb2454c06b11513ace2428ffe9d6309c47584e9f834a3c2274ec0871efd3a2e2cd943c9d070394a174e47892e3e2266fc14b19bd33362738ccc805f00bc7234b918d6e2e423c8c18b0f211eee0c187ba9cff18ec80c41ab80fe50a20b9c1ab02e503de07b94789ccb0d1493344618a6e1182731c6af24b539663528e9c938f47244e34e4780364cf25c8c69b172138e629a908887730b8497043af875e0ee2607c6230c52129c6074db786824c826cec0f320b135e634a8aa69aeb03cc8f24d6b80b63aca6b0c12d00ba43226aec197288934ee12c94469a6f06b48824d158d12482a67fc50b0de6161267bc12b02521662678c2b3043533ae2b58ec70a2924f629a893c99930aec256866c99671504a044c4b869e312a647c32502a241f263cc64922ad31ae322833525364c6a44dc54111351fce3f991bc8cd3192433447598d5e1d648c291b9056a437262cc4331fc210c243dc60b10f5314e2868eba98a303242ae4c4f83523e8233ec6310cf93136324926d2329312e16e8ea698931a941a88f39231e3aa2623c53302a64d6a622d11b0d75310e2c78f1e988319241b94c3b8d3642ac61d8834987f18cc61ec695249530ee3cd9380987319148394c378b124da261ac6330e0911961e18464984b13249638fda84c318cc1304c0b83ca16bc82b4851812614e472382688e5f0b1439745cb8b12465442885ca980318a43118bf78562195a334d16f0cd1257e32482fc8edb020c3b6425792be095c62b4beb81fe07325f0c2cb0f2a3ce25efc649226221442e64bb78a823a7a5d8c50b21912ebe184830b0566081a5adc2cb1bad2cfe3508b1d8d2a) (ReplayFast.packedGroup 6 0x43c0a080db036245628b7c217054e0a128b6c0cb01be13028b5c5f11fd70f7c73f4385870a3faa2dec5bd20f717c49f880230b6e1a34343907aa2c729b41a88a7c86bf45241af515d819a31628acc595042e03f28a1c0cb015545060d68fc6a19f0e0414445bd804617c42de85b907d633526d0c3e5219e368289bc53d171144be99f855c91b7236c9918432a2530f3c60143798c6a507a103c379040d400e8018b7283df07bc31350c589921a4a85fca930a6a2ac2852c8ab19c90db61f08433009e138a1b5c36b06da03825ead08317a9425e0d7852c99ef1a3467b84dca10b0a148178288a107516426e507b9ad6138283bd07726162d9a83bc4f926ed417625482ab01c11fce29787f2a07f0b7c1b09275255d402e36c92be9ffb0f8484248518c7221427fdc5330e093fb629990ea95971acc15482ab15953f968ba830e9f7f084c9f54f9d8b2e33927b5c129006d19962a086951ed619943df4f998daa3b32332c6650cb24c121b4c36901c138fe2a084f91c7d3e5e1a19410991f0d8c64c480f86b238f43c2880f0a76323a704c53f1c11204e0a9853310253e0616593809e5f18bc61e481390761e144094ef7a29e20aa778c6530caa038273ac2891cea40ba749d273061d399634b91548ed31da490e4e4f8a6e2c723f9c4f90fe5390e3ec851a9ac3514c6b04e378b0e484a700c025060937d625694668b9f175c2e793c69be7033406e81c49947057463f4ca19d6e13742668cc8993b328c650845508a23272650cdf308b63282651cca31c02115c6fa4cc9a7ca064a653ccc923651c8e653803b01ca1c8a70ec6011afd38662978e9290df0d2c4374de39f3a0a12161c0930585006600c8ef69bbb00648054c71803231c26dbc019214935ae00c8d6a9ad300646db4d3780323ff2607c019181d33de00c8cf69a67006469b4c6b803231aa4cac0191329153600c854c8b3300642cc4d1d80323bc21d9c0190765342e00c8fe4801b006400640b7803202da677c0192935339600c939e82d700640b54cd58032420a2adc0190ab5334600c90c49933006499d4c7f8032501a616c0191ad130a600c8e64982f00649e44c11803232621b1c01906c5300e00c93b497fb00649bc4bf980324ee25f7c01924fd2f9600c931a97ab00647cb4bd380324a5a1f1c01907c5251600c8944978300647c04bb3803244a24a0c019225d24ee00c905c91cb006483b48cf803233ba460c0191f31038600c80e0916b00647214037803200da455c0191c6d1fce29e87f2914340fc295488d8b2e4ff2437c645014e0a2a435c62f163906d61a181b490cf092c96a81d290cb188419e486380320d140b2936708964c82430c05509c1217e42f83332465217e31e844502aa189c2cb8ffa90934274424868d088a0554616852a90af00648529097006d1e0634985dd80323efa2b6c2cb0bb90bf625782fc885f3cf49b28f0a85e308e417842d18c2a1b9a164c4f91d210afe36b8e4e83b3068c0c181c481b3006404380371c6e4e1a06ac791031604b408a8eb8808b0ccc0b8402781fe490a012d2c1028100660ec80450032009415f81d91142138c75b80270592036406a84170abe33fa164c0271142011437a86cb0d120764012801909ba0afe0e0812c81af0f7c06040c79bf236b42e48e1080e318d44784027804e0762037c20d0bf61e02036c63f0c49009e013886f03820112035c347217d009e013863f12ae0112013c0d7018e0b54013812310ae233c038850900da13f445a402782ea035c06382d500de01ac0128019004e07f4038812d027b33545e0822119a101c6162888c808b10bc1688f2f10c20112036c06d00d6304468e8ce4808b0114035807117ce25048c58c1080e301c4112918b10bd01c602280d700de359c79689411b3d01162b680d710c23cb4022885f044a08ac699404581ae2184796806f00da01ac0228bcb00c32f2410f8bc6808b035c06a886110c63cb406381c50316060c0ba81d90ada22ac038806f00d6018409e8bef17ea2f4c5d98d3305920afc0408197008a1c6c393848517fa15ec5fc413d81ae035443088631e5a031c0e2818b03060b44217807100d6219410f8c0d17aa13ac09e82eb041a0c6c305893a827b042c0cb806b00e2303409e8fed0e7a1d145f28f010f6244dc60b861f10ce404c601486581ae218479688ab00d60b2c5ee48638ada035c036806b1c3a21947968863043e46a2432c14f029a0884662486380da01ac8d24861804e006410182d1085e183418e485f8ada01bc42f814d1af608846cf485f80de01b468087018442342a12bc86718fe053412b42d1804e0064380806f00d6031c06b82d103fa240242dce990a16473a380c42f0e020c7406a80c7039a21840e2470180de01ac06b80c705ae4604480456d985223043808e99085e30a442f88ab0d92182c8c58865059615b44354701885e30a49bd88650e02218c35886c110b51c0638081d891832394460470190d622ac38082cb01ae031c16b8c29233e21942b6885e8e031c042174d2f890a0fc2695c51108992ff6038806f00d62ff42488bf49a43190c7294c29863a10ba42dc0d701aa0ddc2df80d90cae22ac435885b0be619241a98e1897f70f0c909494180de01ac115821f17f524de307890091e31b5ca0248dd89f21fca434c34b014e191414648618696)) (q (ReplayFast.packedGroup 6 0x4e7299dc02506111e0e06f87828427084c18751bb8d1a46ec2704a2b8d1a28aa939cb97255e452493942a18542106ca00533189ba420c944532f803a04ac6645273a4e60c12482c695120908461089210a64314d461e531f8c622c7298dc251182d45f6929917ca62735b41788322a62329d453891c314c94c2e20b841b0b09117e418870b10561ecc22f53058c6219b26c3c6310c66284a610cd87184208ac6e95303893a12a485748a1888a1d2c0e98c0109520374450475f8686092c3af52f3a36a016438152ed835e0382973c4450e9630047a5849d1fb9117e22f82050cf9378e8a482111bc53a4e7499176a5c31b6491452d5a2924d424fbcf1b10521a6c36a89f7147a2c724fbcb4913ee203c4f952c189f64bca95ecbef08fd4ad695a8692a56f022c04380c501a2529295ac1f11155404e20f847e9e0745b48134c0d9e06404a5facd6317ea087c6064a37859628da958c43f01c12db69698b6ca55b18cc94e52a184b605ba5b6cb2f0c4d2bde417934485b3015c16c4a37858a28da4cdc239086a3fda356c6ad1335266634686228d5b13fc27c89988d571aac57386a915ed1aae35586ad16d948be31d8219245e43fa94ec2c518894a6e2f88e7e941318cc3188a3e940b281450440ad999202b49ab4bfd97fa11ea3fcc7f90e094a5e9c98c58a4ff0adc93f43c1878200da947c3e1216d48de31286270b3a11327a3d1b500aa1c0a3f4c78f0fd203347a350878b0e421a569d23706710f066db83c0949f2b4c52747438bba1d0c01b527fa5024fb42944f218c0a3c8292dc67724b5473e2c3912c960712a46004969a39e11da192c325160638ca056c05901592596319862f146525864b2896112d12c0e11c81511605293e5ab8639149d49d62cb91011c9a179a1bbc33706ee0cdc0d6833c949b18cc3178a4ca4df015409946118b3e1774308808b1b3d39064718db70a5102b666480ad01923902921c165099e112c2964b1981be4a3a579c59d0e871d0c920496596322ce41a78af28c23177430e861101a2490a3b1c9650ec60d649d68afe97131b549a543f787ee2e221e0c44b078149b61db83f9180144b631e901b225a188a8cdd19b1bd5499e25c863d08fd498e318862f16a9497e37986ce968f14dc5a3525b8d2e4a72925c0332495493e2eb86249e8f0ffc2154b7d9e8e2df2129c2532421492e225949c96df15545b746698d4619a2921c59d1b3e39e432b52418886406a714c4a10c4d2dfe9a7852896df1d447064b1b8db22c6a51ec6330c6218bc51e43f787ee2dfc29e8b6e97130fdc5c44b818c5a48425aece290ea32d743a88b810a7a2dc291cc53d16892efe2218ff6977b2ef410f8bbe8363163c0d8485183ee214291bd175060948d631e847ca45f50744b188c891d71bd447552279b5a05346865221a442170c2e28dfea443369c2e08db2a42301d431251af81fe4fe2896c2b104a5367e3128627011a17725f3cd9f235e2f9c1128d7a9b3f367c8968d66985f36446f0822b185d0bb66f68d2d05da36ba905c0cb01b6071a7b6cf6d038d482601e803b0005481e09a8af0a40b0404260520187d604ac85b4805900a1aea501c5350a6214e450151a992fa14c44c049e393c614e48d449f7961a14e44fb50f793e214cc55449fd8a6614c44fe4599a1ee166467250678d3e13e483351ff8c6a30f28fdd2d308ed2b769898adc8cf71aec415882d0ffa19ea8a9c08b010e454a8e8c12323a147e681e83e5292607ec00c51f18116021c14551ef8a6a2c72794c34f1e2d23368b088cc94132dcc2998a0893c7278c29889e69d7f3afc79492eca3cb1be472951e18df23f2a59fc539167d473e969842aa39b0d0c1728247067a096c3f551c984720c8a8e2c035043147061628a2ca37b40f478f91bb825604a466a51b9841a2a028cfc2251b91458e8d98c11025d40660fb8a10994f329c4344acba2c62ac20adc143028a04640ad49fba33e27ea153c2a715953c963528f24925f1a8c4974d3b81ca34ea2f6c6750bd9386627c8e18808b06b402248678686219a773c1011dcd147e040851e99d7132c9814c6b8a5e33aa4cac4d513291d7e3af862486070c44181467b8d2e19ea0bec53702f90cbe1978c6a989b180493647e783361f9a3acc6070eb124be3008c4c8db7190480c45ed8db617b2494c455125d20f60a7883c8a9f12442a7416b925205aa8dac63f292933be31d93c285d318fc17444618c7211823b8c77119dd326698f8c98a35314cc5444b4da5ce2d324cfc99f1731281629785371409462e8ff9238a1971b8437182849b43059486542d984ee0b62623c4c50a8a311a5a4d18b0a722d221e4c6411b41005e00b87a50791467e29789fc93e72b7c29c89f2a33b1a7c3508ae4a337348c0a68c189e0f06b4783500387b211fa7d4c5e92482179c200938c96c70f8402d84e296b304b401b83cf00312b165ac90029447288c56249bb88120f022fac5f513750fde1fb853f16c52c3e7d48f6293372c3c27e899a991f0d0464748dba412236a83dc3e520f5433e8678284a31f5064426518b940a14c44ff4b498a662d228c2cdb702ce14b28c0ca7d0a6a29da8bec3d7180545be8a4916e8ccb14dc332507b8be219048879455025241ea387c5350e1e3c228b8c6f71ca14566a5081b1221d2ebe06f83fe83631a1c347868d175e) (q (ReplayFast.packedGroup 6 0x7cc35d882b0ffa35842c685ad13c60f0c86484f7250a2a4a47dc603148230dc54592cb14aa1a842c581f30d2a17b435d882b10521f6c95f8e3d142618fc75f85970c5e392c525867f0496074c45d84351526191c47d8b1325fa2a241a682bb0896174402b87709d7f29042c581f314aa1a8435d882b0ffa44845474c378c0618bc5208a550d42162c0f98e490786162c0f992f90b1a278c9638c37216d290630286350b1607cc2c68539148227c261bcf9102592c6e21a88fa9483162c0f986351e3620ac3fe85ad0786452c76492ca8b17035c520858b1519290606b858b2592035c2c586050c6230f455b49ff90aa49ea33ac6d51635162e2c58a930b16083c33a893714ee181450987559e3619ee95988348ceb083c302858b14ee3e1c533458b8cf627fc16f858b0a7218d430289f12596278c78d84c910561ff4a01895d0b4e390c2c386b32189162e3028635187a27c433b83c30b161b5c33a8aa90d76132486490b7105620cc8b284f702461d543fb8ebf156127fe4ff86050c6a290461b85391f0e27c261bc6d9187a162a520c9df1fde29d24ffc20f0c6a18144f08a650a721b6458e869f14f11cfe3248c368cf719ec77b89ff0c06278c52a86a10d7620a441a879b1526203c1a98a67268224dc509467b9dee27fc301820f14aa1a8435d882b106a1e6c7a08a410e0647cc07a82bb0e7e19ec1be4a418c06284c99f8a409e83035c34a8d6114953bde4ff820f14ed27fe4ff85391dee180c4f189dd13e23c6c1a98829106a203c3cd89df268224dc4eb49ff8c6a180c2c68c3d0c6a180c4ff893711513bde1078ef70a72278277bcef70d4218d4301820f0b1a2c740fb86d9142224dc5324ef7841e294a76bc239138519ee1a68f968cef1a5433d86770cea4552764c5092192278a4ffc69514ea48ec4f889ff0d7539de16f90c49ac318bc6b04851858a2142729d2fb232a12b429d92229c872a3c29c89ec9ac318c45464c378bee30da69cc4c9249527ee50189fa90bf007442f4bd38c762f4a4fec52f13f934de2ce924099673b248864ca387ca4562332c6a50cc9318e318930e8b9f1acc2e74c158d2e414244dc6a511352656094899491c714cc72140d980aa036242fc0cf2309035602a80d490af238c42b484990be21225e9c0df20a92ede3528cb29687033469b432f81120cba527cd611d6d292e8a78a66948307dc2c649ff8a723bda4edc4f924491d7631f91f30e063b5c04380a10eba0d8c823868f0bba05848534937849646d49798f47003a008485b89130d1e4a84853491383a6411c22645a98d361b5498f420f841e035c55b8a930c0616a4558898b09fe1afc459c8330fee24f2327d067153d162e92e8b1c84d730542ae423b8c1e10b2107c0d70d6e437c1078913041e162c13585a904762a2c459863f1dae3c6c4148e3d068e035c35b91f3050a0a345338249014222ac49b864f13b6191c30f8ef128b64e6454449db8b2e4294019904f18221e4400c49379e3620a471e8a551e462a1a11dc20f0b52162c13580d70476244e31f902c8ebb092c4338bdb1f2e128c651423b8c7e394c4898ed7068e47cc142828d048a092405088ab04761d74323861f072214ec2938bf28ebb1adc3278597214a413c22381b701c1193e76f9149126d08ee31a941d0c9e191c3249321155a08ec2cb85ef0bce413c2078bd28c9f3c6c418870b0cfa0dcc536835914b516a697c820e84d74be496583470b523c6c418870b10561a6c7e2862f14ce47cc12582bb04d516a696591fe84d709ac6228649151d162e302820f01ae3c6c41588310f661c2c54692f915560d1c31f86310cda12bc33e82bb25f6191c1468ab3209e023c21a8e38841f035c4ff820f149e181454988a90b162ac429a858d8bda496c58e458b8382035c4ff820f0c0a22a42f68a93149e1a544f885391cee14e42f685a90cee318a107c9db0c0a3c6c418876710561ff434d89ff05d6290431b8a4b168607dc452921d1c96162c2c682c5281e193c7a08237041e01048c6875c968718dc3028f1b10561ff44529329144e11649064a278c0a3c6c513882a949707044ff8a410c0a3c6c41587fd0daa4d52520c6051e3620b436a8695142618d45208d39143129060e08a130c6a18149a44a278daa4afa4ffc0d7156e181406b89ff147a07045469321155527fe06b86050d361b5451e92c91639276e30289da935f26bc4ff92c11685276e06b89db144e293c5108ab126a220c4549870b13ed289e06b89db144e1a6c78d88290f9a4cfc52581f71c9619fc5208b3f951629545438bb712f9290634d8a271e3620ac99f88290f9a1b548f786d514b62cfc9948a97130609d472c8a6d14822a8259fd2cb257d292e50980d713b6289c99f869b0daa47bc50c4a41899206dc0b28b7e944f2adc546869b0daa289c31c91ef1555289e5258535269d27de162866c93b727dc35b935b0632070445480d7149e276c057934b18f5276e2f689db144e2cfc520535b93ee035c55b5351a4761aea4fbc1c126a23c6c41587fd0daa035c4fb9355914a0f0c28490c913c64afa9a8c1c101ae286c99f9348a69f28f461e534b93e2024c5495349987a275c29c8a1293ef27dc9a4862d11714d269648c3ca67f18dc31a8a12a2c345842648ce49fcb0b7c7f283389bc7378c8b7409981d2026299ec55d0402) (ReplayFast.packedGroup 6 0x420c26e8cd10259081e3588207060944a60fb8970999f0894667430385be0d8418192aea24315cc6754c6389f6318a88fc1290f014436095911f09c143de8c393369fbb45d45bf44b58c7a033421f84b51fb90f761ee80a3126543ce095928ea1471a3434893c6878342dc09581290bba0f0282ac4432091414634b862f1f21404e9c48c0307ce04ac2714ffb8daa4f8a7eac2df20c931e636a8c789f231aa43248f908267015c0994f918a822e225aed17909b5280e2aa8b5c93f7280c4fd4f8789922dfa7b1c63d213a11144cf4f47918614bc45f4b4785be0d845cb92af02ba058499b91490d66165c99d49fd888a3a5c499912d003e04ca4fdc9fb13fa2d1a7a0c43f03dd3cbe323904e816f367c31484a3016d3966a3d91ac9ca709244314247848e517271bc0a1265d38d605283dd211d10f69fa843d01c133468948cd09adb3ae47ea90d2962b51fc58a4b3f868a18f492b83d314a12c0e371931487a718f41e9844308ed0c5e58184f7062e18f459f816a9853028c92c4b03862e18f40b58b03014e30861ec848e96070c5c2848b02967f0f64869818b091d2c0e35b824d06360b4c18b863d0b4217fc70784b916063b7c8094b0383fe3082437c24910dd267e5818622862f17fc18b493d888600da18bc24d02d61adc18b886b8c7a479218bc80f049a18f40b586b723c2093435b85a103fe0c5c2aa886b17e607dc6c4486b92e228444cf8a1890c74e8c42b467f897602722abc5ef081e179a126c5ff049913b631e843f093a11da126c67f07b2093212ec1f31c9109360b581bd036e19fc1268645209246cc9fb84971a3a31fc12288e8849b05ac33f83490b42093431e8387180a0974346859d251a294212ec63d070e301449e424d8cfe0f6412e867f02d607040de81b70692168443584e109da1a342668cc90146006431e886308ee10fc070824d1b3e155c0ff917890d7097433f816b038206f40db81290256062c31e8743246a24cc23f8d1d10d6093457d8d9e90d7298c350886a87f70fec9364b0f8c7a2234205927495f7191c5f9839090d72c54558886b0a5e2aa252fc8ab0f0124f635b8319037a06dc0ff863d235e24f452f91dd0c1e513a532d1f52202094401b4a5f9de224f631e91010c46093c95848638c7a391c80d912d0c46093424e8ef10cad19fe33f85a113ae4be49944801806a499233fc20f14be05ac1a481f30d7e18bc40086810cfe20a43e68863167e2a4a431c16b0d7e20cc3fb88290f9a1dfc49e8ab114b6260c54b82751cb23a9c5368aa1069a218a52fc5a125f2275a528cf471851218e0b288630256447c85b4a41a1da051c173919693ff105c21084da93af07fc10748fb9d7614244074325864a23ec3a5416b8bfe05aa47dc78b0c8e27fa0b5c16b11f6290452f86a10d7620d43cd88291c7a20b434b89d714ca2a143178a511442212455490f728bd294635d88310e1620ac3fe863d1e163cbc71a8647088a12b43a58a5108ed299635086bb106a1e6c4148e3d0c7a2bec125862f187a14cc532938106a60aec589946523e52bee35086bb106a1e6c4148e3d0c5e30f42998a6524624e0493d853b058e191c89a8a1694cb29ec22284c9210230dc29d8597232a2a024ebc9e113e24e0493d91c3058e191c4f688bb13ad297e47d86972476298c4ee86bb0daa18bc414882d0e0a38f42998e530b2e297a528c3c31c6d29060b588fb24761aec4158829106a20b43c38e3d0f3629445208a65162a3ca434b8a6b13be18bc7fd4a65888a0c9453a93911ada4c42520ca8514ca3d8c5878a4102a22bea528c16b24761aec4148e3d105623ec5298a6314a20d448d883731f8a14ec32391351e812c3e5878a849e8f094464c4f2f8d7620ac87b8f2e9e8327742998a589e5f4afc77bc6d7155105ae2ff816a90bf165c31e88491d7e11147758f6700160554124803710be3bc45f790a282d705ac77b92f911f61a5c4f8923b156214dc35d862f1056453c53a8849229a2aa277bcef702d63cba764d2db1d913cbe47d8697156227c451093510c6614dc41594910cee1b5c1e18aa912663a5c93790b69def23ec0b5863d117223ec91d8a750db21aec435882b21ee1ff4264844512ce52741e18031239e484a764c697162a1efa75fc0a507ba24ca6b6c64700152fee32388ba909311140e988670d1a2122525c24b20ca411c8798362901f111431e84c907b2420491981af225d05ae0b5880f1e3620ac36a86970c5e4b6c3df416b91f63c6c4148e3d10561ff434d844502d613248408c370a76161c7548391069a191c7cb8bfb12cd05ae47d816b0b2e392a0b5c8fb088a18f478d88291c7a20ac3fe869b25ce1a342c3859d0b3e427429d8ea9069a3cbc36e85a70786259c91a84e1068201540b5480f8daa3c6c41586970c5e1efc47d880f0b2e292c6b685331d7e29047258a6a9d7f23ec729ca591c97132461b4d6d91f6277452089de986f1d2c84e86472765290678d882b0f0e35b4191864704724402407c6d51e3620ac34b862f0f7e23ec37b8a4b148214cc61b8f1b1052392c552880f14e1392e78d88291c7a20c43858e52986f3c6c4148e3d11f6297e52c8a5f232a1324a444a4b8c7a22e2520c9dd13da48fc4ef48fb8b4223ea1bbc24b117619541bb457189fe15c2509c24b02f923ee3018a4111f629dc52a86a10b16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f142588ec708b610146d24fcf97e200ec0318d9900fe04046d5848701c6032c22a80990962095412c87c52312365478680c3224634fc1998da29ec7477c69f4f0f97ae3bc612c8e778c3e3652730cd3f22ea3432729c84b19ad364e26c8cd69a7b43fc9a34cd58d2e43423b4c2c503ee1da2437c0a71266310c22286450e96403c313868d0d1e1a1c122923310de0ecc0084c4382c613449194c3f8c7e0d2c1468fcf0142394a1f4c1370b22055412490a907d236da460c1ff05a635fa090cdf311c231c47ca812090df04bc460852687ab2fbc09483d50b224954a4b926d10de00da1eac3d520a92fbea4b91f897871644a308643205a06f40db886911d216cc12290491a3a46ca12dc02904b52e5e1128bc2968f4f6c8674b3f863a428a0dac165036a41fa569c6e10696026ca3a432f868e41941258f9710ce34dc19d84a31cc20cba563c3470c7e092c7cb886709463d2c73090ce940719145f7925722c521ce31f906504961a3c90848518daa1a5c42847ef8a7a14bc43947eb89f61fba30acac7062e28a22e5c70117cd157e2a092911e1114664da84af139d0e56291910286c3007c811430599aa5282181c5110aa905ee4cf852680f72e5c128817b00f60d0431d86e705be419c1b0834105be0e7c569407b8a3251fc0ff820f0c7a0c0c0bd860f06822e5c12882df20ce093c48192af06c2157c182830f23b20e54343807b003a044491f890080f73d8c0ff860f0b9605bc06e865714ca240403d8f0e8b974a345329241167d157e8ba92ae8a330d045cb825105be05ec83385190abe0e7c373455f86c205ec1a08b9704a20b7c833851925421a24957824f120651fc181863b0c2a186431e85cb0fd6157c62785268fd7068c3f585270aa2070c07047eb8fd642e22e5c303290207042afc1ff0c1e51242af85550ea2280c6de8d93157222a42e485ca8a330d841a082df15a50b4609588aa82f70b4473b836102f60e7c81f417ba55e0b7c0bd86e1209e240c0ae81bd1de10b4695781a31cee165c35982df204a07041a092af03462e5c168817b1cee165c3598b97049e094416f89030d26155445583e10256138c28c8a07837a038228cc3fd22be1084255417b972e0d0430c86e7172e187c30c84351cee165c35992af02a2094416f890328fe0c0c37b86931a7a130c08f8037168e05bc06e83bd02f6181428c882b0fb64b6c28d8a07155230fc5234a078a362aa44e392470c66290c7cf88dc8a333c6c83b86be82f71d445038aaf154e05ec02b8c43250e293415f417b8a3205ec091927307ce13dc23f84ad213505ee3f1875b02f627ba5a3c39f168d4a8ea268a1e9cef165c3598e76a4e749cc26e4bbf8d5e4c22525c63326bd096e2c8925506862124125906d03a62efc64c8be52916429c525825b06ee38ec7ce475f8c861644014824b01821d7c0aa92f29b6b36d44cb52a186823f9616f92d51fc94a664008912a51f18149565007a70a401a93ac4c90d1a3b0c30586e124d2397c827526f859649ba939c4cd0d1a138c1f38a649943182c65042138d221a24109526f858a28ca650d26f0996132434686891d3245a40e4850d0d96138c37086e31942528c226862907c24c6a937d37b263949b60fd81f9006d499618986b106394826904807898931504624526181e60e028d3c069010a122c77c50198dc211fa7efd01914fd378637186e105a63ccc5e0828a9bb713247fe8cd1006e100c99940ad9d6e137427184cd01592df69468f9c958b2df45628b6a920b1b544824db989f24a623fcc62f0ff1368631e88a125cd358e853868f03a52c4e3408ed71625229642a899688bb3fdc5e9912284d31a5c31c87fd0eee1efc452845d04d1346e28490d28e9f1d3c6d04cfd97c64df48fe4bf581ce3f7a108d14904220d7a5f1c48308a220fa198c33121f52b0639d87b909de124456091d695ef09fc57b4b7d958a2df25e3cbc71bc12f2616282cb12e52f1e6ed8d1f09ce346a380c70119fa2f1c10f8bf509d62f225e3cbe309d62f1a67ecd630456089467e4d77a2d23d2c9308656998f053c8d3814d198d2f2e6c88de1043e36e2380cd7709d634043808bca877710ac2c284a50775470616591c09ee7037c7b94b85970a064a92fcf3317d54976a0e8765050510be324842ea4b734f42264d7797ea35da92cc6b124bd493e03180691839492e371819303464fba920c49d0cad48fe4558019083a1372851c6892145484e26a84d7085547fea0984dc971f369c2488dae86e718141b9429980ce0a622afc55f171d47be2ca8b8d22c9473e30492d307f62cbc850429983ae0a643b640278516009c14651b587be46ec2db51af8a1a3ad2833d149163e0cda5efc1fb07d203022cac6430b2a07e42dd4b8d8d1a494c4554aeb8daa419c57584f90cb64b0a5c2c1a317d52da63518bde8abf2e149518b5516d2498c5c684af0a824c0225ac4b90a12488c82b84b50abd463e9699080a31b463c37651858c7645c22b2d2fb0aca46528bcc633143d45662c89210974313248ac4b9f97422e7a8acd2c725ed43662a0856b21b246528aac49f181d453e0ef835e86030b7c1808338a29b165c726924ea17751243078d7e86f31a5c1bc47ef9e921fbc85d503fa4e61acc81f51358daa4aa2769c1f7142d2dde5bb8ed3227e0c24897c0db028144b634882e105c6) (ReplayFast.packedGroup 6 0x6c064802b037603d437b827f23da09f48c440f5a09a3ee477e402b80363b7c0158da7008a03240e381a51a1a06a46d784ef034634fc04081a71b46065400281c924161214034801b17e203b40a48cd719e6366433182951b663be432b87ab22cd03260158da7090a01a400d804502ea062c0c28cd71a7e04240648bf1029234340d280f5039a097c0a290a309c109be0d2826e852306940cd8daf04df3d7c08d8fdd0aa9097e5f880ed04be0e1c8168da30dfa365436191890b663ac212fc059008a097a07ac01b0316335c0648bf1029e36b40c780450b021b9c07a8da500b2097e789847521ca462207ac01b030a34fc0c58cd701922fc40a78dad0aee36bc2c0856101ea36a42898cfc81eb006c0c786e701922fc4076818b19ae061469f810902ea00ac6d3848500d211bc30c8af71b2a462437e90111b4503c6251864b1b65032676f801a8057006c76f802a80a701547a9402b803600ac66b8ed903161e440228053034a3bd47d881c680a7006c0158cd703162fc4913840f1b620264782898e80572fc40a4814f1a1a36b47ac8033081e36c40158b2f047d00ae5f881491a1a06940a78dad028a03c42078db12146176c11f401b80a600ac686801b1b4a03245f84053803636940228052805703d40158bf0847f197c6d940f5834a050400e80f4805709bc6d38f5719ae32048ba8d3f02ee08fc0d281410056051400d8da5008a053c6d6841b1b6218141488da904be48842f48ab91cce40ec87b42918bf624a2137cf5719ae006c6d28403080e36b40a78bf084bf0aac2518f94847f006c6d2804500a62fc40618045003636940298bf11b32106c76340c39b5a489c0a78f5719ad006e640845b078612b400d823f01860344808825f1e59030e0e88bf100c6116c80880c304aa410439287cb107e158492f839907420954820871b1b460744148829b04de1b9a148cda301d201fc393819d03323982061d0111b4607445f8806301d201fc022829102ea3fcc38d879d05aa3dbc14782a50e4e030c0ce81991b5e3af46868d3f1b52045c19f90ec852340446d181d117e2018c22d80e900fe011414887c70f8a1ed416a828f0e4e030c0ce81991b5e3af46868d3f127e36a2148c83f0ac23db212fcda30112022c0468c051a7e365423c832111e908fe00d8bf11902366412f87a3003608fc640425f88b61c7c3db881d0cc609646d98d950c3e2fb46d4423f9b322fc422d80471d8e462411f8cd7235a369c7ab840f244d08fe0a781491b5a343411f840f1b4d08fe1d383c70b42486c7ac401b990203d400d8051009e357c66b823f1b621694a27845b008e07447aa845b01d21c7c3e48ff3096205d40bb856107de34fa11fc427082636b43d38da683a312242438db3185a36ba07ac0450fc9005e39691331abe365402585a503aa005a079cedf190103c608c8f5881c7116c7158ff28193489c0a48d92808b315407c8bf101e236b406481d101c6369407980c5019a01140658bb31b3203e45f881011b563a0c5eb871104b21e746ca86631b66187c75e8da881c703cc06280cd008a032c5d98d9901f22fc407a8bd704aa097c12c8d5f1b2a017c90185b301c508f62418da883a3489c0a78e5281e70314066804501962ecc6cc81011b5603cc3f640f581f22fc40788dad244e053c07a8cd681e7113c02281011b5611546d4845b1b4a0ec41ca8d3f286e0e7406280cd01962ecc6cc80f917e203c430f86131b2a0a4412c80f3047e1dbc38a8ec71d06489c82280f58192212a079c31f0642368c1c3927e81e301140668fa48133199c6cc4045820236ac6d780450ace36b407f8d990132369c20780e3820236ac3338db0813304046d58daf095e02646d480c9019603340808dab1276320407f8d9901c6096407a40e38192032c06681011b5624ec64080f917e200ec03180ff1b32159c6d6848701c6207438f87ab1d8e0b0442385431d66106c6d24099820236ac07f8d990192032c066893b190203e45f884870756115416290050e3e1c6c3d5879d129a14f421b4045820236ac6d780451b4e03cc64080f901fe2fc46cc803b01e236a47e782bd013103c607c8bf101fe366407881011b56121c07181d109621f1c38e8ef11039074607f8d9901f22fc403f8069020236ac24380e3019a0324227845b0c3e36946ca90e10522074478087730e6a35040cd8d0d1fea34fa0e8c259052201a411e90f103a200546af8d0b09a241245fa819b033e34fc08b8d0ca0931eac1f88ec709de411473bcf571a1903c66d98e7701e140fe28890e09cef04043318daa8fdb198c6d940f58cc603d2398c61f1b6501166d780450e6103d673b8db2808b01146d487ed01e101160808dab090e03d43e387b50e3a0114078c0ff1b3101160808dab052a0a446d18d9501e232040228da5080a3b1c811c40717e101168fe8ff30a22144c0ba80451a7d03c615d80f10d8604046d584051d7a369207ac1011b56038c258845508a232046d280f5207e3662398c73118ab03cc64047ed820236ac33186671b6643bc6d84731820236ac6d7848701c601fc62a8d0d00ca067c39387310f8a1fb4258844f08b611546d28da91cbe14442a584e9080636b262ac1011b5636bc24380e3019a032c06280f918aa2fc46cc806320463c348ba8d3ea07f199c812c4051b61408e0808dab01c6)) (q (ReplayFast.packedGroup 6 0x1f2c072801b0ac212c424484831b6636a40468f0f03a23662003c047001201143c780f708da113c6d58da90906101c5f880ed047a1f243e387150f6a01e40038438847b011c07b8dab008a1e3c00d856101da08f216ac50900350af6023801b0ac2002402094731ed220fa023c0470316320213cc41917e108f6227846d047a12c2071cd951a763662023cf31008e36940ba801b030606e40e08d3f1cee00240cb80e30af615fc6d78dad20121cf43a4943f0a22144c2ac8da881c72fc4072806300fe36ac0718db104f2071424284051b4d09e65f880090e223a0a0e2c19700121cec3a387271dc6442c147835705d60c7c1b78da281c7065c01d800901ea3a0c22784550e2236a43a3943f0a223f6c11f4047808e03947988bf0808f05d400d8561008e36b40e28423082236ac6d3848501c507160ba800917e240842bf8daa812f1c5474140479cee071427584e91b4e36bc0c18d3f0216065c252801b008e05d413c80970e361d1c0ab82918a223e9a13cc45b0af636aa0e2c01b008e05d400482910f5a1c840e280971b4e113c22b8da91cbe14440c18d3f032e09e2148c0091cf635740c18d3e838b2f3c6668dab027315ec6d740f59d06039480f40c397e2002474186c3131e3c1464040138f721cec1f8801302710106022844f08b61e3c640401b808236b400d8dab018603d46d290c9057a369c19f8291038a320215ec00908262fc4a3987190f960b545f18da925a6397c2ea844f1b66122441f41c5808203d48648da5018636b400d8dab001207146d3841317e251cc38b87d505aa14020e2c0f51b4a01046d6801b1b5600241f68eb308561eb43ea85010ace36bc0d4818b245503d606180411b5a006c6d583d9079e107c2028bf11b4e03d40acc33f00123a0c38b87d50e221cec0ac85011b52159c6d78f57072a071468642919d66011c22d8e58818736c40208dad003636ac004829106420f7c15e84070732030c1fe83a50ace3e8c6d743a5939617fc4e640c39b6236b40048c59252e030c06e8daf109613a468643999cda005c94b918e857b01046d6801b1b5600246d382bd067f139c2758daf1ec23432190cdad1b5600246d290c90852397c6d48451135a0b562b38e8d1b5d0a466d880411b5a006c6d580091d720f641e486891b4a10cc36882911abe1cb404c42918b4a462c4c44041803636ac02284d909aa3694148844f00823bfc5f8404180120104a3987130f4246b41e283cb1b4e0e941d4840f1b5236c404692d30cbe16946d98d5f2066177c6b542bd935612bc4dc429189b2369400d8dab00120a446d383a7057a0b045f88041234651ca160c0451dfd0af626c82bd1b490a4628684d91b4a0024208840f17e236c402094730e261e8414882bd88b603d2148c009136617fc1e5427b808209bea3984510752468a00dc26f0036432400b401b8036135400b827b2101006e00d80450521005e0048555002d09be00d804504de0a4624b84c084df10645f8801b008a10046d384d91b5a36a41378daf04fb126c260427ba12e40d2137c00909ce056407ac79119010326a4185028037006c06480f51b4e100424c9389008a136c86486890d1a1b3c1ff840b24ee36c47d4802304f63a047e18daf160a09ba13dc6890d9e345472e8daf04df1d4418b8ac4838b357469f40f581920f6407a419589d605667c58e8281eb36b40048da5219239743dd8f571b5e34fc68684e91cfa3332064c44f0012108c26c8bf11b4a01042048da7235a1e9438c8e8300f23204075827b1b31030e4de80538bea26fa00dc6e1089e00241ec8da527ee3d5c686801b084610842048bf11b62369c02091ad0f3e1ee45608bd91b5e08c46d98c2d1b31006e0048ebb1cba005e4db8dae8013005c5f880c30012320400b8bf101ca018c03f801b1b5601142bf8053038e3eac0ca81a7034a36bc6d18d0d0842102420a8db11b4e2e3c6d284ef074e0fc43d58ef9052a0a6c6cc81591319014e00d8dab082a36942048da7074e10846d880230afe0024640801717e2039403f80451d8e36644c6925f2022014c0ac81b71b4634fc14d800d030636cc66b870702920684686826f1b5d014e0118da70012320400b8bf101ca01fc00d8dab24be40440db8da3001a06646d992210546124a00bc01b1b56108c00b8f3119ad00ae096811509b5005e00d8dab0832476a004c01b1b56014c0c5801700122fc421190d28013006c6d5801708d636a4239844f0056014c0c28d3f0316335c08481750292053c6868dad1d3e0a441378387205a36bc6d18d99091a144c14a80eb0011005e029818b19ae005c5f8814f1b5a006c6d5842101920b644c740c9803636ac029818b19ae005c5f8814f1b5a108436140178056014c0c28d3f0102062c66b8109003636ac022804d083210942068da51b62369c03483a7002e3664260849d0cc236ca015c0530316335c00d8dab0afe36b40a7802a80a7006c6d580451dbe2fc406481c70afe36b4913814f00a6335a064cedf17e2018c00d8dab01ee36940ca81a30352069c0d28d3f1b5e368c68680810292335c13d87911b32113c23580eb052a36a41d4848d0e5220e2015cedf17e1006e02280c90056006c07a81c48037006c76f81a517e2142491340f58056032400d8045037603d45f8827d1db24ae466b801d02920504686427d808a) (ReplayFast.packedGroup 6 0x36ac6d28eb328f62722029c0e51b5e36b46d384e7171e00340038cd7002a34fc084800f190200240ba80531b4a11b48ea8dab0ace1f9c20f85111b623f6c91085e9137900360728daf002a34fc0078c811b5a10d40228bf1001a02d40758dab1b32125c235812705b2369c064817528fa0452064c4e7001203dc2c58da501923332072c007001e3204971839d000e137204ac57b098100560078c81011a01140728daf0942148c0d780e1002a05d48ef81710062007408e80ab0152419423782430686233c15488fd2109005604a8dab1b5a003c64080e51b5e128429190e31b4a001c66b8049035e011404680e10012045c6868107220e1ccc39c876b0f721e945e78da71cbe113c1e28015024206147d04121851e0c7c12782411b29045e0728daf035e148c250808d008a045c0b9901d06d64cda072c00f190206140078c81086a02546d580b5017f001c971904c816b2fc4076800c812b02540038eb6812b003c640818511a9003e6d6800719ae02545f880e5001e34fc0bb883c801f025421a81391b5e148c72e8435012a04e46d7852317e236b405a8da7094203940038cd71b56010c0ba8179127e39bc0078d0c816b10d404a81391b5e06a4022854d09422fc40468007076e02d469f8523017e010c0ba8e3b02de05c400e811d049e323c09040b5876e001c66b81770169025604a840d012a101c24f808f1b5a001c66b8dab008605d40bb8d3f02da34340ac8daf1a2e148c9338e6e82b303a424384e902b10256003809523aa138a04acda71b5a001c66b80091b56010c074817502ee05e469f816d1a1a003c8fb8daf0ace0252007c4eb090a001c66b8009008a158404a8daf0a4615342be91df1f420a3c019800f220606747da832d1b4502562758107090a067c56090f5012a1f143e984b10a0a17e42d4416d927e39c48578e6a82732fc4072800c824f001c235818c801b36b46d4800719ae2fc401e8009001a36ac2b3848700f21c4438b87190f721f543e584b1089e04e40938da5199a06346d341398ace36a4004849f1b4e139c28041279b5a00346d5856717e2121c004800719ae00f403c87190f9612c42278eb721c104965f88dad1b56001c66b8009007a01e4388873b19be34340d281cf0f72159c24381251b4e10c427385f11a5e0fd42a58549075a06845b44125808e4092006cdad17e2011424b800d0982125c0038cd7007a0024022844f08d611a4640807901ea1c440ba81770f1a1cec69f8cdf18e2072c686828f06f640b41c3904b1b32368c18f8f0f03420d743748db2801b001c006846709c500365f88125082e1b0c4c7840105b2369c640800d027234fa092c5611b5a001c66b803d0012369403c87110e2e1ee43ea8ccd0a0e369c20586051b61010e0038cd702da001c66b80430012049c5f881251d05049e12c8407024d063675b8e5e824f36ac12c827f1b5a0a9c0038cd7008600246d382bd089e049c39987390e8e1f5c0c68daf09ce159c280418d8762001c66b8395286e34fc2889001033206346d142bd9b5603a40038cd7008600247ba42a79b5603a40038cd7008600246d484551ee909fe13f8bf11b5603a40038cd70086023c0048125241109fe20e82599b56001c66b8043001236947f9871f0e6e08f6093820b800e335c0b6c1070212398205ac08d000e335c02180091d0603d42278e5f072a144405a8d3e82b301fc0038cd700120114083819f1dda0a3c63840b5800e335c0bb81090e221c4c3a3871d016a055a073c00719ae34fc0bb8bf101ca00240228da5204220f46d58dad092e038e2bf84c0816b001c66b8177008a066c0cc8daf1b4612844a2894101c5025608384ef237e475a006c4970ac202340038cd7008a010c2bf81a318e20a3c00680b50342067c6d18d0d055e250408b8d951b320964073809502ea05b41b5814281cf36b4003871f0f563334105400d9b5a01fc24b808d000e05640738d99001a25046d98da30dd2153c105d1d51b490566273849100d23be49ba87ab0a2233342ac8da48273001c66b856102ee04542bf8dac822b001c66b81090922002427387e70a2215646d28053999a4d74883404780460114333865f1b32082c6d94041854e1b0a00dd4731ed22f8a003ce7700a6369c16a8dad008e006c0048041022234fc16080071b56102c06187110e76402409c400785822fc402080531b4e001c6d282bd091240cc6d94041800e369416a80470036011408a8daf0afa06a42bd8dab00823cc45f88321057a320424492ef0f1e36cc13f8ddd16ba036208ac1151a7e0b546d6801b0ac200242748d712011045600382d521921eea029c00705aa36b4023801b0ac2002426d81151eae343427594330fa61ee439d8ac1129a35746d78f631b51001e0298dab08322fc402380f71902001c6d380091d061c5c3ea82d51b5a006c2b08009286639da029c00705aa011c022815907624e246d4905919021154190805317e105666d38047001201140298bf102b21f2438a8e8319020f643c7415981da0b546d684850036158411e84b11902113c0ac40539b4e0b546d6848500361584004833f0a02107c73383df0fa636c43dc805307e9001e8118007080236aa003c0071902006c19084551b52023424f83571b66197c8124357808a10146d886671b320aac07081bb1e650c860048e830e32))) (q (q (ReplayFast.packedGroup 6 0x1161a6835306a225dc7ea89788087163c2db84030eb101064bf89810d1a18f431184351c5e1f74416899d13123a8c29786910d12216419c8301023e29947f283e7239600fe66a8984807b1a7440285cc804725ac3d7401781420a2200acc27044a3762007d415184d00361a991908013212c0a0811b09bd001e16981ff001200341628006801b00240ff82d3063a35cc1658a1080133f7c165800900260032004c00d00120b4c00a8009001e0034317869f2232311424486bb10564a1c169831d2252375c5ce860f084e106c20785bf1812372c6e6924f007e168c1d383f30f5207dc0fa888f0df604c42638d19104645d40868d46802b0c7489484fd1ba5004e0fb8a14801b0b4c937800d0026183c2df81ff063a261400a8c09029a053c68c8f5719c5005620f8425082635cc6e58dd11b9a012c574813b074e32543d48fe92645004e937800f05a6004a006d26f001e0b4c006860f00270c746eb400da4de003c00682d30b7e0c746eb8dd30836103c2108dcb1b9a374402583a702763f9c3d4400da4de07fc006400f8c0a0022006c2d3000d002616981ff146e4a8c003c31d1ae5000600080091b5d000600a8da5000210046d5800d1b52001c22a8c8100b2113c6ba8d3f001e2fc407680130a260492004c0151b4a00042008dab080a36c40d48046800f00240078bf1000e335c01e8001002a36942008dab01da01e438c87cb001a36a424184051b62004c6d684b10ace36bc0d48022802b001c66b800f17e200f4000800d1b5200241378dab0932102c6d8822f1abe00543898e8301863204361818f20560b647de90fc802b001c66b8009001e2fc40068da90752000401e826f1b56102c6d8822f1abe01143d08edd078a113c22b8c81070205d40c28041220d004e0078bf1000200346d480090812100c6d5827b1b49003e0008407001e001c271400f8822000600a800f000206940228509038d003e00081a5001a36a40038cd7001205d40078bf1007a00547ac820b22ea046c69f80130aee15fc6d78dab0336144c0768d10802b00040d28007028a428c26e401396fe005a007d0290003369c0228d0d001e000427784eb1b5e36b47d581751dbe32042118042800300346d48da7000225340068da90756122c8e3400f9a1a369c0068da9000e335c0048bf1007a003c026894c801f00545f880011a1a369c27784eb1b5e36b40038cd7007a00346d48da70756122c00480131b5603b400780788027369c0068da900123974009851108e23b1464080970f6d00560038cd717e23434083800d1b52369c24580091b4a00540248daf09d606a46d6857700a640d46d54053801a36a4004827a802715dc022827c8003001c66b8d0d020e00346d48da709160024022844f000236ac0098da5002a36bc24d8094809301247ff804d8f5a1ec473d871910ba40e2009cd0d000236ac6d38013190209e40068da9001210540ca8dac802734340008dab001a36a46d3848b000e335c00480f7030a34fc0cb804d1b3210645f8803d01d6004c20a8dac802713ac03c80130e21013607b80591fa240aa000c44f000e335c083800d1b52369c1d58069010a0024022845508a232046d280591b3a45146ba81751a7e065c02680ed01de2fc46cc841d04da09dc6d68d951abe13ac00081d50dfd01360cb800719ae041c6d3800d1b52013439e8eef0e92469c0ab828f0a2636bc0d4893b095236cc14b829d1b3209b46ca404d832e001c66b8107001a36a46d3848b00d20214004903923ae13ac6d78dad035210745f8803d00f2097c0e287108083042469f402380460114333865f1b3241746d9400fa3ce1c42006c00d008a0134640800f092e11ac071400f801e36940468009008a36ac0298bf100c603b4a39871100ca369c24f804101c2153463881a71b5e34fc6d184871e1a0a8c398829a80830114004808d001a36ac02980651b4e127c969840f008234340078da517e251cc38a80db1b562fc40768063008a02d46d1819d013207445e090f91b2902666d880991b5502d66d88dab056e08fa020c1a5028a01047ca40658012003c6d2805317e251cc38887b90e2a03b4031800d027601946869175034a34fc04080b5033636bc2508fa4816b121404680451df20a3c07880e080cb1214006820b0012003c6d2805317e251cc388873b0e2a03b4031804523ae36bc2bb91f70a9a34fc1478081032e3be2029c0f3009b001c006800f19ae013469f81770086108c5f88da50092002407a844f01cd01360078da5001a001c66b800922ea343408381051b5e01340298da7171e0052029c4090019013600691751a1a04146d7819f000e335c083806500fe003c6d28009008a36ac02180e902ea01342438da7093e31c4208840f051e3b6c061404d890a00568eb84ef0e8a1ec47ff400f801a001c66b8009001e32042018da7002a36ac02180e902ee34fc20e8bf124121c448ba8d0d158204146d74015882a0032007c00d000e335c004804508da01640558175001e2fc401e84151b5603b403c87131dba08f2007c41d001b001c0078c81009a00346d2846d031900360298175001a005469f80e51b5e001c66b8109001e32046d68009220e1ccc39d8cdf1d963432029c00f190202fc006404d801e3204006804d01ca36bc6d6800719ae01146d384e700a602ac227846b08da) (ReplayFast.packedGroup 6 0x204c1928aa0838b067c55685970c5e06bc52d8ab114fa010c0e28239049629b419183250f1621545f98f10838b51b447486470576206c93d41af9562067c5568a7d02b206bc3239277155618bc2b641b1836229f20d7c19f155a165c53e80431176403c036874b14da08e455081af03631e1c3ca8f16835f067c55686b314fa010c4618327138605440a982db13d21a4c1a580a705a2064a0cfc5fb0b7e29f4558819f155e4b5c41488351c7a1e6c0d78a5b24f648c4323853b03624f4453641b1808618fc125872b1f2e41b45558b190d1a05ac18b9099246d06be2df819f155e4b5c4148e3d035d067e5588a7d033e296c8e1884f0ffe32cc39f8aaa835f2ac40ac9130833f2ac453e83b502b3010c1a68fd51595010e0218aad156205645578a190e5e32cc555404382b22abc021819f0c1628c455582d3290e07fc70e419f82b24684557404382b22abc0cf83110085067e0ac887b155d010e0ac8aaf0dea1abc7608a5b007e2a5c09a8a1902b22abc16286c900862aaca4381ff0c0234246bf8f6f0289010e364863b0085066e35d882b10621ddc38581999c5a0bc4785415982b22ab434e8a19156219242fc92ac832f0564126807b02ad056650c82f71556056452d824d0d4229f455883530e11056617b86b714322aac31b8159000d06561e888de82f329b40bc860515623c6c4148e3d10561f6c2c788c30dba18c454583d524aa0fa44f48aa102a6065457d91f4832b163c67284c317e6145a0bcc60515623c6c415858f14da1a54461817913d23fbc89d8a8b15422f7c7759493214905e61ea80d703f607e43028ab11e3620a471e88c302f2218c6db853b1f3a46dc32393ce82f32a2c3028ab11e3620b434a8178831b29b435d88291c7a20ac4168695155a2ac48ca853b031a164406b81f903f6063c4f483d510c605e4545418f8d2a3fbc89d8a8b1c962a820c6c631151616445e18da117e5055e556860525ae20ac418870b0c5e1adc0ab83c302da29b434a818d13d244ec4b38aa0831b3c540f986b702ae0f0c0b68605194e52120bbc6b70c5e056431786051e3620a471e86b70692230c090859702ee2a8471b8a9725fe191c8fa900f214905b65578605152e1a7c35d882d151618d434a816d02f323c4550417782da2aba0b7c4451fae37d4097416d8c0a2ac40b78aad0b2e392c0b6416f8c0a162478a80450c92087c01e416d899216841dc820f258e080a0accaaf0b4218140ac816d155a1acc2cb8ab1184a392c107416d95562abca438f1482b7132485b893312ce06249194159955e04840ac8aad15622fcc93c41599542181446186b30b2e2ac478d8c3d10524b7c96d8e3d15e62df43488a9725fe191c8808e4d265213ca0abc62f12ba2aba09dc0df089904e636b86df0f163d0c9f090b50a8e07743b6413780ca1d7a092c633173d02561ec84b9012a3b6480c41179e3e0c740d841158bf6375a029c4052191011632485f925f901069038b64807f00fc4c48125130a045c01f8989024a26142278114807f262c01f84ad196626140208983284612bc497897d130e143430583d91d8610cc76f9018808332cc4c2803f095a262c67f853b125e4dec4c3403f807e32cc4c2403f931600fc4c3892f12be4eaca1183c3176100fe305803f0dc23b0a01fc62f0c02262c4bf86a50d5e3a64a118e950c8e165c2f3926913061b5442c904f0c4a0edc0f3941d0a1a014c76191af214a00fc4be86e312f60db41a6804512a2314c0208b0e82630b2c4a54053824a26244c185a1095e00fca118ee9130e3b0c37a897b06a2014c4bc403f807e14d4297897d18a6260201fc97f0dde38f436a8cb3007d04964c581250bfe18bc78d882b0d361b5434b885906f21efc727897d0a5e25b40318980824b262c4c185ff0d6e0494098897b008a1e5a098c6b725f204964c4812512f6181478d882b0ffa25c4098921d130d04c64b885a1049a181478d882b00f625e480585970d6604c48d48c25041d04c631e8e4b130214cc297896d22e2260a092c9890bfe25c43aa898880a72614300812512f60b2c31a81310cda19ac4c1864726f6014a098c6d5102e20644168f1b13124dec1bc8982824f4f6c7cd4125930a4c1c4c4812180f6093208bc97d0c6221644bf869f07be4a6c09091ef12e2045c94e412192fe1a7c4be8983265222cc35c411f87be2454284811b80b600aa08bc98b0c92261c304863b124504564be811524ee261c34e81170d7220c438580d702360f544b886331496483432384ad27b2232208dc97d022a0f6c08b9277130e1a7435c882d0d2a21644b6813713021b5c2998c3512e247bc4bf804b1305045e27b83db24ee190499484b908fe3b7c4b441158bf217fc4c39277130904363448691099a2dda084d3d70b71041e16f8e92820b1a8c3548b7081ef164c2dd40f39b023622078c5390c721c12076cecf1e9a4852075cbbb029a317a074cecf0899039e8cf8c1881cb488430b40e38442249a064c8a9156d030e8948984817f0d8c77040b5a546362a04ecf1d26c6138204ccf1d26c6056a04bd46107ca247c8dd40958a123aec25a407994ae298c2a28a5880cb16440e981f903f65264225803680c713246218e4b251a1772029c8bb000d013625e809c80971a7c1f2929b1c3236e425684351d35012602a8111031204b2023c20d0001)) (q (ReplayFast.packedGroup 6 0x403466c429d9dbe3f64146425f9b76344c0a5814d19c23cc45ff406f84be2a7c37a86cb0d163ad452b820d0b7e17ec324806f069a0d645348ee1232e47a4718815d1b7e3de40e08bf31b79097e3068a990be23ad452b8769053a285203cc6f50da63ad415b80790c1a297203cc2b70582010c0e08eb514c6097c497853b149e01e2160ceb514c6097c32486f514ae1b3c34c8c4d26b10ade12f86f50d9e1a1c47586d31d6a083400089631c620adc372862484bf097c0e086f50d9e1a244758abb13da32cc5598951151e214497c8a1c84bf23ac12f8cb31565097e475825f151e0b0455d86350d2e010c29a803f09f644d212fc6f504bd0b064758a9a857b131414b42b799e21d941d142ad89f62eda154c4f70d6e13fc29a852f09f226ac75d89c6854f17fc55c4061827a331c153814b00c104f609e8bbd0456333a153ccc723490a8e40681fe853b1bd4860408f8a6e150436a808f0c6212bc7558561053a05d4627429d811e113c257829d0c9a19242b085410a6e2eb42b792050fe2126424b87db17522eac49c83ab1f0650c214ec537038b15048ad8f08811f0a8c153829d011e23ec0e2408f9b6a0aa430586af053a18f44498597054e14dc0ba831f0daa0ab4222885f1fae055472689fd0c8e08e42f5840308023c24365847b109a1bd4047877704fe2594519926f04c90ab6154860b0d5e0a742cb82a70a6e150436a85610aaa0adc0a98939222a1f743f18ea30c8e1f3c3c591011cc6179411c82ad07da0ca4792867309ee20ec365865b0cba196437a8de5204e388a15bc60b0d5e0adc27b84fb0d961bd44d242b78c1614dc2a086a50daa0adc15e8aed06b2436a15ec5370a821b546cd42b78a6e1d346cd8b32838b0adc3f892c113a21a5c31781c513890ade15182a70a6e1b543ed827f12722de2154c29d03a20a9c47d82a90fe24b044e986970c5e071455342a983a214dc36a87db04fe24e45bd42a799660a7493b81d115720a8e9ac88530fee4b0401f429d854e0a8c29b81750a821b5414e82a9056e3c44426885304fe1fdc4d742b78a6e150436a82b709f6366c5a98adf0c161d3215bc9b10c161d344c842a98a6e1b541548997164e09fc3f892c113410aa629b86d5109a215413f879b27a22c9a153ccb305470744151829d05ee2ae2151c1d10a6e1b545aa827f0fe24b044d941d18a6e150436a81d115d50a7636a9359109e214c41687f7053a4b044d9853720a205d49ac88530fee32cc4d7429d8d4a13e40e886b88537164403691591e962d1a14bc4fb22fd0a3e0b08d370bba18f464c8f070c4909fe34b8fc8832306447e0427d87aa0fa213dc2cb260909e62f9921d112a292a015c02b09c509be1ac934284bf1b3c3448950804f1b840134137a92e04da05fc903017d005e1a5801684b3258c69e4243a42e4972120c3df23dd08fe1a58e36847b1a1c515422f8b363efa082c69d0209082e99c86aa835b06b419841f581164c6a0eec63f11410756a318ca283a313e433241cfa7ee4af20e2c6d7188d06c636a870e835f18c44fb419f85e64b520c7c63320e9063629a884082f316741fd41778b2e18420b6d3d10f26312a0acc351162501963c38ed680870564021816d155a2034032416d82b2010c0b68aab101a05645578157049905b60b68cb3155d05b60b688311f1105b60cf8aaf02ae296c0328aad02da29b43868ab082db067c5578065155a17e40ac8157049a2aac52d86a11016010c39580290c8e08347c4936910521a043bf82ef069a0cbc563406582b22abc0ab824d1556164452d80430c7e230c302945710561e1c0b688bb0ebe074c12d80651fb6237a0b6cab114da05641268aab2626296a0abcaaf02b2010ca3f860514da055c5568597156205e478d8aab105618bc0b6818f02ee27a20abc60502b2010c2df869d02ae0634555419f82b220340214159956206bc52d86a702b229b45658a7d033e2ab402181b11c6608e4a36864726fd06be0ac8acb03622ac453686d9001a07149658a7d008618fc5458631033e2ab40e789c30ce60b6c33c81af1e5e3b320e7c15915962ac4536800d038a4b2c53e8a8b0c62067c5568043047251b416581310c8e19bc8c841af886a067c55686b302b22ac4536800d038a4b2c4f4859714fa010c34984c3035e191c0368239039e132455041cf82a621dc85a41af82b22b2c53681c513d2067c55681af01be0374224865306ea05c455081531aa506be00684c90779056600681c52596067c5568597151618c4021834320da074c12590471562191c0ac8905155e1abc0d782df258a14941de41af833e2ab42cb804320da191c53e800d151618c40e292cb156205644828aaf0daa074c1a1863f1186296c1bb81af05ce38f466a8aab126e181c1df926c82b32ac453e835302b2296a0e2c19f155a071417b8aaa83970dac7ea41c5838a010c0e3c63f23c9071600688c3033e2ab42cb8a8b0c6229f4357860b0a1a2ac436883130c020b2c0ac912d0d26431493a8bf30c8e1bc20d7cbfb24f50036006819f155a180493b8aaa801b067c5568a7d0086230c55881af14b61a9c0e28aab0b1e0b2c7c0800d0f2a191c3c3825b00da472453641c58c5e1a5c53e8ab1035e296c1a986a70daa067c5568043038a27a40e38a6d1176212432392db1d99071e0cf8aad0b2e18bc34b86d514fa) (q (ReplayFast.packedGroup 6 0x56e0b5824d03ea20ac3ed88290652065c0ad8acd069e26920add05f02b638ba1a7c16b049a07d43e68329032e4d4c53d433f8c6a0ca40cb824d235648f436c8b08865309340cb9317062e05ac0068a2d165a2c8431a8535067e2cac0da8aff0db20ca219fc6d7032e09345968317164214d431a93170653268c27f9062832f0cfc52b833f049a05ac0cb81f500860c5c19487f315b50ca634f8328867f010c0b5824d032e0c5c006833f06ba0d9c4ce88290efe1f341a7824b06ad0d9e1a28a3b049626ac19d84ff069a41e21aec33f062e0d744d584ff250a2d121aec19702d6054419f824d03ea0c5c4ce905f105238f49728b4a86af07d401f9353142d0d3e1a2833b067a0d3416d8ea7007d07d61a2931d03e90cfe35083298a6a17fc25786bb10661fdc2b8803e832f065c194833f14da2afc01f86ad1166395a19fc329032e1b6419f8ae30a6a264c27f8802867f1b640cb86350d42010c29a860316390ca60cb863506521b648d5804286631adc0e34329832e29b44ce84f911650c9e2d082a98d6e001a0cbc3170bfe065c5a08ad916160d3c5cc89aa832f0c5c53383170bfe1a7c35d88350f363ca452a415b82a210d46b140638c7e001a006c063001a18dc12a83170c0a0aa4193807b032e0cc41e183290a5e056c5544331862e181446c82550c6e4bac33b8abb0a5e2aa4264928d0772404c27b86bf10561ff42d3858715e64582193c605001a2a14994867b0d7d0aa6006832713e107d6879924302ca07d45f2833c80c7018c301939680c717fc418870b1056010c00690bf1526402c9828a75058e0484542400d801a018c10782550b4207fa031c00d215a20ac3fe86050c6e018c264812102b6421c61b4063801a093403190ad105618dc03d8ec880c7181434d86d50c6e2c74031800d049a09540cb807b215a20a471e88310e16181431b852f1e8e2bcc31e8565154a1acc5be84c326560aa454a83910fa2191c1f6888c80c7181467c8062801b0cc419f860506ae289c00688af0a5e018c53d43578c0a0cfc34d86d50c6e460458e433f8bfe1d52198c3310d361b5419386370c0a42b458e88291c7a278402189df15f2158c8d84331864e0cc485688350f363cf44f043318bfe18dc0218331005e082435b923d25be18f48f04331855230f2104c3450992490c0b28209221a2f92197c0df1e810cb631e847708fe028c054432783ee0c9a194cc3d06522aa436b864e8653132486484f70d7e20cc3fb8efa864f181431b858d0a6e010a192c36706d10bbe3198a1a8117022c04680d101a6356a16cc23504050b5663f82a285833d7443442b79cea0a12151cf5b051908d601a863f0b3e08d212fc08b00f108d6124807883e300dc5f29468827b427c101412da2de0e3418740ab94de29c44978a748153023449e40798c4a3df4314406fa63a00da02fc05f00a210aa030c1df205d00462fd860113a1000e05480610006432400884e3025639a42aa806e80073ad405580790006258c37a941d0d8225541e792190432086c0f580df218a444a001c0790156107c03080111d6a000c04c84050736172a055c6f509a6137479880a90022018437a84d309ba04a484183cf0156060c0db8b7f206a01ba055c0110dea0d2436586e70d5e1a1c345806100f23ad462c843101be033473c80ab03e24424480406180220d2437a82a300c2136c2da86e680c30a8c00886f50d121b2c2d88e508023004437a8061025a16cc15b412d8022018437a84d309ba0d8441388110b6a435a030c0111966209c27140118022293c054806100dd02ae05586af0bb21b2a027c4e3009e00aa008c0a9002213242aa4011827a000c75a942b01521bd484184dd0ae604b41b08235101a416c12f84dd12aa004410c85cb18a23bfa12fc80d1ede2dfa11ac0a90aa904f62909330815332cc03c839b1d6a000c7db937b046a04f412f80a90582086c10c80df03d63adc17740a9846a02a2160ceb500f2000c37a8fb7073604f42e582b780d607fa12fc0350042200410c8e690b9504f611a83af26f61bd409e4235838201e41cd8eb50dea000c7db937b1e6215cc1b088270432172c4808011081642ba09ec01107fe12dc85740ab8436037c67a40a99856138a037c00300f200fc02184fb07362fcc6174061800601e401f804309f63ad41cd920b1f2639a45f9917b1795004ea0e8765050900462528ff90c1639ca001c0030dea2552001ccb305462a6c03c8eb500de000c1b0821900c232cc01f8fb714ae0834009834707360042009ca99002602ac4858d6680073ad403c806f00c202a4659803f1f6e0e6c1cb8a9b14ae2a1c54c820d0bee000c09e801301560b640a48d04827b01e475a824305aa0b0412f400393ca000c0498a15048604f4670841f084a104c15b40ab94ae2a6c50a8235153102a603c86f5072e3ed2030c06f0dea3ad476f832500c238c410c921704361d9400f80cb01563eec05443258c1a1b2ca38868728c2236c3219401129245741c0406180de018441390d324c10186037806121a601546b642d587360b52030ceb51f6e01bc6ce80791dbe01bc192839b17ce018401f43258ae61fa2190d25114e104f609e8e310432086c1218fb3003e450a177d1dd1c62444a16cc14d029e331216ac06117cd01be03786f512aa2a6a160c41f09c50ade66e800319b6) (ReplayFast.packedGroup 6 0x4e647184c5128502ee05c8081010a41843a98ea3212a22f205cc8d70176020404180b9027241843a98785216a1d5c3e0875b0a6e1b5402c808500fe38e40b18173109223fc2c8927703b905ce47981371249058e34b9244827302e436a8059010a01fc09c8849026e0c5c43f88870d2e18d47428e388273016405c8879017a22043c588a481730cfc456863f0daa234402c80b90686212409b927d1242254c31a88850a721a5c040808500fe208436f87c10eb6118c8e8817e8173229c0408083017102f602c833f0102020c43c90b510f902ee19f88ac815b1424668405991a20cfc0568043115a02f402c88bd1146235c059c3530102021484a8f1927fd016605d80b304a20b7c358807d00b2305c0198a5e80b304e405986b101760d1402c819302c60ccc96283010b2e3f9202cc0bb027202cc16f86b1068a0164271932522ea0ccc18486c704c61b9a0b1c0bb027202cc35883450326328419983010d623f9209cc0bb0166094416f86b100fa0b44095911e816702cc05e81391d9e07fc31d85911f1a01e209cc0bb068a0b7c19b813905ea0cf40b086b100fa058c2ee92b482c702ec1a282df066e02f409c82f5254a01fc041816318ee2fac9f78c8504562ed20b1c08501063b7c05181631b2e301c1108d6e82c7008472f884304c61b9c36386c5254d04e616f8345067a01fc0418185190d02f605d807d041102ee45680810106229c46b80b9a16a1e1c5f040b3831202cc0c3851f00fe02140418c8d017a02e465582811a6502e6042818700fe02cc05d8cbf017202f409c8163197502ee059807f010a061c05e851f228232ac0c480b902e6317409c8cbb017613bc2748cb11972100c65781ad03562b1432191ca835b01fc042808317ee32320d5c07f010a020c64685d5197a169463e9125192e08c42088bb8831302e405e80b3030e04e403f808501be147c0b98c5d19764a046558189094e06e46584189810a01fc65d8163197d061e09c80bd017202cc0c38189069606ac0d6807f0106450464482471e5a23a2123c08300fe06ac0b98c571922397c64581b989de02ea0d6c2ab1eed062605981ab017a0d2c0c48f451eed062603f80b30106324c09c8c91017a02e40b18c88830f04e405e80b9016601fc30f81ad0d621abc1b888cb25a638c40dc818702e606220d6c0bd0172187c0d6908d037243ec8e9829e837304e405e80b90166020403f8c7318ea058c63641ad827202f430f80b3010201fc9f481a318e631d463686e911ad06260c480bb00fe058c65b84ef18c1062603f8cad1952316c2778935128614fc49841638dd202ec4ad853d129d04e605c8554817b02cc05e808100fe020c0ae90cc817b02cc040807f0106433405e813906662fac4744139848e02f409c824f11d20aac7cb4139817a01f40b08a02817b02f405c80b30272069c12581ab035a45a492d85d10d624e0a09cc0b3017202f438180291f2e186c94c40bd816601fc04280830496323205dc90d12860d4447b40b9816601f405b815f039a132405c8527218218fc1a580b702c6032c05d84e1170a2b4c1518d0a81771324293844b0c7e0d2c095885702ee092414592110d5e35aa05cc0b702be31440e640b7a0fa06a47c340b3814e095405980b9017602f40408085010609b40c480b703722444490894714da18c429890b502721e24338906a83730204042807f010648b415287bd1c720c34484418992b606e449640b78696062404d80a100fa429c31f824b0d1e0b9c05b833a84db0624053835d06ce029c0408083036a22b413983691a8a3544138826d055e4fb461f43698102020c257892d11e642d43c58855132e246a139c0a704e612bc496835111e509ce1a58081010a020c6aa8d4504e609b430f86e71a9235643308d4d0d8a355a1b3ce47106e4f7a1aec189014206d44ad8d31122201f4040808314da42d41a8878b10aa4e6c465844b0b2e0d747208db70a76339478888e686bb18fc040808304923a2c6a193ed20f90c36479891d1d4a42d2152c08101061e14152890f129e42d447c42a58f0a3a8c04080850106425428d8683120d06e6040808500fe253c4a18e390fbe3d220c4c189014e01f40cb850d09b902b6a1280ac830f320c66185c9196902b619f86f3010201fc041850f06ba061c0dc9057037e0a9428781bf0de6161427186e500fa021403f808326ae4514a1c8c8d0dca4d5c28780ad07c20f3c1998a508373061c37984bf037215ec18690b12616216a186c08100fe020c152c1d9061a319c30c851e830f4dec2878367096e01f493e86f3010201fc041857b2126061c4728c7318ce147c15782a50c3e31b46348c750dd2227c163891686cf49f41a288cb0de6020403f80830b0a415c0df9093030e319c28f8ddd1c9a31d463285c925a631ba1aec63d0de6424c6104357a16a235a1a7c50b00050cfe46883298a1a000a18bc5370a6a21fa13ac5d7278107d6125863f10ce358c7838626832f1a3426684c9099608d4489823f006d056e1948197049a056c27c84fd134d056e194824d032e0c5c0b5815b164607d419f8535159e29b44d3827516710cfe0ad824d032e0c5c0b58b2303ea4c644148e3d06522c945648afd1e462ca20adc24d032e0c5c53b824d032e4c6402188290f9a05ac1948197049a003419f81f502b62894517935312e5))))) (q (q (q (ReplayFast.packedGroup 6 0x205c30082cb15521b5450b8ed304d105be01e8aa90c922a94305803d1552192455286470c020b2c1bd808102de509445d804314d6312454a416f8b4205fa0b1c09b0e05055e2879110823f32cc01ec11f155200f452c82cb18762a9a01ec03d023e0b2c5538209106a1e6c1be834d04622aa201eca17007a001c553820910621c2c41587770c0a047c06b81f30331047e01e8a7a815b3ff4056403d954e2aa408f803d154a055c553811f0b4202044eb863d22e20db20abc8bf02c62a9c08f824d041220cc3fb86051552020431f92f90b2e055c11f932b152a0e4427c864704c6403c3118a89088642920b1caa70242047e551863b023e5034552411f95462a9c5548649023e1a6c9478a168277164431d8079224604ec22e411f954e0204554918522d63c6c418870b0c8602041ea8aa900862a24257845f0c624bec1e188df1549046e04d81970e06427c16c40ed8b2218ec7fb80790762111c01080ed0181041e1a282df06d60cdc8cb824f02ba0382078c4b3291d02e632386490359020604080b9020e03c42c5811f1545041e04080f1017218145548b5f0daa278c48c8a8881e3058c04a40b981e229ec05c85a1020e0204553937b01e205bc1c187950ffa194205cc11b1552041c55380810ac205cc74c86b10171046e0408aa726f62aa41a9811a82e717c43068173085e2922083caa701e202049bd850f155229ec55286a30c920ed49bf834d06a629ac52c83430d6249640cf810682c738d42848d6c82370ed45524081808602044f38a6b152a023c5544081955202040788a7b17e6464a040c08114b102e66598aec8103279c08d808115521b5407882df117e010c50b8a7b25b602e4125863f154605f40b1408195521b540788aa7008629ec040869719662a8a08dc11b06da03c435b820910561be455486d50236279c41a82df05de091c31680f104fe2ccc5098b7285df30e44fd411b81e21adc37c811b0686430a08dcaa90236291c4ec81d11485046e5548209106a1e6c078811b1e7a27e208dc11b0daa082441586950c66524208dc5a1041220c43858605166218cc17782f881e30dbc1b4811b154e082455486d5105a35e44f38043142e03c404a8a8886df4be41b4804285f30be45ba436d942e0034551436982362a9c554836913cd046e8d78329154e2aa408d89e700860da60e88a9482370da448a83df0a12046c06b436982d62a8a04ac0951a350d9e36a9228867f0bac19f835d82d629fa1abc59f0062094417282e702aa4a7a19fc2eb02d62adc30286a10d7620d43cd8f80865717e46204317a83a51aa186c4a71fe10a9e2f982a681ff03fc7b243098c922bd2180c645014e11041e6847c85eb359413f87948177022c1a1802901750bc6045834301750bbe324934c81e703cc6c6409b813602847ea82df06d6429c82381610bb90a6e1a2874e84c3292c178826084db0b4c6b9419b8c0a4ce414d826d0336083450642e785ca449a05cc25b017102d60ff80b4855718ec45c42a58d2a35843df429f841a298214dc043053614d42978a8f101e2a9214dca1d0c660a6c36a8aba85371a54382882d04110a060a987ea84fb452479a4273981a33ea022c6d7202d00f632485f30b1218bc01e8045043e3c52137c34514a109b68dc8a5281ef0f5c07b42658c5e0bba131d32d2449091e104882b0c0a1a543df8c3d1ded08c610488350f360b2c79c8fd514d50826302939683f707ec06b41dda30a047a02cc0591df106e616282cb1471004e90b8012835b51ac55c41ab8a82010a0c7cb190401062630683db29421a1c3684117822e40f20c3c5fb149505fe76988c082e72de49bd8b7282df0b141658a2e810318cc04041399e3e183a059c04715cd024e70985c51bf5021624d92ec810712bc31880c1241e0f0c2f888ef040a455a040d49126dd01fe2cb815480fb2a444f78093143d016602c807d1056021203ec07d010a016203ec07f010220a471e824b00fa016445b88d70d3e02cc1a683531faa228a040c78700fa02040418357114d01fe3bb807d00fe020c0c7888e817b18f421f84ed0c4502e609b882480fb016403e8085a156487c02c407d915a021402c824d00fa2312059c6ed2262191ca3688ca80fb016412680b304aa225c1a388291c7a01f405c86471146235c13788a7005202ec12d875f2932065493640bb8496096c14d40b9816620ac3c380810106228c46b872b0656229a059c88f0c6620ac3bb807f010602ca042c82b0eee22b403f8083017218bc05988ad111e02ec41580b90c5e016430288291c7a20c438587db0f660204042807f25f2235c45b80430a3a38e49ac88bd116205bc46540bb915a20ac05c888f00f621c44538fc50a6e4be402140b9905623143bb807f010602ec05c888e8177235c41588291c7a1f6c3d9805900fa0204042807f25f2010c71c9095116209f445e4059867e016445640b98c6602ce162826480b30164447807f01060b1c0c7877b0f320e0a02cc0b300b2222c05c894f0102021403f8138816702e445e80b30a66020403f87d90102021428e88b68167016405988850172016444180bd0fc202ea05ec081010a147444040bb91a218fc379878920e602f2059c0b900b20cfc0408085017621f44458883212a02cc3f188750f361e2c05e82df20de419205dc0b90102021403f80bb129e) (ReplayFast.packedGroup 6 0xc64709400d80de1684006406f87b223ec004815b00de41cc83480a524ee0304917831503e6066c00040a5867e28145628aef11ba2b92037c6e30012056c1ec88fb06ae01bc93b80c105e239fc0fe8b6300ae1084801406fa47600f45028ac5231605bc415804b8fb6462c5558e91095a11dc21a92e9153100360048ab524ee48bc18c8ab9053e0002004c0a5001201bc0068c53000d00360258009097200340e4406f801201ba006c009001a01be659831d0219003601e86d7014a012c00482d3097212ec256800703fe528c4a8850d025204ac346869109961f942aa80c301aa060c7ab81cd27ce01bc0d39197042647640f38b8104ae003406494871fbe283c7cf852f06a22e9c755400d8aaa07fc5f98be91b2205346834009814a012c25c84ad235e002408b90d31d763cc401e81ff0aaa003401f92a30ea22fa46c8814d1eae341a006c60500863864006411791f6012c27b8009235e029425c84ad04ca00f436b9287008614bc790803d0a5e1b5c3a88ef2821f0bcc17f400980960f64087800916c6108436d410f87b23f4c21094548013012c25d84b3123e0c943209277014a0f640fe905b1e9a077c182842109b6476400480db22b1043693b804b07b2075421084db021a3f4a052c04b09720294087850d10d60722087c3d900963aec86980a5016e35b426d8055246a10d425c803d098612b45f992db0a2a1f6c3f8856f008502de26d868d0c8a4fdc053834b20263e3c15140a587b219149fb834700f6029472280b7014e404c1d082a2816f0d1c03d80a50c8a434c0878d6d104e015409640a58096043c0528117014e0d1c32283d927ee12e425990b7060243cc05b812902be0b5401b4117814e0d1c322823f205a0b02052c04b09ee043c8d784b911f64b6c58a80a502fe1d42052c3d9009612e48d7810f08420d1c3228e45022e1554052812da05a0a32052c13909aa0f6402591af021e10841a3864527ee448472280a5025a3e74a24413987b2012c25c91af021e13dc20484210c8a4fdc25984ad216e138401e92db162a130c34684cd02721d440cf843508fa02945ac822f180104e610488330fee04e40bfc803158904e62b58042822f209c85b84e10aaa130c34681170c0a2fcc096c39f1c25045e96d803d0c8a1d440cf843508fa09c480d410f809619141ec93f70b2a2e3475c84211cfd012e1ec81390c8a46cc9fb90031dbe02940c8896902fe143401f8509085a44840cc860f0b2a2fbc5ac810f022e0d1c7d781cb070a012c15086870259012e307864523c62fbc0528fad086a46cc1388c0b28860bec74b803d22b20ae4323804b155e00f424a8a9c809708244148e3d0086012ca2d8a9e8397191411e8f1f04e206b69059158822f04e40c8864507b2400c76f89690a1a05fc216860f0a1215e408b4191832200f493b81390c8a400c05283d91f5a10d49fb91b3224200ac286850925b63e742618bf3033f1b5c28a87dd1d4620b41048cd5156906461ec8e9682730f6474b8138818707fc16989b701862f246be413987b218f480184771dbe072c0cf81ad09c21a348808139221e10b40ff92d30bc6428c8f189008273072c1ec81ad09c21a3488084cd0c7a400c76f819f032201ec9fb84770886066409c914d0b9e0e147ac91d882730f640d681cb09c21a34880863d20063b7c0cf819108ee10fc266868d0c7a04e4086914f070a47648978656835b18f48018edf0396067c1ec8477035a2324a358959047506b631e90031dbe0f649fb8477088601540d6842b0a12484c2aa842d0be23e7427b86470396067c21a803d046219fc80a8bf3048e2ae40218a1f153a45e455e852f1f220b145d1424784123b4441587db2576010a118c63d20063b7c1ec93f708ee110c02a81ad24263e747a592ee835b0c34969843309aa3e720cfc3d90c7a11dc22194a312a214343469213033e44020c8c1cb07b218f423b844320063b7c9fb81ad1d72138402a8f9d02fe10b40c88d9f0c4a043c18e823c8323110c1ec863d27ee138402a8f9d22ca186c09c81ff10220d8437c8190835b072c1ec863d08ee110c8018edf0d1a440411884d5035908c631e900307b24fdc11880570032077c59f42318d1a3c7c00341cb839608c41ec84e10d12528c271863d08ee188430f90031dbe01ec7a78e4d1e3e155c0bf823a84630f6427094a30c7a4fdc80182310032001c02b903c8463079c59f41cb8c7a3b6480141ada426067e1868432801b28540068a9883331a444308bf882ff0f6420491fa82fb212c0a084cd09c105ee31f88991faa092c0e588cf1c5105ce0f0807882df424458041678d621b3209bc55302ce390208fd48b02f502664248136810318ec12c8316807b00f4659809902de00f42878003023e4dec59a8aa901021cbca128a2e813300f419481731552155408f803d01022cac5988acd0a82269427d81350a1a026469a417382de047c01e8173235e26920b9caa9023e05f40bf81730a822cc20bfc11f007a46bc595417d9552047c01e817d16560c4443d892f153505f65548555023e00f40b98b3109f61434300892f1c4e182c59a4173a35e00f20b7c11f007a0ca4599411f82de047c551416f955218bc0b79371102a38f40b980431e122a520b9c2cb007a2aa4317816f26e2207c3cd8f3914d602043798e1f15125094317816f26e2)) (q (ReplayFast.packedGroup 6 0x276c58840bf8c0a1a1204fc05b05ee009c3028b170d0901b60138b5716d62e1c96684af0591014e17b802700b61a545148053007a000c0368b49067e2bd456f8ae50c624a4a036c00300a60bdc013805b046a01b451480bf066208d4448863f0b2e188c72f85ef0d1202b2036c597283a085432a806c80a722442cb805302aa3afc04f885e80a70bdc02d80271452014c05fc64706e6009c59d86051ee215b2029c05b0b2e01b4a0e82f700a61a6405f85e9004e1a5406c833f06ba2b0c57a8adf13e618c409840d98b2e18fc311844b201e22446ed40bf8be21aec41a879b01a9014e2cb805b00da50742f385ef0aae014a02dc2f7000602a417b80bf00b60b7c31f8209106a1e6c4ab80d5804e2adc53f93d114dd02fe001805b05be0bdc0138209105602fc33a82a4817f016c170869105ee009c35b92cf017e071c061c2f70151016e17b805b0183000c054c6b713ae001a02dc003015222442cb86b30d26133486284cb010e08d401b858b0766016c85840a985ee000c05440b38686074c12585248153165c35982091056009c862803d169a1b5c152409d82ca01c61a2882f1d1d009e34a80a9041220b401384c900e1021e26484cb0d1a18fc12f8196804f021c2d08027049a056c0b58ffd22ca14241a5809d0786334491d82490b3e0974050c63f050a049c145407180e200f2013c0c10d6e0c7400180b30b16030c8ff8605041202a427083c3010e430495584dd018220b431a86b70d2a0354478803d069618fc1758255004e378c050800104e6371c12488630aea1be206ac0030b161814104882b0ffa02a427083c323d6161c043834b0c7e47c486080c10d660ee4349802705c602841e780368187021c05980030b160d2c31f91f10182181405485a10d6e04ac01f831d01860f0c26c92ab01b2383c06a860e81b313f454d80d587723342061d165010e02cc001858b069618fc8f88163041220ac30280a90c6a010c29a80448183000c10780b3815218d4302820910561ff40f985ad078645942f68379008502a605480870166093431780030c7e022c0cb80c10772083c0f98f15151d03060598087000602a431f808b032e168405fc13d041d02ce00180a9041220ac043812125f2299c9658fc48153000c05980bf14ce000c0548a92817f000c53b40b7a16e00f2059c003150e021c31f80030d3e02cc04580b702d607d4284800d032e137426d9083046a04a460840b7810e18fc1a1808b0496000c2d082df254a429c05b800d023502de001858b223607cc84f8e4907864a2a059c365010d02a656a8208814b3b7c14640a387ba027e1808249188600da04ed151256d025e1248740803b007432284451b6e04dc5fe809f087902563318dd4810f0c9c2d0806f8006275a02ac5270079012e83e803c808b1a543df8c3d27a901060018b6319a200d42cf8172805718b46004019898a3c2488a884d02a21f6c58d8d62801b059412581b517b606f45a183628013198c935400380320034286800312a21a24004815680330034286800300120c4c006850d0006002400c802b06e20f6404e94a30256314c2aa89510d1232cc3ba86d10cfe182c3f28969081602dc061919b27ce35dc3b189611446086c27d80c680570034a51812b0a1a000c4a884cb012a00bc60b4019801a1434001800907b20064189877480330034a5189510d121a34a21805b099a14341b080d907b2013c00180092006006430583131cd90066001835f06263e3c8c4400d801a0f6402080450c8200ac93b8e7f018210848018f4f035900360048045001a056c8ce804111f628148c5803d0dae0f6400c86bd20c620ac316804a8057190402083d909b6434c015868d1735003647d803d001a0104022803f008627bc53982811539011631e8d1b184201542848d6d00830f640208d1b0316499a020c00907b2027447d808709c600fc02080970632109c2aa8bf319d9010647d800d07b2021c27084cd0012155400c806f0692332405384c309c613dc01f803d250e01040ad816f105620cc41687db0fee010c022862d18d50106943803d149a028c536911700822bc47508b8a81471b5c3f78a9c810f003447d80090aaa021c00c80a300dd021e47d8555010e00b400483d9013a00f493b864120f646ec78f820b0d6a19fc18c81df1fb2078c34984d512d212b44a480a50ea22ae45b78d2d1bf613ac05940a58d7620cc3fb803f008614bc2b840a3801223ec00c8555010e18f41ec80a5031606dc74581ce80df0dc4037408787b2021c31e80a8803300643a84087825604a40068087014e1d0a037c31b0c2a37b200cc15b15890036006806f01aa0f6431e867f27ee0d1400484e119d61a3426680a3003203c413782e714ca0d8c78340a387b21384348863d0cfe0d1492b80a30966064c0ae8c71039a093c05f40d587b2003431e93f7025204ac04a901305a200dc22183d30bba26ea054c12b025202a423e409582560f6431e867f27ee0d14004803501e209bc12882e706c60a3a037c00d068a0f6468d84b924ce04a4196804905cd003647d83d9001a142468d809522ca423c8e684cd01b1003631e81c90012003403788fb0ea200fc55a912107b202748348555063234b43008e1301aa1084213901919da015402483871ad1035601f87510aaa013c5b7814d18450296004860f2892) (ReplayFast.packedGroup 6 0x18c431780a107aa005a0a3c03d01361b74318862f0206028400b813907aa010c02988ed013a04ee1a890eb0179007631e84451b423bac7b3801c8273040c05f862f002e096c04d83d5025904863238120826f12bc050412d811e014a00cc12d00a6006404d808f811e02f2096c5910a5e144405f83d5014208d42578197017a049c27b855f040a4c32093d17d09b5006608f824b0c7e02e400c80bc82433c2405e411f8006014c29c80a0803b025c00e8036823714d444d40418d662fe40204117a0fe00f200bc017156902e600b80b8821b005c14f40b5802e02d203ec01700f9042600b8ab8820f005c9514103802e45e2078c017141103b600b926281d3005c52640e1802e28da06cc0171139035600b92dc8187005c50540c1802e24aa05fc01711a502f600b8a9c8167005c57040a9802e28fa050c0171521027e00b8b4e813b005c541409b802e29ca038c01714c101be00b8b7080c7005c5c5405b802e2af202bc017143d014e00b89ee809b005c5004047802e27d2022c33325050106862850919ed00e672a863d011616048094021899200f200bc0170042015c1ea80d703f216440fd94970c7e014c0cb8b91215620ac41987db0fee00e402191b507be33448ff840f264e26541e08435007a4cb47179225150d00e60108017292e0902014c2cb15ad009e257800316a5005e00b80530c0a4b5c41a879b01aa008497c80530c0a4b5c418870b004e000c55b802900863cec5594029804e2a32010c0c10006014c35b80d70042005c76786b5174204ea010c01700ae00a401080c101ae4804001813a80531adc014806f000d00a602b82091056181400b80530c76164406b80031d9e04ec7a68d87099223248ac811f0c8e036c0149185008600e471f90bf008900e61048057230a010c029800310621c2c3028a9b030e19f451d40298c761adc2c880d700a6416c10893a0802f015c00b80d7007218ec1a286e700521644a4b809d1d9e416c038815d008203b4128824f1e9a0f8c45a8051037e160402f886d181d01060148071230a164431d9497068a0f6c05e804d0972123c083924d1e9e0a3a01cc01701ae015ca4b863b008e00f401c84f70081011e00b80d700ae00a404e403980a61adc02b80170052525c01c851100b6035c31d8591229e011c0388003008246d407691cf0d6a10842138319066a1a4c9098001172e338a023c6b700ae005c31d807b23c100e635b8057002e18ec1a2803900f64ea201cc12300a61adc02b8017005218ec06b8591068a009c02384351fee42845e98cef18023d3c7a692410b66120401c805100c643b437386f9073e32748b9803f1a4a052460d4047808e018e02b8017005201c406b40478a221adc02b80170052525c02d863b01ae014c2c8914f068a05440b0815d0dce3b3c37c8393073e01ec0de826f2672051c7ec81090d7a4f4c41584210fb649347fe803f0aaa130c676851b07ee011c56e405b802e035c02b8029292e3dbc7bd85910c764f6c07081031e4e3b5404e805301d2300200bc01700b601bc169405b80a6015c02d80630d6e183c00b81ff0632513a031d41d043233c4a2e4017849618fc02b817500a61adca24860f0116003496b88310ece018c3ae809b11d2005c16c409b83e6092c12a82bb059a09dc119823710e60e243918dc680c71adc0299449004e183c31f805b00ae0d140098315156622241848ad11c2e49245ad405b80ae0d14029807b05be231c031809b00b5018e35b807b00c5026e0da824b02c6026c85392d10ba2058490892491ee6409c0bb8c29246d016e03d82a880af009c02d8ab70daa27ac0298ab300ae082441a879b105a027c34a832b069a3f5406a85e1151a3ec402181d11531016e04f805b068e015c03d863f00a62e440018e5b2596028453a92e115250286001805b013e18fc1a38e5b2596010c0298b91041220cc3fb88291c7a1b540509229150d02862a0935909f24894547405b841220a471e882b0c0a027c31f805305e2000c02d8631008a390c29c89f113c24e6c4ef405b951e2a4c533939b14ed015e0138057156e015c02980032672016c53a86d9152602844f8405b813e18fc02982f080af014c001858b242e027c35b805700b602a41908319000102a631f82f080b7000c02d89e30daa014c99c80a90165016e36a800300a64ce402d80a91c8602ce9148a8e81531b5438689dd14aa028629c922880b7027c02b809900a6000c2c592170c7e1adc1908a6714e200042fe8f89062a20c41a3870b1cb63cec02140578006162c0f9809f0c7e014c0138ab314ba486c02d870d057629bc2e8824b0702015c7a58d9e813f000c2c581f30152027c302805325ae20c4385882b0eee361c1309348813f181402992d710621c2c41587770006162c05481f304c22882036c2c5059628d202dc5fd041a3cfc7c440538006030c00180531176195402d85970686092c03690dd004e0bdc8ce88911002244c006809f067e2bd456f89f306cd027e44885971002244c006824b1176411c1a1863f013e1744842904d00ae078c64c80b3070a174c361409f86860b3c63f836302d20cea036c20f0141014e00182f700a60d1c31f8e5b00da009c55b863f068e396c0d58027153101b601382f700b64674036809f017e181435d88330fee03641ac8adf13b62b9206cc027161a))) (q (q (ReplayFast.packedGroup 6 0x3f2c020800901161be401e83450122025c032409d82c200da04bc09d0082002404586710256025c8828be4812f00f40628345012e054405987e30176145a059c2c70f361df40914091807a1b5c06283450dbe1df404e80911c5a0d34873812680cb3704032934502c2164401b406587d6160427140418242034402180bd0006010429e807b007e019400181368083002405f804080cb13ec068812d0012005c062856b0fea1c2c03280b3052e0af42618041025f023404740b3816618040d7406582a24cd4032412d8012027c4668040824f01c41a9809c824743a47164037806e09446cf86290217128c69540d18012070400340c58012015a020c34500ca0084886834500ca01041738f6b2689025e163833d067208e41a692f4807b019401e407980f2022c1a286e7012e0374957837b025a0b9c01e8175063e0e4c816839f0672290434786230ca612a410e80631a5a37546f68d4f05da042c14a8f50812f0d142238393067209bc348910c80f304b40458122807b00f404680c5019e0344069802f012e45c42ad403d868a1b9c0938079007a1a4419c833d055e239201ec57d0079045e346868f10ca023a03cc079022d049e1a286e7025a049c0408097011e12a44cc412d868a093c19e833b0d1e5232093c6f9024706dc5034041808201fc04741218012001a08ec15100ca4bc401f40b5806202b204bc065012d013602680d703ba0132058c45b20823cac41f40a781ba0334069915480d7015c397805a809b4be4083860f03fe015c16290bb069e51241cd80b4808f01ec0dd806b004a0c6415581ff020e334c3b08d03038200fc0238135009901ae45c8341004a1bdc03d8fb50c7605d418c81ff020e334c058807d18f5013e08f80f1014e014c03e8180804b013c09190b90d1a1a24858850907c2070c0dd8025007e1f941c7404f8006048c28481c1069e42e40108915250e06ec03593032062013a035c34f007e070408f81bb0716048c37b80bd023a13dc0a584e309ba000c1f083cf122a0f0c26186890d1a008488d80ed002e4a1c36b8d6900b61a942a28cd5223a0afc3e68109086a01ac27a411d83820d3c09180bd023e06ec1c586f7000642c41f083cf122a42e407683c3002e4a1c26186890d1a008488d86d71ad2016c352854519aa447415f87cd021210d4278806b8c560fb403593fa81eb0154047811d285903ae00481068187008426e40b9835240da037c4971a55018e06180630a7a01ba04fc52f0a62027a027c0b9013a1bdc91180b9013a00fc00480af00fa028405e805b014e015c02984ad0afe06ec23284db009e05f4010854501d6330206ac02100a902e60048057023e04e402d86d525661b7a053c6d500b5028e0428096813314440b8403d8a5200f204bc52b0079023e296803c810b111401e4081889200f203fc44b007901e62a8803c80cb059401e4041899e00f201dc63d065d00e6040922e803b02240424019807603d2006c0df20a50026004800d00a618fc00c928700b604e403c80390082007404d8131013a0d1c72d808e801304e402d86d500324a1c03c87bf102e201c00480168083003409c805b0daa006494380790f7e213401c80bf00ca212404b8eeb1d7e026c6db946f213a01c429d8f9d232a0422006c13900b61b5400c928700f200e40068065088a04bc25690df22ad00360508039017e003404d863f00324a1c02d86d5027201e441d87850082191c32480b9021208e42cb904f0646112c03890f322c1010601c80bf001a026c02d8019250e01e40208139027501e601c805b017e047c03c8647001a026c03f80a10a6a010c97c809d017a0d4435280d5232101fe08f8039017e016c00c8017014e1114499812f078612b44af8109014601fa03cc11f069600e405f900f10de028429a8043099202b201cc03d00f2010c04c8121023e14c4050900f0071048604c803d00b6006494386d5027220ec751863f024219240848147209d048631f8079008604844ab809c824304e402d86d500324a1c3df881726e2005a04cc647007a016c00c9287027202f43528545171214c400180a080f300f402d8019250e1b5409c852f0a7e1efc41d884d1d46465408481210c7e413c21a8e2f0179019602d86470c923f5c0844041a5f2010c257805b038a02f2004c109054e1a8c2c4864918f21fe4004866a803b028402d8019250e04e405f8bfb099202f435281b1008614248b29083079e1dc45f2834d1f32047c97c80410535006600e801900ca163c321824b0132065403c40bb8a8a02f2032c0190c8602ea00cc01901360074050805b00ca010c29a84af024e480405e812d06b201c401f84fb21b2157c08486470b1e4f3c8b0412d855a00fa093c0650086026c096805a80cb006405f806524023484321895709921644174824910c615d4093406580b6190c00c8957017a026c26485911a72494c04e8351017e00fc0b683b500e23e7408440198136016c01e8019008623b402d801d014214c409c809d06a202f4352854521d64e9c75480530ce6213403282e8828f10d494a80bc827704c404e401d87aa014c02d80bf04b6026c00e808f811e010a00ec3d5017e096c04d859124aa014c08f805b11da007404e813b007904e605f815502ea040c318862f0142005c2c8825b24aa016c09c8147003a010a0aac0530206) (ReplayFast.packedGroup 6 0x762092c04d1e6d048e42d8004824333fc002411f809a238208ec04d1451046e0268a2280ef013403b4111809a3f7a087c04d249104360268ee6821701349f741099d320012017c04d005d041e0269168820b013498e4103809a3f1a07fcec3000903e6743800481ef39b400240f58da60012078c6cb000903b6362800481d71bcc00240e98d820012070c6b100090366357800481af013459440d5809a2c92068c04d05ad031602681cc818301340e440bd809a2a0205dc04d14fd02de0268a84815f182c00240a9809a0b4a050c60d0009027e364800481371b4400240998d9e001204bc04d167102463638004811b135c219408b809a401a044c80107fd020e026831280ff013407f407d809a063a03dc04d14f101e6026827c80d701ac01f4073800a013417180310d62085c18593bd230d01c6253865680d700140268073034a01ac60f91751eae0504674814f1c0e143c0e493e724be3744002804d00d6307c674814f1c0e143c03880791606059a03cc005006201ac305821725b101ce002806b183e34a40a6850d1c0d01ae002807300d601340028f311dbe07249f393ef2842492c0d381670c16081a039c005009a03e4798813f1f261f946748d291b0a007c0a58e070a1e109c9f38e0b042a088c0004071809a01c49f3925f1ba201cc96c822b21ba3612038c00500d7142c0028e0724b201ac6748f1d1a5205347988c1e80d7053c0a58c1f027e34a2008c04d00c6030c0109083019207fc0328e891e62000c93281b905a6015ca218d0117ba161c2cb814d002226a44ba89d512de0b0c4da4065809a06e413640638a1a001202dd4250009015e02681ff019206e41698d7a80ab32cc0024053809a37cc148404f8d461a9454d404d86520012023c3b50ff62cda01ec84d0f0a056201cc001018e46642748d26800f001c4e089ce800f15140034017979a3074007800b89d62a6a004c179165d001e29f89b8800b0024003800b004241c400b8065000e001417b8108800b001408f80bd0086016c2a0915b26b1001600380d71d9e001c005800507be02da002c00b0042001c012863b00090096044812e800b005c0028129001600840038d6b24ca038416983df20e246d42de8dcb014227fc6e884590175005e00580070c820f9401e400b8206002c2f88feb000d002e00580070c76024448a400b8006002c084810500c6016c032930080170bdc003c009000e001600b8005117218fc02340058072009400280bd00b6026c02b86a500aa01c416e835900160284026805310a2022a012c01725f2015c00180a1004a01360e08016804b009400b80bd009a22e402d805310a2025a026c05b013601c402983591fd9009600b844f004a01ec0e081bb015e0264027809b00a601f40a98b9280734be400bc0030012013400b80f1000a0bdc943803901410106051854c802f002400280170c5a5034074401780060104002801705ee4a1a00bc0a1002e016c02b811f0daa010c03c8052802f047c00b81070c02452c40b80a100ae06bc021404d80f6013431d804d0c7a001403f811f0106027c0108ffd1f3a165c1e7806a80ff028400b86010086002404d8057035e402c40b406b80fe089a026c0a9000a000c035808d018200841dc804d027a03ac6c240c1804244f4116904300950236001804d018101ae001804d000a02a4035913d106e030401080d5009608b44ff83b9011a43545ea8111025610240878598818300fc0769287013e02f402d804309f63fea054c00300c901ae026806b000a015404d406b80c60c0c0758d8f001207fa026d40d000900e605e805b0086026c08d8070800b0024002916b00d5001603583df000600e4323863b0b22035c46490a11d9e3d340f08b9b122a02dc69580df04a601040024039809a01ac05480d70b2218ec7a59015000600e47a6921122da02ec0218535014102ee02b8065058a049201cc0031e9601ac06b93951d9e164431d83df02122e6c05b86d7013e042c22e804100f600e2054c06b0152035c7a788c8815302ec03580a901ad02fe26584da815301ac2d785b11d9e0f7c00188c921423d345cd8915016e34ac031830300de3dec7128e1b1986379c22d80a881773fac03540a980060b14054406b8212002403580168147036c75640978c76005a042c0850c7a028c047868d133d002e31e80850b2e002c31486470472463201ec0852142164431482b10b76025c23e9123007a04ca01bc4cb115600dc37282e68167144c6a540ada10a077c865409d9536151489b4097810a11da048c0030b22035c5cd8f4d1d9e3fdc08588c8807303c40328057021a01f42fd82c5217a00e45ca408381b2030202ac31f00421acc04180550141020e2cb863d010a00240f64055889e020c021806500aa022e17b801680ab002436c8697031a1f0c01080bf0272015c02a843500fe11847ce8ffd00a5015629a80210db2015429d8eaa810700842cb86b30d260ee418f80bf010602b407a4083817e008403f8f9d0a12420a03cc82101061f040f984611336099a032c1370085010601e863b008100f6020806503e603dc004808b0b2216ec1f591bd007a0d1403c9345025200da03cc04100ca07cc04585910b760fac8de80f7013a00f2032c0c50c6601948b8807900f6010c05e811d00e1019601e800300ca14c4050406580b6)) (q (ReplayFast.packedGroup 6 0x38404c81470aba015c087806b0136028437086e3026600740068001000a10ac1e180152332003c2b380e30442200402f8bf9060e0d3402340158026038404d80a100ae04ec00a8027170500560098057153604ec0708099000a013c370809b0be2003400a816f0085005607080150ef20d3431786970356211200ac62f0daa09fc66a8e65017a00f45384013802a004c06e81448027005c00a90ed0026003402b8143028a00cc08c80db028e0ffc8bb86570002039c097811a802f3e1400ac01300ae003400a812d1fc6022c00093d3006a0ffc097801715360894845401580ae00540a8801500ae043c009800d000203ac07c805b01320284345906500360e3c4139188803701dc073401580ae005400d804c806b1b0c8c480a11001006e00a80cd01ba031425284990241005600680571f2e002a009c057001a00540a38153021e03ec0ae8bc11dbe04fc009800b21661a2c17280990136056c0509088802700540a980571fc2104c009400b80020014005812b0236039401c80a10a7624bc08e400b9a4637bc6f4800b1bd5005600a841f1f2604d400684db09c61a24346869109963f3408940159f2603d437086e30149004e9c6809a801b0034009941d002a006c06c813d01320184865401b802608648ee900e802700340098015828e054c74e40138026038404c86e30dc2026c05080ac8027038400a809a801b0034070809901361b843718013002b02bc8a4401385160a240579146801b507412180d9027a026437086e3045202b2002c0050086000c02884af15250016002805702761d94000801b1575001602b8abb002a037c00680f5013603e43708687002600142db8fe1008210d45e94013801a026c07080f50dc61b8403280130002006e1068a62801b0284032801b0002083400a80cb001a298c07080990dc21b8c14e400d806a028400d8001041a00548c4800d00e2000c028400d80ca18fc90d820d095a017c0bb800d086a0124038c13b14c501260018040806b028400d801501be104c04491888037005415980df003601246e48dd3043207a401a91490142019485983ff2836422c0954049802a006c10c82b50053403c0af401ba292038404c86e30dc202840568064802b005407b821b227e038404d815f1ae6028406440158002083400a809b01c200a408a40158002083400a8a6302760074212806b0826006c1658dcd0b92376486380430ace375200dc097095e000c06b40158d86462400a924100e2017c050820300ca07840f2863f242100569e991890d86000400a812f02e23024050840b080a20040358dcb09120ffc0328255094a127c6ea8dcf0ace33f400d80b10a26053c64a8d470092338a0b8c663081601aa097c00102e60052028c06b025e45b402b924102e2019407b800100a2102c2128015157605ce00785c92305035602b812f016601042e4843501aa139c54d4051825e015c8b6817100ca03dc92086c3289e0144807820282e3015c05080f501361b8434380e10b6e086c20c86c280cb07fc064806482df15a400e40d580ae44f48b68dd52482385403a8069000101d68a4808480d319847098425277501060b78041227a45b441b80d51c05010602b80b302de05c403580ef090a05cc034807518a205a40208e0480eb385470186130c36187c03a406980ae05c40be8001052601a406d80a31c2a380c30d861f291637146f681d70b06353c0bf90ed1a5a0674162876c82ff0384700417d82fa028c15a8e1482fb015c8a482170436007c01880e10132026c37080791b3d05ce035816f0cc605c66e78dd518a201020b7c01d02d6373c0b6806b092e48120b6c567008505ae059801d09ce0b2c03d40f7a292086c89f80e121960262059c0b302aa01aa06ac1011a3902ce6e6801d01de199c3318dfd1bfe02bc03c8f4b02d200046fd84870ace034416280d5016637da06ac61f2916370c6f481a1053102ce21a845508a2327c6f89059030a02cc6fb8455193e1e4406140d185960352063c4e702c5007600e8057815e03da00ec0571c1a3144051816901a200749c540858c4e18ac37086870131007662880a3060644f400e808480af015c54d80430a822aea02bc16b1c1e015c03c8f4b021e4f4c7ec8f7e80f345244b18275056a03840f580750dc2026202bce1102da031c32491491192015c31f914900f20264343862480f31b8c8a4805700f2451c056416d82d6383c29d816d01c2026437086e302e20ffc0b780a1006a200458f8079279a015a0b6c16b1c1e05b40b7817182a612649c5416f87fe02842098801277d05b610c821b006a2eba0b5c5f1013603840b5816d1c2217042e18df9000247141ff416d8be2026c07080f50dc247740048d0e82d717c404d80e101ea1b8406f81530436374c00086610b8a38440048df882d3028c86340bf806200b400f85dd04a21892026c3ff1fc202fa023c04d008d00a6026802880db01340364005831200120b3c04d0f050596026828682c701348e04045809a01120b0c04d27cd057e02681b882bb01349c1415b809a37820acc005009a32820abc04d24dd0556026936082a701347b94151809a35da0a6c04d1791051e0268f32827b2efc002413ba4b2001209cc207000904de0268bea826b013495b4133809a454a097c04d1e0504b60268b18825701343b14127809a) (q (ReplayFast.packedGroup 6 0x1601f80c10006000407f805500421b5c00280430a5e49c40558043001a2adc05d8db5153100360218697001a1a5c098892f0179003654f8c63152500160028001800603ac08386e3000203ac00a800d240a030402680130861001e00880c300060f841e783df078600340118025020e40fc0a884dd0d121a44346800d000e069c0d2800b00660c3a003c4dd0186041c05c80c1020a300c0ba816100060554266800d0282042c09b893b086217c4003800f005200640688031004e021c0af40278d1a009c043862b09f601b40f38b068063403c0a640199826339c68f8c9b02920062014c1370216137426681410186041c05c8155006200a46098ce71a3e377c0a485188063030c083813709ba13340a080b9018200340138bc7006a00c4807806c806b021c0ab4031982a030a013c6491535003e04e800f0c92009c5b38b6b00f609ec31888952255009e29e8042800f030c08380b9018205d40aa84dd001a001c1ad8031013a332c289800f004e00d43f58042806b2d9c17e8b6a804f151429f8b6104f2021c522400f801e2d42003c0071866389466180271c41009600884dd0d121a340618003001a03ac084930b03520e7481884a9004a00ce8a4862a80632f145e8814b1861009600884dd0d12042400180c301d64c2c029800b035240c425480df01a60e742668f5f0d221a341f083cf061e049401283330c55009e22a8018804b0d140f8934480470f3c00683ff080a048c0834011879e003400883ff08023fe4090810680233cc4008400181da000200dc0e90001005e04f8000802b0244000401189ae017400a8011194a040408681270095004600b808f0002020407480552882009400187911eae003400b8083009644b4013853b1f461a4c01880b50c42047c03f8283042e0044187804f069a3aa442a879b17ce1c041bf807a802b006c00084d700ba03a40768417010600540948027019e034c0118104804f44b43c04023a062488a00dcca50006006c00ec0e10015006e0848154802f060c94440158182014c090400d815e0032009cedf1e62042c0d18192801b018c006400f8a7e48e2006c0010106003406c80f10dc61b8409980eb018233dc001912d010e1a4a006c0d901e203ac3718105018233dc0058003225a055400686931e620232006c4e309ba4d5c0c281588017020c0004009800210ac04f842c800b430451e400180c6001400080eb01f2026420b868922c900060008057001201e4002841709b6000c01084cb00de01d2004c00d000202840ff8005084a003c8c44001803a015c00280f501361b8c34580e10012004c1f684e7002a000400b849b00fa40d40b4826b0366002a00bc00f00ae0034049806d1ba90056004801d0026139c275809b01c2015c10d941b014634b2009c00f002e015c00284990099002604d80e10d0e03d4370800f00ae003454d81631bae004c6e692d30012188a009c00f00ae17142e0800123ba3762007c00d0151001602b800f002603e4050800501d614ec2c2401380d6003c02a80150026001600681ff0152001400d81571ae6512c8c98110803700340548005125e01b46b981f71439005602684a7094a04b4969800d002a02846774015803a003400281ff01e6512c088948706a6159c6f6400f81c2026404d86e1001e101402684db0d1a029a007c00d01c2026c05081ff027602a4035800f002600546ea8d890596044200ac13b0146157410081b30271004e00681ff003a02a42b394871b06031c6b9400f801a038404d80a9001e0b7c009801500f24f1c16f80e1013601e418580990dc618748ba833c802b0b7c06f80e101321b8c370813b017e085c18384ab0c4602141818045022d004e09d8014801f037c07080990dc204ec00680a9001e07bc01d84350081003e0b380e101321b8404d800d00f2128c58280fd03d9003600286d5001a004c17580e10276000404d801d0be2015c050804f001e03742408153004e191c24e84a7095201ac001804101660eac0b686eb174a3754426884f05261ff401984e50036040c18382db1012171c0ed802307e5006e82391f30b3e006a019c0ef05260eac027806700f62a6c1f885c70f521eac3da80591d7a10e421d821f06aa16ac2298e0916c1009e00180270a76004c0078153027600740068001006601040b584351bb203542554033801e004c1fc805701c20264370800d16da029c125816701f9009e0078153004e1264252806b012a3852013c00f019a004c0138167006605ec70a4033804e003c0b380030026003c0a980cd02760074006800101aa01ac0bd8094804f004c0708099001e054c370813b001a03f43118015886a10fc020400f802604ec013800f002a000c89c40158026038404d8027001e102c09d8015002f000c059401580260034000813b003a015c070809b004e003c2058017002a00cc273812f153500ce70a80691ba9005e02b810f002d009e00980e1013600340138d151dc9009e00980e10136107c75784e2802b004c09d800d2679003e0078015002f004c070809b0142015c04c86e30dc200347f18bf7160a0ada00ac00f002a10ac00980e10136028402b80990dc21b8c099900f210a092c1228073002d006e02f8202802f03841f083cf17f2297a00ac0570099003e00980e100ae0264370800f02f20ffa007c0130276) (ReplayFast.packedGroup 3 0x300c6000400e80f08007000407f80170036001c26d84e30d22132c798800300120eec08383fe8007005c00384db0042133434684e30006001408081270016007c01680368017000c0aa84b7002e001c2718101024e136c265802100de1a44346800101fe0014005816506721b94600400b800a00bc168400580aa002c00080ff00060014031800722ca1a3434880e109c63cc41dd84b70042132c037802b095a03c42f8800d0a622a3c533800f1525003636b85f10022003455b82f5016d0036007800c80232acc17a80bc801f19a459e83510a8a01ea006ca7514d229c42a28b3c800b018c002800709b5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32091 : (runProg 6 (evenMask 217) (s32091,get4 s32091 0) p32091).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h56 h64 h76 h80 h84 h90 h100 h106 h107 h110 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32091 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3780,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z913 u84 84),(R Z5027 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1845 100),Z6817,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z7754 u28 28),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4087 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,(R (R Z5347 u26 26) u90 90),Z1121,Z1121⟩,⟨Z1977,(R Z6961 u28 28),Z1977,Z1977⟩,(R u57 Z2946 57)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4400,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1384,Z5514,Z1384,Z1384⟩,⟨(R (R Z2264 u36 36) u42 42),Z7204,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,Z3324⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R (R Z4791 u26 26) u76 76) u90 90),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5837 u127 127),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u80 Z2499 80),(R Z7522 u28 28),(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3833,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z973 20),(R (R (R Z5207 u26 26) u90 90) u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u100 Z1861 100),(R Z6844 u28 28),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u117 Z2764 117),Z7841,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z290,(R (R Z4254 u26 26) u90 90),Z290,Z290⟩,⟨(R u7 Z1148 7),(R (R Z5390 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),(R Z6995 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3022 57)⟩,⟨⟨Z436,Z4527,Z436,Z436⟩,⟨Z1461,(R Z5599 u107 107),Z1461,Z1461⟩,⟨Z2334,Z7247,Z2334,Z2334⟩,Z3376⟩,⟨⟨(R u7 Z725 7),(R Z4827 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u80 Z1652 80),Z6515,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2560,Z7586,Z2560,Z2560⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1049 u53 53),(R Z5267 u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1902,(R Z6891 u28 28),Z1902,Z1902⟩,(R u126 Z2815 126)⟩,⟨⟨(R u7 Z316 7),(R (R Z4286 u26 26) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z5424,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R Z2080 u120 120),Z7031,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3106⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4618 u107 107) u127 127),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u126 Z1530 126),(R Z5718 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2407,(R Z7333 u28 28),Z2407,Z2407⟩,Z3427⟩,⟨⟨(R u80 Z800 80),(R (R (R Z4875 u76 76) u107 107) u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1706,Z6737,Z1706,Z1706⟩,⟨Z2619,Z7639,Z2619,Z2619⟩,Z3675⟩⟩,⟨⟨⟨Z88,(R Z4018 u76 76),Z88,Z88⟩,⟨(R Z1098 u30 30),(R (R Z5325 u26 26) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1948,Z6916,Z1948,Z1948⟩,(R u56 Z2885 56)⟩,⟨⟨(R u71 Z333 71),(R Z4334 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1276 121),Z5462,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z7105,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,(R u126 Z3201 126)⟩,⟨⟨Z631,Z4688,Z631,Z631⟩,⟨Z1580,(R Z5796 u107 107),Z1580,Z1580⟩,⟨Z2454,Z7492,Z2454,Z2454⟩,Z3503⟩,⟨⟨(R u65 Z843 65),(R (R Z4939 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 (R u100 Z1753 100) 106),Z6797,(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨Z2657,Z7727,Z2657,Z2657⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3787,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z919 20),Z5036,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u100 Z1849 100),(R Z6829 u28 28),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u100 Z2695 100),(R Z7760 u28 28),(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4116,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1126,(R (R Z5365 u26 26) u90 90),Z1126,Z1126⟩,⟨(R u7 Z1987 7),Z6973,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u1 Z392 1),Z4427,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1390,(R Z5520 u127 127),Z1390,Z1390⟩,⟨(R u106 (R u100 Z2279 100) 106),Z7213,(R u106 (R u100 Z2279 100) 106),(R u106 (R u100 Z2279 100) 106)⟩,Z3333⟩,⟨⟨Z683,(R (R (R Z4797 u26 26) u76 76) u90 90),Z683,Z683⟩,⟨Z1637,(R Z5846 u127 127),Z1637,Z1637⟩,⟨(R u57 Z2509 57),(R Z7528 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z980 20),Z5222,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u100 Z1865 100),Z6849,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7852,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z294,(R (R Z4260 u26 26) u90 90),Z294,Z294⟩,⟨(R u71 Z1163 71),(R (R (R Z5396 u26 26) u90 90) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),Z7002,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u106 Z473 106),Z4536,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1472 u30 30),(R Z5607 u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7252 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3384⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4837 u76 76) u127 127),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u1 Z1666 1),Z6641,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2582,(R Z7591 u28 28),Z2582,Z2582⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u117 Z1056 117),Z5286,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1911 117),Z6895,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u56 Z2830 56)⟩,⟨⟨(R u71 Z320 71),(R (R Z4294 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u20 Z1199 20),Z5432,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7043 u28 28),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3117⟩,⟨⟨Z548,Z4624,Z548,Z548⟩,⟨(R u126 Z1542 126),Z5726,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2422,Z7348,Z2422,Z2422⟩,Z3443⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R Z4882 u76 76) u127 127),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R (R Z1736 u36 36) u42 42),Z6751,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2632,(R Z7688 u28 28),Z2632,Z2632⟩,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4042 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1102 u30 30),(R (R (R Z5331 u26 26) u90 90) u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1953,Z6921,Z1953,Z1953⟩,(R (R u56 Z2899 56) u64 64)⟩,⟨⟨(R u7 Z338 7),Z4348,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1282 u90 90),(R (R Z5480 u107 107) u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2196,(R Z7132 u28 28),Z2196,Z2196⟩,Z3231⟩,⟨⟨Z641,(R Z4708 u127 127),Z641,Z641⟩,⟨Z1585,(R Z5805 u107 107),Z1585,Z1585⟩,⟨Z2465,Z7499,Z2465,Z2465⟩,Z3515⟩,⟨⟨(R u65 Z851 65),(R (R Z4945 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1757,Z6803,Z1757,Z1757⟩,⟨Z2662,(R Z7734 u28 28),Z2662,Z2662⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3824,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z954,(R (R Z5195 u26 26) u90 90),Z954,Z954⟩,⟨(R u100 Z1853 100),Z6835,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u117 Z2746 117),(R Z7765 u28 28),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z263,(R (R Z4192 u26 26) u90 90),Z263,Z263⟩,⟨(R u7 Z1132 7),(R (R Z5371 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),Z6979,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z418 65),Z4443,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1427,(R Z5553 u107 107),Z1427,Z1427⟩,⟨Z2295,Z7224,Z2295,Z2295⟩,Z3351⟩,⟨⟨Z695,(R Z4802 u76 76),Z695,Z695⟩,⟨Z1641,(R Z5868 u127 127),Z1641,Z1641⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7561,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z989 20),Z5240,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u100 Z1869 100),Z6880,(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R u62 (R u56 Z2786 56) 62)⟩,⟨⟨Z298,(R (R Z4271 u26 26) u90 90),Z298,Z298⟩,⟨(R u71 Z1171 71),(R (R (R Z5402 u26 26) u90 90) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2052 u36 36),Z7016,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u121 Z3048 121)⟩,⟨⟨Z497,(R Z4591 u107 107),Z497,Z497⟩,⟨Z1485,Z5625,Z1485,Z1485⟩,⟨(R u62 Z2356 62),Z7279,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3390⟩,⟨⟨(R u71 Z748 71),(R Z4854 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),Z6717,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2599,(R Z7595 u28 28),Z2599,Z2599⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3884,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u117 Z1067 117),(R (R Z5313 u26 26) u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1925,Z6899,Z1925,Z1925⟩,(R Z2851 u53 53)⟩,⟨⟨(R u71 Z325 71),(R (R Z4307 u26 26) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1229 u84 84),Z5437,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2128 121),Z7084,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3121 u122 122)⟩,⟨⟨Z599,(R Z4648 u127 127),Z599,Z599⟩,⟨Z1557,(R Z5737 u127 127),Z1557,Z1557⟩,⟨Z2429,Z7365,Z2429,Z2429⟩,Z3449⟩,⟨⟨Z811,(R Z4889 u76 76),Z811,Z811⟩,⟨(R u100 Z1741 100),Z6763,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2643,(R Z7692 u28 28),Z2643,Z2643⟩,Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4059 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,(R (R Z5335 u26 26) u90 90),Z1108,Z1108⟩,⟨Z1963,Z6926,Z1963,Z1963⟩,(R u57 Z2936 57)⟩,⟨⟨(R u71 Z361 71),(R Z4366 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1364 u28 28),Z5492,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2210,Z7158,Z2210,Z2210⟩,(R Z3235 u64 64)⟩,⟨⟨Z649,(R (R (R Z4768 u26 26) u76 76) u90 90),Z649,Z649⟩,⟨(R Z1601 u127 127),(R (R Z5816 u107 107) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R Z2480 u16 16) u64 64),Z7508,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3522⟩,⟨⟨Z859,(R (R (R Z4951 u26 26) u90 90) u127 127),Z859,Z859⟩,⟨(R Z1787 u36 36),(R Z6808 u28 28),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2666,(R Z7741 u28 28),Z2666,Z2666⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3828,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z967 u84 84),(R (R Z5201 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u100 Z1857 100),(R Z6839 u28 28),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u117 Z2755 117),Z7796,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z270,Z4232,Z270,Z270⟩,⟨(R u7 Z1141 7),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2010 71),Z6988,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3018⟩,⟨⟨(R u65 Z427 65),(R Z4518 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5571 u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2319,(R Z7238 u28 28),Z2319,Z2319⟩,Z3359⟩,⟨⟨(R u7 Z719 7),(R (R Z4817 u76 76) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u80 Z1646 80),(R Z6255 u28 28),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u121 Z2547 121),(R Z7578 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3617⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨Z1023,(R Z5246 u127 127),Z1023,Z1023⟩,⟨(R Z1894 u53 53),Z6887,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u62 Z2792 62)⟩,⟨⟨(R u7 Z307 7),(R (R (R Z4280 u26 26) u90 90) u107 107),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1177,(R (R Z5410 u26 26) u90 90),Z1177,Z1177⟩,⟨(R u100 Z2067 100),Z7023,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R Z3092 u64 64)⟩,⟨⟨Z515,(R Z4598 u107 107),Z515,Z515⟩,⟨(R Z1496 u125 125),(R Z5637 u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u62 Z2368 62),Z7308,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3420⟩,⟨⟨(R u80 Z788 80),(R (R Z4869 u76 76) u107 107),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u65 Z1700 65),Z6725,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2608 u122 122),Z7627,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z3988 u26 26) u76 76) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,(R (R Z5319 u26 26) u90 90),Z1079,Z1079⟩,⟨Z1935,Z6906,Z1935,Z1935⟩,(R u56 Z2879 56)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4312 u26 26) u90 90) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5455 u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u106 Z2177 106),Z7099,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z625,(R Z4670 u127 127),Z625,Z625⟩,⟨Z1566,(R Z5790 u107 107),Z1566,Z1566⟩,⟨(R (R Z2450 u107 107) u127 127),Z7391,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3456⟩,⟨⟨(R u1 Z825 1),Z4929,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u106 (R u100 Z1749 100) 106),Z6793,(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,⟨Z2649,(R Z7696 u28 28),Z2649,Z2649⟩,Z3733⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4067,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1115,(R (R (R Z5343 u26 26) u90 90) u107 107),Z1115,Z1115⟩,⟨(R Z1972 u110 110),Z6948,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4391,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1375,(R Z5502 u127 127),Z1375,Z1375⟩,⟨Z2248,Z7175,Z2248,Z2248⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z670,(R (R (R Z4785 u26 26) u76 76) u90 90),Z670,Z670⟩,⟨(R Z1605 u127 127),Z5823,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2488,Z7516,Z2488,Z2488⟩,Z3530⟩,⟨⟨Z897,Z4983,Z897,Z897⟩,⟨(R u100 Z1792 100),Z6813,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u56 Z2671 56),(R Z7750 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3783,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5029,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u100 Z1846 100),Z6818,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u20 Z2681 20),(R Z7756 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4091,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1123,(R (R Z5350 u26 26) u90 90),Z1123,Z1123⟩,⟨(R u7 Z1981 7),Z6968,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z370 71),Z4404,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1385,Z5515,Z1385,Z1385⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z7205 u28 28),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,Z3326⟩,⟨⟨(R u80 Z679 80),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5838,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2500 80),(R Z7524 u28 28),(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3835,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z974 20),Z5208,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u100 Z1862 100),(R Z6845 u28 28),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7846,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z291,(R (R Z4255 u26 26) u90 90),Z291,Z291⟩,⟨(R u7 Z1149 7),(R (R Z5391 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),(R Z6996 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3029 57)⟩,⟨⟨Z440,Z4528,Z440,Z440⟩,⟨(R Z1469 u30 30),Z5600,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2336,(R Z7248 u28 28),Z2336,Z2336⟩,Z3378⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4829 u76 76) u107 107),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1654,Z6521,Z1654,Z1654⟩,⟨Z2570,(R Z7588 u28 28),Z2570,Z2570⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3877,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1051,(R Z5277 u107 107),Z1051,Z1051⟩,⟨(R u117 Z1903 117),Z6892,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 Z317 7),(R (R Z4288 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u20 Z1193 20),Z5425,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2083,Z7035,Z2083,Z2083⟩,Z3114⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4619 u107 107) u127 127),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u126 Z1535 126),(R Z5719 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2408,Z7334,Z2408,Z2408⟩,Z3428⟩,⟨⟨(R u80 Z804 80),(R Z4876 u76 76),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1712,(R Z6738 u28 28),Z1712,Z1712⟩,⟨Z2620,(R Z7645 u28 28),Z2620,Z2620⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4026 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1099,(R (R (R Z5326 u26 26) u90 90) u127 127),Z1099,Z1099⟩,⟨Z1949,Z6918,Z1949,Z1949⟩,(R u56 Z2888 56)⟩,⟨⟨Z334,Z4340,Z334,Z334⟩,⟨(R u121 Z1277 121),(R Z5474 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z7118 u28 28),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,(R u126 Z3203 126)⟩,⟨⟨Z632,(R Z4692 u127 127),Z632,Z632⟩,⟨Z1581,(R Z5797 u107 107),Z1581,Z1581⟩,⟨Z2455,Z7494,Z2455,Z2455⟩,Z3505⟩,⟨⟨(R u65 Z845 65),(R (R Z4941 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1754 100),Z6799,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2658,Z7729,Z2658,Z2658⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3789,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z921 20),Z5040,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u100 Z1850 100),Z6830,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u100 Z2700 100),(R Z7761 u28 28),(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4119 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1127,(R (R Z5366 u26 26) u90 90),Z1127,Z1127⟩,⟨(R u7 Z1990 7),Z6975,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u1 Z398 1),(R Z4434 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1391,(R Z5533 u107 107),Z1391,Z1391⟩,⟨(R u106 Z2280 106),Z7216,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3335⟩,⟨⟨(R u80 Z689 80),(R (R (R (R Z4798 u26 26) u76 76) u90 90) u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u80 Z1638 80),(R Z5852 u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u57 Z2515 57),(R Z7529 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z982 20),(R Z5234 u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u100 Z1866 100),Z6863,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨Z295,(R (R Z4262 u26 26) u90 90),Z295,Z295⟩,⟨(R u71 Z1165 71),(R (R Z5397 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2024,Z7003,Z2024,Z2024⟩,(R u57 Z3033 57)⟩,⟨⟨(R u106 Z484 106),Z4548,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1473,(R Z5617 u107 107),Z1473,Z1473⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7253 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3385⟩,⟨⟨(R u71 Z742 71),(R (R Z4850 u76 76) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),Z6661,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2584,(R Z7592 u28 28),Z2584,Z2584⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u117 Z1058 117),Z5292,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1914 117),Z6896,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u56 Z2832 56)⟩,⟨⟨(R u71 Z321 71),(R (R Z4295 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5434 u107 107),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7047,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R Z3118 u122 122)⟩,⟨⟨Z550,Z4644,Z550,Z550⟩,⟨(R u126 Z1546 126),(R Z5731 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2423,(R Z7355 u28 28),Z2423,Z2423⟩,Z3445⟩,⟨⟨(R u80 Z808 80),(R Z4883 u76 76),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R (R Z1738 u36 36) u42 42),Z6753,(R (R Z1738 u36 36) u42 42),(R (R Z1738 u36 36) u42 42)⟩,⟨Z2634,(R Z7689 u28 28),Z2634,Z2634⟩,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4046 u76 76) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,(R (R Z5332 u26 26) u90 90),Z1103,Z1103⟩,⟨Z1954,(R Z6922 u28 28),Z1954,Z1954⟩,(R (R u56 Z2900 56) u64 64)⟩,⟨⟨(R u7 Z340 7),Z4350,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1341,Z5481,Z1341,Z1341⟩,⟨Z2198,(R Z7133 u28 28),Z2198,Z2198⟩,(R Z3232 u64 64)⟩,⟨⟨Z644,(R Z4730 u127 127),Z644,Z644⟩,⟨Z1590,(R (R Z5806 u107 107) u127 127),Z1590,Z1590⟩,⟨(R Z2475 u64 64),Z7501,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3517⟩,⟨⟨(R u65 Z853 65),(R (R Z4946 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u106 Z1758 106),Z6804,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2663,(R Z7737 u28 28),Z2663,Z2663⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3825,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z958,(R (R Z5197 u26 26) u90 90),Z958,Z958⟩,⟨(R u100 Z1854 100),Z6836,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u117 Z2748 117),(R Z7766 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z267,Z4200,Z267,Z267⟩,⟨(R u7 Z1135 7),(R (R (R Z5372 u26 26) u90 90) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),Z6981,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u65 Z421 65),Z4448,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5558 u107 107) u127 127),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2310,Z7225,Z2310,Z2310⟩,Z3352⟩,⟨⟨(R Z703 u110 110),(R (R Z4804 u76 76) u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u80 Z1642 80),Z6037,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u121 Z2541 121),Z7564,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u20 Z992 20) u28 28),Z5241,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u100 Z1870 100),Z6882,(R u100 Z1870 100),(R u100 Z1870 100)⟩,(R u62 (R u56 Z2787 56) 62)⟩,⟨⟨(R u7 Z302 7),(R (R Z4272 u26 26) u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1172 71),(R (R Z5403 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2057 100),Z7017,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u121 Z3059 121)⟩,⟨⟨Z500,(R Z4592 u107 107),Z500,Z500⟩,⟨Z1487,Z5626,Z1487,Z1487⟩,⟨(R u62 Z2358 62),Z7284,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3412⟩,⟨⟨(R u71 Z749 71),(R Z4857 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),Z6718,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2602,(R Z7596 u28 28),Z2602,Z2602⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1070,(R (R Z5314 u26 26) u90 90),Z1070,Z1070⟩,⟨Z1927,Z6900,Z1927,Z1927⟩,(R u117 Z2863 117)⟩,⟨⟨(R u71 Z326 71),(R (R Z4308 u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5438,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u106 Z2164 106),(R Z7085 u28 28),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R Z3123 u122 122)⟩,⟨⟨Z609,Z4651,Z609,Z609⟩,⟨Z1560,Z5738,Z1560,Z1560⟩,⟨Z2431,Z7369,Z2431,Z2431⟩,Z3451⟩,⟨⟨(R u1 Z814 1),(R Z4892 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1743 106),Z6766,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2644,(R Z7693 u28 28),Z2644,Z2644⟩,Z3725⟩⟩,⟨⟨⟨Z141,(R (R Z4060 u26 26) u90 90),Z141,Z141⟩,⟨Z1112,(R (R Z5338 u26 26) u90 90),Z1112,Z1112⟩,⟨Z1966,Z6929,Z1966,Z1966⟩,(R u57 Z2937 57)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4379,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1369,(R Z5493 u127 127),Z1369,Z1369⟩,⟨Z2212,Z7159,Z2212,Z2212⟩,(R u126 Z3302 126)⟩,⟨⟨Z651,(R Z4771 u76 76),Z651,Z651⟩,⟨(R Z1602 u127 127),Z5817,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2485,(R Z7512 u28 28),Z2485,Z2485⟩,Z3524⟩,⟨⟨Z864,Z4960,Z864,Z864⟩,⟨(R Z1788 u36 36),Z6809,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u56 Z2667 56),(R Z7742 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z968 u84 84),(R (R Z5202 u26 26) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u100 Z1858 100),(R Z6840 u28 28),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u117 Z2757 117),Z7816,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z287,Z4236,Z287,Z287⟩,⟨(R u7 Z1143 7),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2012 71),Z6989,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u65 Z428 65),(R Z4519 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5576 u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2320,Z7241,Z2320,Z2320⟩,Z3372⟩,⟨⟨(R u7 Z720 7),(R Z4819 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u80 Z1649 80),(R Z6455 u28 28),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u121 Z2548 121),Z7581,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1044,(R Z5259 u107 107),Z1044,Z1044⟩,⟨(R Z1897 u53 53),Z6888,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u126 (R u117 Z2803 117) 126)⟩,⟨⟨(R u7 Z308 7),(R (R Z4282 u26 26) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1182,(R (R (R Z5411 u26 26) u90 90) u127 127),Z1182,Z1182⟩,⟨(R u100 Z2069 100),Z7024,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨Z518,(R Z4602 u107 107),Z518,Z518⟩,⟨(R Z1497 u125 125),(R Z5642 u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2401,Z7309,Z2401,Z2401⟩,Z3422⟩,⟨⟨(R u80 Z794 80),(R (R Z4870 u76 76) u107 107),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u65 Z1701 65),Z6728,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2611 u122 122),Z7628,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3990 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,(R (R Z5320 u26 26) u90 90),Z1082,Z1082⟩,⟨Z1937,Z6908,Z1937,Z1937⟩,(R u56 Z2881 56)⟩,⟨⟨(R u71 Z330 71),Z4316,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1235,Z5456,Z1235,Z1235⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z7100,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,(R u62 Z3181 62)⟩,⟨⟨Z626,(R Z4671 u127 127),Z626,Z626⟩,⟨Z1574,(R Z5791 u107 107),Z1574,Z1574⟩,⟨(R Z2451 u127 127),Z7489,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3458⟩,⟨⟨(R u1 Z827 1),(R Z4936 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1750 100),Z6794,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2651,Z7715,Z2651,Z2651⟩,Z3735⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4068,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1116,(R (R Z5344 u26 26) u90 90),Z1116,Z1116⟩,⟨(R Z1974 u110 110),(R Z6949 u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u57 Z2942 57)⟩,⟨⟨(R u71 Z366 71),Z4392,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1376,(R Z5508 u127 127),Z1376,Z1376⟩,⟨Z2249,(R Z7178 u28 28),Z2249,Z2249⟩,Z3319⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R (R Z4786 u26 26) u76 76) u90 90),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1606,Z5826,Z1606,Z1606⟩,⟨(R u80 Z2489 80),Z7518,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3531⟩,⟨⟨Z909,Z5004,Z909,Z909⟩,⟨(R u100 Z1794 100),Z6814,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z7751 u28 28),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3784,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z915 u90 90),Z5030,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u100 Z1847 100),Z6822,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z7758 u28 28),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4095,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1124,(R (R (R Z5351 u26 26) u90 90) u127 127),Z1124,Z1124⟩,⟨(R u7 Z1984 7),Z6971,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2948 57)⟩,⟨⟨Z387,Z4416,Z387,Z387⟩,⟨Z1388,Z5516,Z1388,Z1388⟩,⟨(R Z2267 u36 36),Z7211,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3327⟩,⟨⟨(R u80 Z680 80),(R (R (R Z4793 u26 26) u76 76) u90 90),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1633,Z5841,Z1633,Z1633⟩,⟨(R Z2501 u110 110),(R Z7526 u28 28),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3837,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z976 20),Z5209,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u100 Z1863 100),(R Z6846 u28 28),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7847,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z292,(R (R Z4256 u26 26) u90 90),Z292,Z292⟩,⟨(R u71 Z1158 71),(R (R Z5392 u26 26) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),(R Z6998 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3030 57)⟩,⟨⟨(R Z461 u26 26),Z4531,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R Z1470 u30 30),Z5601,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2339,(R Z7249 u28 28),Z2339,Z2339⟩,Z3380⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4830 u76 76),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1659,(R Z6557 u28 28),Z1659,Z1659⟩,⟨Z2576,(R Z7589 u28 28),Z2576,Z2576⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u117 Z1053 117),(R Z5278 u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1905 117),Z6893,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u71 Z318 71),(R (R Z4291 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5426,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u57 Z2095 57),Z7039,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3115⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4620 u107 107) u127 127),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u126 Z1536 126),(R (R Z5724 u107 107) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2413,Z7338,Z2413,Z2413⟩,Z3430⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z4878 u76 76),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R (R Z1734 u36 36) u42 42),Z6747,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨Z2623,(R Z7649 u28 28),Z2623,Z2623⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4030 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1100 u30 30),(R (R Z5327 u26 26) u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1950,Z6919,Z1950,Z1950⟩,(R u56 Z2890 56)⟩,⟨⟨(R u7 Z335 7),Z4342,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1279 121),(R Z5475 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2191,Z7124,Z2191,Z2191⟩,(R u126 Z3208 126)⟩,⟨⟨Z635,Z4704,Z635,Z635⟩,⟨Z1582,(R Z5800 u107 107),Z1582,Z1582⟩,⟨Z2456,Z7496,Z2456,Z2456⟩,Z3509⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4943 u26 26) u90 90) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u106 Z1755 106),Z6800,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2660,Z7730,Z2660,Z2660⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3822,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z926 20),(R (R Z5193 u26 26) u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u100 Z1851 100),Z6832,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u100 Z2706 100),(R Z7763 u28 28),(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4190 u26 26) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1128,(R (R Z5367 u26 26) u90 90),Z1128,Z1128⟩,⟨(R u7 Z1992 7),Z6976,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u1 Z404 1),(R Z4435 u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1392,Z5536,Z1392,Z1392⟩,⟨(R u106 (R u100 Z2282 100) 106),(R Z7217 u28 28),(R u106 (R u100 Z2282 100) 106),(R u106 (R u100 Z2282 100) 106)⟩,Z3339⟩,⟨⟨(R u80 Z690 80),(R Z4799 u76 76),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1639,Z5855,Z1639,Z1639⟩,⟨(R u57 Z2516 57),(R Z7530 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z983 20),(R Z5238 u107 107),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u100 Z1867 100),Z6866,(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z2772⟩,⟨⟨Z296,(R (R Z4263 u26 26) u90 90),Z296,Z296⟩,⟨(R u71 Z1167 71),(R (R Z5398 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2030,Z7006,Z2030,Z2030⟩,(R u57 Z3034 57)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4551 u127 127),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1476,(R Z5618 u107 107),Z1476,Z1476⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7254 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3386⟩,⟨⟨(R u71 Z745 71),(R Z4852 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1675 1),Z6677,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2586,(R Z7593 u28 28),Z2586,Z2586⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3882,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u117 Z1062 117),Z5301,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1919,Z6897,Z1919,Z1919⟩,(R u56 Z2833 56)⟩,⟨⟨(R u71 Z322 71),(R (R Z4296 u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1210,Z5435,Z1210,Z1210⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7050,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R Z3119 u122 122)⟩,⟨⟨Z555,(R Z4646 u127 127),Z555,Z555⟩,⟨Z1553,Z5732,Z1553,Z1553⟩,⟨Z2425,(R Z7357 u28 28),Z2425,Z2425⟩,Z3446⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z4887 u76 76),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R u100 Z1739 100),(R Z6754 u28 28),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2635,(R Z7690 u28 28),Z2635,Z2635⟩,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4048 u76 76) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,(R (R Z5333 u26 26) u90 90),Z1105,Z1105⟩,⟨Z1957,Z6923,Z1957,Z1957⟩,(R (R u56 Z2904 56) u64 64)⟩,⟨⟨(R u7 Z341 7),Z4352,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1358,Z5482,Z1358,Z1358⟩,⟨Z2204,(R Z7134 u28 28),Z2204,Z2204⟩,(R Z3233 u64 64)⟩,⟨⟨Z646,(R (R (R Z4735 u26 26) u76 76) u90 90),Z646,Z646⟩,⟨Z1591,(R Z5809 u107 107),Z1591,Z1591⟩,⟨(R (R Z2477 u16 16) u64 64),Z7503,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3519⟩,⟨⟨(R u65 Z854 65),(R (R Z4947 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,Z6806,Z1765,Z1765⟩,⟨Z2664,(R Z7738 u28 28),Z2664,Z2664⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3826,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z964 u84 84),(R (R (R Z5199 u26 26) u90 90) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u100 Z1855 100),Z6837,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u117 Z2749 117),(R Z7767 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z268,(R Z4220 u107 107),Z268,Z268⟩,⟨(R u7 Z1137 7),(R (R (R Z5382 u26 26) u90 90) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),(R Z6982 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u65 Z422 65),Z4452,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5565 u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2316,Z7227,Z2316,Z2316⟩,Z3353⟩,⟨⟨Z705,(R (R Z4812 u76 76) u127 127),Z705,Z705⟩,⟨Z1643,Z6049,Z1643,Z1643⟩,⟨(R u121 Z2542 121),(R Z7568 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3864,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u20 Z994 20) u28 28),Z5242,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1871,Z6884,Z1871,Z1871⟩,(R u62 Z2789 62)⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4278 u26 26) u90 90) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R (R Z5406 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2058,Z7019,Z2058,Z2058⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨Z503,(R Z4595 u107 107),Z503,Z503⟩,⟨Z1490,Z5627,Z1490,Z1490⟩,⟨(R u62 Z2362 62),Z7287,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3413⟩,⟨⟨(R u71 Z751 71),(R (R Z4858 u76 76) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),Z6719,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2605,Z7614,Z2605,Z2605⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,(R (R Z5316 u26 26) u90 90),Z1076,Z1076⟩,⟨Z1928,Z6903,Z1928,Z1928⟩,(R u117 Z2864 117)⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4310 u26 26) u90 90) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5441,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u106 Z2166 106),Z7096,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z620,Z4654,Z620,Z620⟩,⟨Z1563,Z5741,Z1563,Z1563⟩,⟨(R (R Z2448 u107 107) u127 127),Z7383,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3452⟩,⟨⟨(R u1 Z817 1),(R (R Z4893 u76 76) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1744,Z6768,Z1744,Z1744⟩,⟨Z2645,(R Z7694 u28 28),Z2645,Z2645⟩,Z3729⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4063,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1113,(R (R (R Z5339 u26 26) u90 90) u127 127),Z1113,Z1113⟩,⟨Z1969,Z6931,Z1969,Z1969⟩,(R u57 Z2938 57)⟩,⟨⟨(R u71 Z363 71),Z4380,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1372,(R Z5498 u127 127),Z1372,Z1372⟩,⟨Z2215,Z7167,Z2215,Z2215⟩,(R u126 Z3303 126)⟩,⟨⟨Z652,(R (R Z4783 u76 76) u127 127),Z652,Z652⟩,⟨(R Z1603 u127 127),Z5818,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2486,Z7513,Z2486,Z2486⟩,Z3527⟩,⟨⟨(R u20 Z868 20),Z4964,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R Z1790 u36 36),Z6811,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2668,(R Z7743 u28 28),Z2668,Z2668⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,(R (R Z5203 u26 26) u90 90),Z969,Z969⟩,⟨(R u100 Z1859 100),(R Z6841 u28 28),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u117 Z2758 117),Z7824,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z288,Z4248,Z288,Z288⟩,⟨(R u7 Z1145 7),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2013 71),(R Z6993 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z430 65),Z4523,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5580 u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2321,Z7244,Z2321,Z2321⟩,Z3373⟩,⟨⟨(R u7 Z722 7),(R Z4821 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1650,(R Z6495 u28 28),Z1650,Z1650⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7583,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1046 u53 53),Z5262,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1899,Z6889,Z1899,Z1899⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨(R u7 Z309 7),(R (R Z4283 u26 26) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u20 Z1183 20),(R (R (R Z5417 u26 26) u90 90) u127 127),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2071,Z7025,Z2071,Z2071⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z519,(R Z4604 u107 107),Z519,Z519⟩,⟨(R Z1498 u125 125),(R Z5646 u127 127),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2402,(R Z7310 u28 28),Z2402,Z2402⟩,Z3424⟩,⟨⟨(R u80 Z798 80),(R (R Z4871 u76 76) u107 107),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u65 Z1703 65),Z6734,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2612 u122 122),Z7630,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4006 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1086,(R (R Z5321 u26 26) u90 90),Z1086,Z1086⟩,⟨Z1942,Z6911,Z1942,Z1942⟩,(R u56 Z2882 56)⟩,⟨⟨(R u71 Z331 71),Z4318,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),Z5457,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z7102,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,(R u62 Z3191 62)⟩,⟨⟨Z628,(R Z4672 u127 127),Z628,Z628⟩,⟨Z1577,(R Z5794 u107 107),Z1577,Z1577⟩,⟨(R (R Z2452 u107 107) u127 127),Z7490,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3500⟩,⟨⟨(R u1 Z828 1),(R (R Z4937 u26 26) u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1751 100),Z6795,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2652,Z7717,Z2652,Z2652⟩,Z3737⟩⟩,⟨⟨⟨Z194,Z4071,Z194,Z194⟩,⟨Z1118,(R (R Z5345 u26 26) u90 90),Z1118,Z1118⟩,⟨(R Z1975 u110 110),Z6953,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z2944 57)⟩,⟨⟨(R u71 Z367 71),Z4396,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1377,Z5510,Z1377,Z1377⟩,⟨Z2252,Z7202,Z2252,Z2252⟩,Z3320⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R (R Z4788 u26 26) u76 76) u90 90),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5827 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2490 80),Z7519,(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3534⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5005,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 Z1797 100),Z6815,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u20 Z2675 20),(R Z7752 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3786,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5034,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u100 Z1848 100),Z6823,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2694,(R Z7759 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4099,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1125,(R (R (R Z5364 u26 26) u90 90) u107 107),Z1125,Z1125⟩,⟨(R u7 Z1986 7),(R Z6972 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u1 Z389 1),(R Z4419 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1389,Z5519,Z1389,Z1389⟩,⟨(R (R Z2268 u36 36) u42 42),Z7212,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,Z3328⟩,⟨⟨(R u80 Z681 80),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u80 Z1635 80),(R Z5842 u127 127),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2507,(R Z7527 u28 28),Z2507,Z2507⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z977 20),(R Z5221 u127 127),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u100 Z1864 100),(R Z6847 u28 28),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7849,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z293,(R (R Z4259 u26 26) u90 90),Z293,Z293⟩,⟨(R u71 Z1161 71),(R (R Z5395 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),(R Z6999 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3031 57)⟩,⟨⟨(R Z462 u42 42),Z4532,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1471 u30 30),Z5602,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7250 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3382⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4831 u76 76),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u1 Z1663 1),Z6589,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2581,(R Z7590 u28 28),Z2581,Z2581⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1054,Z5285,Z1054,Z1054⟩,⟨(R u117 Z1909 117),Z6894,(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z2825⟩,⟨⟨(R u71 Z319 71),(R (R Z4292 u26 26) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u56 Z1197 56),Z5429,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u57 Z2099 57),Z7040,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3116⟩,⟨⟨(R Z545 u107 107),Z4623,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u126 Z1541 126),Z5725,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2415,(R Z7343 u28 28),Z2415,Z2415⟩,Z3441⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z4881 u76 76),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R Z1735 u36 36),Z6750,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2629,(R Z7650 u28 28),Z2629,Z2629⟩,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4032 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1101 u30 30),(R (R Z5329 u26 26) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1951,Z6920,Z1951,Z1951⟩,(R u56 Z2897 56)⟩,⟨⟨(R u7 Z337 7),Z4343,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),(R Z5479 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2194,Z7125,Z2194,Z2194⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,⟨⟨Z638,(R Z4706 u127 127),Z638,Z638⟩,⟨Z1584,(R (R Z5801 u107 107) u127 127),Z1584,Z1584⟩,⟨Z2459,Z7497,Z2459,Z2459⟩,Z3512⟩,⟨⟨(R u65 Z849 65),(R (R Z4944 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1756 106),Z6802,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2661,Z7731,Z2661,Z2661⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3823,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z943,(R (R Z5194 u26 26) u90 90),Z943,Z943⟩,⟨(R u100 Z1852 100),Z6833,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7764 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z247,(R (R Z4191 u26 26) u90 90),Z247,Z247⟩,⟨Z1129,(R (R Z5368 u26 26) u90 90),Z1129,Z1129⟩,⟨(R u7 Z1993 7),Z6978,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z415 65),Z4439,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1393,(R Z5552 u107 107),Z1393,Z1393⟩,⟨(R u100 Z2285 100),Z7223,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3341⟩,⟨⟨(R u80 Z692 80),(R Z4800 u76 76),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u80 Z1640 80),(R Z5862 u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u121 Z2535 121),Z7558,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z986 20),Z5239,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u100 Z1868 100),Z6878,(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R u62 (R u56 Z2783 56) 62)⟩,⟨⟨Z297,(R (R Z4264 u26 26) u90 90),Z297,Z297⟩,⟨(R u71 Z1169 71),(R (R Z5401 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u56 Z2044 56),Z7010,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u121 Z3046 121)⟩,⟨⟨Z493,(R Z4590 u107 107),Z493,Z493⟩,⟨Z1479,(R (R Z5624 u107 107) u127 127),Z1479,Z1479⟩,⟨(R u62 Z2351 62),Z7258,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3388⟩,⟨⟨(R u71 Z746 71),(R Z4853 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),Z6713,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2590,(R Z7594 u28 28),Z2590,Z2590⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3883,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u117 Z1064 117),(R Z5302 u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1924,Z6898,Z1924,Z1924⟩,(R u56 Z2834 56)⟩,⟨⟨(R u71 Z324 71),(R (R Z4306 u26 26) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1222,Z5436,Z1222,Z1222⟩,⟨(R u121 Z2126 121),Z7082,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3120 u122 122)⟩,⟨⟨Z561,(R Z4647 u127 127),Z561,Z561⟩,⟨Z1554,Z5736,Z1554,Z1554⟩,⟨Z2426,(R Z7359 u28 28),Z2426,Z2426⟩,Z3447⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R Z4888 u76 76) u127 127),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R u106 (R u100 Z1740 100) 106),Z6761,(R u106 (R u100 Z1740 100) 106),(R u106 (R u100 Z1740 100) 106)⟩,⟨Z2640,(R Z7691 u28 28),Z2640,Z2640⟩,Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4058 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1106,(R (R Z5334 u26 26) u90 90),Z1106,Z1106⟩,⟨Z1960,Z6925,Z1960,Z1960⟩,(R u57 Z2933 57)⟩,⟨⟨(R u7 Z344 7),Z4364,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1363 u28 28),Z5488,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2207,Z7155,Z2207,Z2207⟩,(R Z3234 u64 64)⟩,⟨⟨Z647,(R (R Z4750 u76 76) u127 127),Z647,Z647⟩,⟨Z1600,(R (R Z5810 u107 107) u127 127),Z1600,Z1600⟩,⟨(R (R Z2478 u16 16) u64 64),Z7506,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3521⟩,⟨⟨(R u65 Z856 65),(R (R Z4950 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1779,Z6807,Z1779,Z1779⟩,⟨Z2665,(R Z7740 u28 28),Z2665,Z2665⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3827,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z966 u84 84),(R (R Z5200 u26 26) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u100 Z1856 100),Z6838,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u117 Z2751 117),(R Z7768 u28 28),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z269,Z4231,Z269,Z269⟩,⟨(R u7 Z1139 7),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2007 71),Z6986,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u65 Z424 65),(R Z4467 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5566,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2318,Z7235,Z2318,Z2318⟩,Z3355⟩,⟨⟨(R u7 Z716 7),(R Z4813 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u80 Z1644 80),(R Z6195 u28 28),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7572,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u20 Z996 20) u28 28),Z5245,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1893,Z6885,Z1893,Z1893⟩,(R u62 Z2790 62)⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4279 u26 26) u90 90) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5407 u26 26) u90 90) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z2061 100),Z7021,(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3071⟩,⟨⟨Z514,(R Z4596 u107 107),Z514,Z514⟩,⟨(R Z1495 u125 125),Z5632,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u62 Z2364 62),Z7291,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3415⟩,⟨⟨(R u80 Z787 80),(R (R Z4868 u76 76) u107 107),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u65 Z1698 65),Z6720,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2607 u122 122),Z7615,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z3986 u26 26) u76 76) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,(R (R (R Z5318 u26 26) u90 90) u107 107),Z1077,Z1077⟩,⟨Z1931,Z6905,Z1931,Z1931⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4311 u26 26) u90 90) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5442 u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u106 Z2171 106),(R Z7097 u28 28),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z621,Z4656,Z621,Z621⟩,⟨Z1564,(R Z5742 u127 127),Z1564,Z1564⟩,⟨(R Z2449 u107 107),Z7390,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3455⟩,⟨⟨(R u1 Z823 1),(R (R Z4921 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 Z1746 106),Z6772,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2646,(R Z7695 u28 28),Z2646,Z2646⟩,Z3732⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4064,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1114,(R (R Z5341 u26 26) u90 90),Z1114,Z1114⟩,⟨(R Z1971 u110 110),Z6947,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z364 71),(R Z4387 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1373,Z5501,Z1373,Z1373⟩,⟨Z2242,Z7171,Z2242,Z2242⟩,(R u126 Z3306 126)⟩,⟨⟨Z657,(R (R (R Z4784 u26 26) u76 76) u90 90),Z657,Z657⟩,⟨(R Z1604 u127 127),Z5821,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u80 Z2487 80),Z7515,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3528⟩,⟨⟨(R u20 Z877 20),Z4973,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1791,Z6812,Z1791,Z1791⟩,⟨(R u20 Z2670 20),(R Z7748 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3832,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z971 20),(R (R Z5206 u26 26) u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u100 Z1860 100),(R Z6843 u28 28),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u117 Z2761 117),Z7827,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z289,(R Z4251 u127 127),Z289,Z289⟩,⟨(R u7 Z1146 7),(R (R (R (R Z5389 u26 26) u90 90) u107 107) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),(R Z6994 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z431 65),Z4524,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,(R Z5586 u127 127),Z1447,Z1447⟩,⟨Z2332,Z7245,Z2332,Z2332⟩,Z3375⟩,⟨⟨(R u7 Z723 7),(R (R Z4825 u76 76) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u80 Z1651 80),Z6513,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7584,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1047 u53 53),Z5266,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u117 Z1900 117),Z6890,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨(R u7 Z315 7),(R (R Z4284 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u20 Z1187 20),(R Z5422 u107 107),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u100 Z2074 100),Z7026,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R Z540 u76 76),(R Z4614 u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1499 u125 125),(R Z5652 u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2404,(R Z7322 u28 28),Z2404,Z2404⟩,Z3425⟩,⟨⟨(R u80 Z799 80),(R (R Z4874 u76 76) u107 107),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u65 Z1704 65),Z6735,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z7632,Z2613,Z2613⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4014 u76 76) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,(R (R Z5322 u26 26) u90 90),Z1088,Z1088⟩,⟨Z1945,Z6914,Z1945,Z1945⟩,(R u56 Z2884 56)⟩,⟨⟨(R u71 Z332 71),Z4328,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1274 121),Z5458,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R u106 Z2186 106) u122 122),Z7104,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨Z629,Z4676,Z629,Z629⟩,⟨Z1579,(R (R Z5795 u107 107) u127 127),Z1579,Z1579⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7491 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3501⟩,⟨⟨(R u65 Z840 65),(R (R Z4938 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 (R u100 Z1752 100) 106),(R Z6796 u28 28),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨Z2656,Z7724,Z2656,Z2656⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4079,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1119,(R (R Z5346 u26 26) u90 90),Z1119,Z1119⟩,⟨(R Z1976 u110 110),Z6955,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4399,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1378,(R Z5512 u107 107),Z1378,Z1378⟩,⟨Z2261,Z7203,Z2261,Z2261⟩,Z3323⟩,⟨⟨(R Z677 u30 30),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5831 u127 127),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2498 80),Z7520,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3572⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5006,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1817 u107 107),Z6816,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 Z2677 56),(R Z7753 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3778⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32091 ok32091)
