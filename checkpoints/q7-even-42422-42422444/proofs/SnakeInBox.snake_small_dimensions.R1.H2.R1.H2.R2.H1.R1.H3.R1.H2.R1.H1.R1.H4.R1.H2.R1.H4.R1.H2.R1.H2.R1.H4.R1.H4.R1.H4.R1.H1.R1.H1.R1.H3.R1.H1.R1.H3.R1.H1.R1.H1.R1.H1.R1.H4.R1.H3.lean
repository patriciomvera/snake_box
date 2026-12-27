import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s34040 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 12953329821) (lf 136354475212896) (lf 12953329821) (lf 12953329821)) (node (lf 6778691653) (lf 8191075021639542636556) (lf 6778691653) (lf 6778691653)) (node (lf 6913024067) (lf 891820490707484740) (lf 6913024067) (lf 6913024067))) (node (node (lf 81000834017446539126980612) (lf 9150395794262824747036) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96768164659336) (lf 9371981929517390020684) (lf 96768164659336) (lf 96768164659336)) (node (lf 1679437) (lf 7674737328758622568468) (lf 1679437) (lf 1679437)) (node (lf 130857656139946) (lf 972891875701358672) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 14161191059) (lf 9150422824656682041388) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 9150666049822886068324) (lf 1450033) (lf 1450033)) (node (lf 1080987069898653840) (lf 882790196339834906) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 1859795)) (node (node (lf 50031738724379) (lf 8855419039062914973748) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276699) (lf 891813890416492552) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967070875) (lf 7674737337554715590692) (lf 14967070875) (lf 14967070875)) (lf 3195157))) (node (node (node (lf 1597575) (lf 14227767307) (lf 1597575) (lf 1597575)) (node (lf 11476967587) (lf 139654620758136) (lf 11476967587) (lf 11476967587)) (node (lf 56630151012419) (lf 909828289194442764) (lf 56630151012419) (lf 56630151012419)) (node (lf 57181383196708) (lf 114361558171728) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 647185) (lf 8486367050803601473564) (lf 647185) (lf 647185)) (node (lf 129204227498147) (lf 8855464092651374805076) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912724033677) (lf 7010483406417541988374) (lf 114912724033677) (lf 114912724033677)) (lf 110621361574202983892762670)) (node (node (lf 14295408787) (lf 9371927868729675431980) (lf 14295408787) (lf 14295408787)) (node (lf 11879686289) (lf 5903588682303826657288) (lf 11879686289) (lf 11879686289)) (node (lf 48933972254741) (lf 7305676353091263610912) (lf 48933972254741) (lf 48933972254741)) (lf 8121139304)) (node (node (lf 1286173) (lf 9371999930721760002100) (lf 1286173) (lf 1286173)) (node (lf 140200686117051) (lf 7453376393276635529224) (lf 140200686117051) (lf 140200686117051)) (node (lf 1745101) (lf 7969885243834116915238) (lf 1745101) (lf 1745101)) (lf 3244321))) (node (node (node (lf 10000343173) (lf 1008922873824018516) (lf 10000343173) (lf 10000343173)) (node (lf 12148056227) (lf 9150666026733141884986) (lf 12148056227) (lf 12148056227)) (node (lf 7047012361) (lf 7969903243938975268876) (lf 7047012361) (lf 7047012361)) (node (lf 135805726941383) (lf 8191264200311683235902) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695919) (lf 8634085118581622439964) (lf 1695919) (lf 1695919)) (node (lf 26391299309580) (lf 8486529214475047567450) (lf 26391299309580) (lf 26391299309580)) (node (lf 14027448519) (lf 882787997316579350) (lf 14027448519) (lf 14027448519)) (lf 140203773452463)) (node (node (lf 1252017190627065862) (lf 116560312827956) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12148170899) (lf 666607518621007880) (lf 12148170899) (lf 12148170899)) (node (lf 14564253847) (lf 7674701306558673305632) (lf 14564253847) (lf 14564253847)) (lf 140204310388927)) (node (node (lf 2214846487) (lf 126456722931776) (lf 2214846487) (lf 2214846487)) (node (lf 4362469408) (lf 5534689831825006821388) (lf 4362469408) (lf 4362469408)) (node (lf 140202833862863) (lf 8781505956480817807402) (lf 140202833862863) (lf 140202833862863)) (lf 3309867))) (node (node (node (lf 1368199) (lf 1144040757645852683) (lf 1368199) (lf 1368199)) (node (lf 1324114368627269638) (lf 8634031101774372962380) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 58829979639883) (lf 7453205263087864905748) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642341) (lf 936856481612562500) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14026940557) (lf 7822230229749414133804) (lf 14026940557) (lf 14026940557)) (node (lf 3154468903) (lf 9371972933313251541088) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192781) (lf 7674566195271317061658) (lf 62128917192781) (lf 62128917192781)) (lf 132507191877809)) (node (node (lf 14563942549) (lf 8265060178308352278580) (lf 14563942549) (lf 14563942549)) (node (lf 101167217803412) (lf 7305631303900850290696) (lf 101167217803412) (lf 101167217803412)) (node (lf 8120967257) (lf 8781559994178788212768) (lf 8120967257) (lf 8120967257)) (lf 3211529)) (node (node (lf 12819095703) (lf 126458065109076) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 8781316788803793485836) (lf 13624713411) (lf 13624713411)) (node (lf 53332622835744) (lf 7453367408067613327408) (lf 53332622835744) (lf 53332622835744)) (lf 3195211)))) (node (node (node (node (lf 286731) (lf 10470088732) (lf 286731) (lf 286731)) (node (lf 12953329809) (lf 131956697071716) (lf 12953329809) (lf 12953329809)) (node (lf 125908377247941) (lf 6272640659568023879692) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789603) (lf 107764488405060) (lf 15369789603) (lf 15369789603))) (node (node (lf 112711552868493) (lf 112160655638556) (lf 112711552868493) (lf 112711552868493)) (node (lf 1400875) (lf 9372062994310682837068) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 7674755343157132083220) (lf 44535388872717) (lf 44535388872717)) (lf 1957999)) (node (node (lf 12013756563) (lf 9150503889449974857772) (lf 12013756563) (lf 12013756563)) (node (lf 35737416605713) (lf 9150639029324633423974) (lf 35737416605713) (lf 35737416605713)) (node (lf 6107586627) (lf 7969903251635556663322) (lf 6107586627) (lf 6107586627)) (lf 2023543)) (node (node (lf 85232590957989897477251082) (lf 9150593965840568942644) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 104466155454618) (lf 999900281473581064) (lf 104466155454618) (lf 104466155454618)) (node (lf 122610245066955) (lf 909817291662245924) (lf 122610245066955) (lf 122610245066955)) (lf 3227927))) (node (node (node (lf 873787397950718084) (lf 15301640203) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12013854883) (lf 8634031091878768312378) (lf 12013854883) (lf 12013854883)) (node (lf 15503777987) (lf 7453340366678639755276) (lf 15503777987) (lf 15503777987)) (node (lf 125909249589412) (lf 7305793463174249873470) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 647199) (lf 8633995046589074866204) (lf 647199) (lf 647199)) (node (lf 129205167022243) (lf 8855473099850629562452) (lf 129205167022243) (lf 129205167022243)) (node (lf 1695823) (lf 7453223278585886048278) (lf 1695823) (lf 1695823)) (lf 132507192090799)) (node (node (lf 12147990677) (lf 9150593961442522431532) (lf 12147990677) (lf 12147990677)) (node (lf 132503030833297) (lf 7674476113383164837896) (lf 132503030833297) (lf 132503030833297)) (node (lf 48384216432660) (lf 7453277327278972731424) (lf 48384216432660) (lf 48384216432660)) (lf 16712122552)) (node (node (lf 18143888187405) (lf 116560715481146) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200551866527) (lf 891787499989942280) (lf 140200551866527) (lf 140200551866527)) (node (lf 1826911) (lf 8191264187117543702566) (lf 1826911) (lf 1826911)) (lf 3195173))) (node (node (node (lf 11074117765) (lf 1117009264881107028) (lf 11074117765) (lf 11074117765)) (node (lf 12148121765) (lf 8265096213702441074752) (lf 12148121765) (lf 12148121765)) (node (lf 7047159877) (lf 936825695286984716) (lf 7047159877) (lf 7047159877)) (node (lf 1108016365720846534) (lf 8191291221909447508030) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 2214731789) (lf 8634103132980131954716) (lf 2214731789) (lf 2214731789)) (node (lf 97318390292621) (lf 9371972930014716657754) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 8191246163922941165590) (lf 14966972619) (lf 14966972619)) (lf 9372026984762365821102)) (node (node (lf 10805764245) (lf 126455917625396) (lf 10805764245) (lf 10805764245)) (node (lf 1482805) (lf 7453160220494521352200) (lf 1482805) (lf 1482805)) (node (lf 16577716375) (lf 7305793446681575456800) (lf 16577716375) (lf 16577716375)) (lf 140204243271870)) (node (node (lf 4228112411) (lf 116561923440716) (lf 4228112411) (lf 4228112411)) (node (lf 106115288670369) (lf 6124985642184786214924) (lf 106115288670369) (lf 106115288670369)) (node (lf 140202699612367) (lf 7674737340853250474026) (lf 140202699612367) (lf 140202699612367)) (lf 3260721))) (node (node (node (lf 9731907717) (lf 7822194192156302082076) (lf 9731907717) (lf 9731907717)) (node (lf 11879637157) (lf 9150566957436944203852) (lf 11879637157) (lf 11879637157)) (node (lf 99740291233317385788735498) (lf 7453250299084138692628) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 1071964470836527172) (lf 1925227) (lf 1925227))) (node (node (lf 11879587985) (lf 9150395803058917769260) (lf 11879587985) (lf 11879587985)) (node (lf 7449468967) (lf 9150639026026098540640) (lf 7449468967) (lf 7449468967)) (node (lf 123709085573325) (lf 7453250302382673575962) (lf 123709085573325) (lf 123709085573325)) (lf 132507124760752)) (node (node (lf 12416458889) (lf 8855355988668131672116) (lf 12416458889) (lf 12416458889)) (node (lf 16711622837) (lf 7305649318299359805448) (lf 16711622837) (lf 16711622837)) (node (lf 16711950553) (lf 7453232293481722200100) (lf 16711950553) (lf 16711950553)) (lf 3178765)) (node (node (lf 35736342749213) (lf 139652204838996) (lf 35736342749213) (lf 35736342749213)) (node (lf 14161600707) (lf 828747003226963980) (lf 14161600707) (lf 14161600707)) (node (lf 123710025179345) (lf 7674755358550294872112) (lf 123710025179345) (lf 123710025179345)) (lf 3211615)))) (node (node (node (node (lf 548899) (lf 1116978478555529244) (lf 548899) (lf 548899)) (node (lf 8265006124671624773776) (lf 131956831289446) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 954875284410613892) (lf 8781397853597086302220) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15772442819) (lf 999907981276201030) (lf 15772442819) (lf 15772442819))) (node (node (lf 774704907479523460) (lf 125354795368476) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 90067113590792198824411146) (lf 9371927890719907987540) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 43985633050636) (lf 8781559987581718446100) (lf 43985633050636) (lf 43985633050636)) (lf 62129856897103)) (node (node (lf 29139004465171) (lf 8412670155297269645356) (lf 29139004465171) (lf 29139004465171)) (node (lf 11216124835161333678096) (lf 9372063008604333998182) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1794259) (lf 936833391868379162) (lf 1794259) (lf 1794259)) (lf 17114800375)) (node (node (lf 120409073885339) (lf 8855464075059188760628) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564735) (lf 7453340364479616499720) (lf 1564735) (lf 1564735)) (node (lf 999919527894007962) (lf 7453250308979743342630) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162395))) (node (node (node (lf 2483101701) (lf 17046683659) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 9150593969139103825978) (lf 1351717) (lf 1351717)) (node (lf 5973270597) (lf 7305793435686459179020) (lf 5973270597) (lf 5973270597)) (node (lf 61029942616135) (lf 882809987549134910) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1302673) (lf 8486457122796149047324) (lf 1302673) (lf 1302673)) (node (lf 1053944578930204834) (lf 9150639019429028773972) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7449747535) (lf 7453277321781414592534) (lf 7449747535) (lf 7449747535)) (lf 140203907735759)) (node (node (lf 14295670933) (lf 9150611975841031946284) (lf 14295670933) (lf 14295670933)) (node (lf 132504104607889) (lf 6124985639985762959368) (lf 132504104607889) (lf 132504104607889)) (node (lf 119311307415701) (lf 891813892027105312) (lf 119311307415701) (lf 119311307415701)) (lf 2089087)) (node (node (lf 17594132365324) (lf 128655343566906) (lf 17594132365324) (lf 17594132365324)) (node (lf 9371810785588751483038) (lf 8191264170624869285896) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 105785658228184424664121374) (lf 7305703380186586021930) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3227943))) (node (node (node (lf 13221798021) (lf 1035951068658057312) (lf 13221798021) (lf 13221798021)) (node (lf 15369412773) (lf 9371900858127027437632) (lf 15369412773) (lf 15369412773)) (node (lf 5973352457) (lf 828747003763834900) (lf 5973352457) (lf 5973352457)) (node (lf 1108016365720617126) (lf 999903577860980798) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 3288473609) (lf 8634112140179386712092) (lf 3288473609) (lf 3288473609)) (node (lf 96768634470540) (lf 9150639022727563657306) (lf 96768634470540) (lf 96768634470540)) (node (lf 16040845519) (lf 909809595080851478) (lf 16040845519) (lf 16040845519)) (lf 62129856913489)) (node (node (lf 10805764233) (lf 139650057355316) (lf 10805764233) (lf 10805764233)) (node (lf 29140413874196) (lf 5903651732698609958920) (lf 29140413874196) (lf 29140413874196)) (node (lf 1108007568621060246) (lf 7453376406470775062560) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3162371)) (node (node (lf 6375858207) (lf 126457528238156) (lf 6375858207) (lf 6375858207)) (node (lf 106115624206496) (lf 7010429357724455305228) (lf 106115624206496) (lf 106115624206496)) (node (lf 9371954918371161129118) (lf 909820590197129258) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3277119))) (node (node (node (lf 221195) (lf 9371720694350722990108) (lf 221195) (lf 221195)) (node (lf 11879637129) (lf 9150593979034708475980) (lf 11879637129) (lf 11879637129)) (node (lf 129207314784459) (lf 909828289731313684) (lf 129207314784459) (lf 129207314784459)) (node (lf 60480320782378) (lf 7969930297422576746566) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1204243) (lf 119858310889516) (lf 1204243) (lf 1204243)) (node (lf 12819243183) (lf 9372063005305799114848) (lf 12819243183) (lf 12819243183)) (node (lf 123709085556881) (lf 882806692369694746) (lf 123709085556881) (lf 123709085556881)) (lf 974899)) (node (node (lf 828750302433935496) (lf 8412670159695316156468) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 2039993) (lf 7674593206973476683784) (lf 2039993) (lf 2039993)) (node (lf 1794139) (lf 101166076461092) (lf 1794139) (lf 1794139)) (lf 3293453)) (node (node (lf 10625612834976808796176) (lf 128657491050586) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8338874188302428700867) (lf 7674539165976971395084) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101272225) (lf 8781560002974881234992) (lf 15101272225) (lf 15101272225)) (lf 3162479)))) (node (node (node (node (lf 1335429) (lf 12482723851) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 136355146301546) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 7453277316283856453644) (lf 1630279) (lf 1630279)) (node (lf 57731139018789) (lf 999910180299456586) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 918828892453707908) (lf 136349911810076) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 90068884532267569981440010) (lf 9150593983432754987092) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13758980293) (lf 999880488116797460) (lf 13758980293) (lf 13758980293)) (lf 110621361578709332567834670)) (node (node (lf 10182836931262867980292) (lf 9371900847131911159852) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953460911) (lf 9372063014101892137072) (lf 12953460911) (lf 12953460911)) (node (lf 14698569875) (lf 738678306798600224) (lf 14698569875) (lf 14698569875)) (lf 2089207)) (node (node (lf 981871590655615122) (lf 8855473082258443518004) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11732417495893935505438) (lf 7305793433487435923464) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1794205) (lf 7231979452087373643814) (lf 1794205) (lf 1794205)) (lf 3293467))) (node (node (node (lf 2483200005) (lf 1035940071326973963) (lf 2483200005) (lf 2483200005)) (node (lf 55528894275589) (lf 9150611983537613340730) (lf 55528894275589) (lf 55528894275589)) (node (lf 7047094343) (lf 7674737324360576057356) (lf 7047094343) (lf 7047094343)) (node (lf 61029808136231) (lf 7969885257028256448574) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433735) (lf 9150566931048665137180) (lf 1433735) (lf 1433735)) (node (lf 26941055131661) (lf 9372062998708729348180) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 7453340372176197894166) (lf 6375989319) (lf 6375989319)) (lf 131407411994799)) (node (node (lf 1237015) (lf 9371999926323713490988) (lf 1237015) (lf 1237015)) (node (lf 3557187619) (lf 7453151213295266594824) (lf 3557187619) (lf 3557187619)) (node (lf 14967054535) (lf 101165808025632) (lf 14967054535) (lf 14967054535)) (lf 69826908110910)) (node (node (lf 10537312397) (lf 116561118134336) (lf 10537312397) (lf 10537312397)) (node (lf 35738356162593) (lf 936823496263729160) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202833862875) (lf 7231979454286396899370) (lf 140202833862875) (lf 140202833862875)) (lf 3162411))) (node (node (node (lf 319495) (lf 1144039658134208523) (lf 319495) (lf 319495)) (node (lf 125906229436549) (lf 9150666030031676768320) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 7674539170375017906196) (lf 1663051) (lf 1663051)) (node (lf 7047274597) (lf 891820485338775620) (lf 7047274597) (lf 7047274597))) (node (node (lf 5436219409) (lf 9371999917527620468764) (lf 5436219409) (lf 5436219409)) (node (lf 3288719403) (lf 8486529217773582450784) (lf 3288719403) (lf 3288719403)) (node (lf 7583965263) (lf 828750302701420570) (lf 7583965263) (lf 7583965263)) (lf 62129789796432)) (node (node (lf 14563860617) (lf 7822284277342989189172) (lf 14563860617) (lf 14563860617)) (node (lf 101167217918116) (lf 7674539163777948139528) (lf 101167217918116) (lf 101167217918116)) (node (lf 1777753) (lf 7674755349754201849888) (lf 1777753) (lf 1777753)) (lf 3260675)) (node (node (lf 14966595743) (lf 139651667968076) (lf 14966595743) (lf 14966595743)) (node (lf 5033730115) (lf 7674512144379207122956) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 101166881767472) (lf 53332689952801) (lf 53332689952801)) (lf 3260743))) (node (node (node (lf 24740957921293) (lf 8264952078723155656732) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416491657) (lf 8855464088253328293964) (lf 12416491657) (lf 12416491657)) (node (lf 1053955576194228418) (lf 7305793440084505690132) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 131407411962027) (lf 999907975907491910) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5570256915) (lf 128654404042796) (lf 5570256915) (lf 5570256915)) (node (lf 16040452267) (lf 9371981942711529554020) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322190992) (lf 7453340374375221149722) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 64877763379250)) (node (node (lf 972878685320429704) (lf 9371900851529957670964) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 34088820293658) (lf 7453250292487068925960) (lf 34088820293658) (lf 34088820293658)) (node (lf 51683154018330) (lf 855774096133701668) (lf 51683154018330) (lf 51683154018330)) (lf 3260687)) (node (node (lf 12953329823) (lf 125359358771296) (lf 12953329823) (lf 12953329823)) (node (lf 55530505150531) (lf 7010483400919983849484) (lf 55530505150531) (lf 55530505150531)) (node (lf 1859683) (lf 936853188446388286) (lf 1859683) (lf 1859683)) (lf 3285391))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 15100813469) (lf 139653010145376) (lf 15100813469) (lf 15100813469)) (node (lf 55531042086981) (lf 720652913172807692) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504023779) (lf 909834889216999492) (lf 15504023779) (lf 15504023779))) (node (node (lf 81000834017453136398098442) (lf 9371756723147742019612) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 101166211170440) (lf 9150639015030982262860) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535388921925) (lf 7969885233938512265236) (lf 44535388921925) (lf 44535388921925)) (node (lf 130857655943338) (lf 999913473465630800) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 10403111059) (lf 7822284272944942678060) (lf 10403111059) (lf 10403111059)) (node (lf 35737416622125) (lf 9372026978707803340900) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728595) (lf 7674737332057157451802) (lf 1728595) (lf 1728595)) (lf 1859763)) (node (node (lf 32437673615379) (lf 9150566944242804670516) (lf 32437673615379) (lf 32437673615379)) (node (lf 105015911211163) (lf 909828288926007304) (lf 105015911211163) (lf 105015911211163)) (node (lf 14698569931) (lf 7674755351953225105444) (lf 14698569931) (lf 14698569931)) (lf 3227925))) (node (node (node (lf 1335443) (lf 14630469643) (lf 1335443) (lf 1335443)) (node (lf 12013838499) (lf 9150449853951027707962) (lf 12013838499) (lf 12013838499)) (node (lf 12027736546106338197510) (lf 936849886958714892) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 125909316706469) (lf 999917876880851032) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 385035) (lf 9150449837458353291292) (lf 385035) (lf 385035)) (node (lf 129205167038635) (lf 9150611997831264501844) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027432077) (lf 7305631311597431685142) (lf 14027432077) (lf 14027432077)) (lf 132507192090855)) (node (node (lf 99516339626131) (lf 8486511174787770613804) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174686381) (lf 7231754255613330292744) (lf 16174686381) (lf 16174686381)) (node (lf 48384216547396) (lf 7453250305681208459296) (lf 48384216547396) (lf 48384216547396)) (lf 8121139288)) (node (node (lf 18143888236565) (lf 9150666023434607001652) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200686117039) (lf 7674737322161552801800) (lf 140200686117039) (lf 140200686117039)) (node (lf 1745053) (lf 891803992664358950) (lf 1745053) (lf 1745053)) (lf 3277089))) (node (node (node (lf 11074084997) (lf 1008922871206674443) (lf 11074084997) (lf 11074084997)) (node (lf 15369281699) (lf 9372062984415078187066) (lf 15369281699) (lf 15369281699)) (node (lf 5973352517) (lf 8191264172823892541452) (lf 5973352517) (lf 5973352517)) (node (lf 135805726941351) (lf 909831585313407038) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 927837191354318982) (lf 8855446047466539712540) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 24741830492172) (lf 8634103167064992415834) (lf 24741830492172) (lf 24741830492172)) (node (lf 14966989007) (lf 7453376400973216923670) (lf 14966989007) (lf 14966989007)) (lf 9372026984762366017742)) (node (node (lf 10671546515) (lf 119858847760436) (lf 10671546515) (lf 10671546515)) (node (lf 12550824099) (lf 5903633718300100444168) (lf 12550824099) (lf 12550824099)) (node (lf 14967005383) (lf 7969849211738563002400) (lf 14967005383) (lf 14967005383)) (lf 140204310257855)) (node (node (lf 4228128799) (lf 128655746220096) (lf 4228128799) (lf 4228128799)) (node (lf 106115691389105) (lf 5682263784414951669772) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202833862815) (lf 7453367404769078444074) (lf 140202833862815) (lf 140202833862815)) (lf 3178801))) (node (node (node (lf 1630343) (lf 1117024658043895920) (lf 1630343) (lf 1630343)) (node (lf 15503515811) (lf 8855392030659290234956) (lf 15503515811) (lf 15503515811)) (node (lf 99739700883462732043010058) (lf 7674566191972782178324) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584161893) (lf 8191327254005001420868) (lf 7584161893) (lf 7584161893))) (node (node (lf 10805715081) (lf 8412526040109193527340) (lf 10805715081) (lf 10805715081)) (node (lf 4228243499) (lf 8855473106447699329120) (lf 4228243499) (lf 4228243499)) (node (lf 7584096337) (lf 720660609754202138) (lf 7584096337) (lf 7584096337)) (lf 16175186128)) (node (node (lf 12416360585) (lf 8412634130898297126964) (lf 12416360585) (lf 12416360585)) (node (lf 12953526453) (lf 7453205256490795139080) (lf 12953526453) (lf 12953526453)) (node (lf 15101272277) (lf 936836690403262496) (lf 15101272277) (lf 15101272277)) (lf 3227913)) (node (node (lf 14966579351) (lf 128657088397396) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 7305586270103599759372) (lf 14161584323) (lf 14161584323)) (node (lf 53332220182560) (lf 7453376415266868084784) (lf 53332220182560) (lf 53332220182560)) (lf 3342667)))) (node (node (node (node (lf 548875) (lf 10469212171) (lf 548875) (lf 548875)) (node (lf 15100813457) (lf 136354743648356) (lf 15100813457) (lf 15100813457)) (node (lf 125907840311429) (lf 7305658327697637818380) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772475619) (lf 909835988728627270) (lf 15772475619) (lf 15772475619))) (node (node (lf 95118293049477) (lf 116558702215196) (lf 95118293049477) (lf 95118293049477)) (node (lf 32438747504683) (lf 8265123246295321624660) (lf 32438747504683) (lf 32438747504683)) (node (lf 43985633099844) (lf 7969903248337021779988) (lf 43985633099844) (lf 43985633099844)) (lf 62129856929895)) (node (node (lf 14161240211) (lf 9371864818334892130348) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446957) (lf 9371999958209550696550) (lf 62126769446957) (lf 62126769446957)) (node (lf 1745107) (lf 8191264180520473935898) (lf 1745107) (lf 1745107)) (lf 8523817079)) (node (node (lf 85232590957989897410068490) (lf 9371954894725486215220) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 104466155389082) (lf 101164197412872) (lf 104466155389082) (lf 104466155389082)) (node (lf 122610245066907) (lf 8781559996377811468324) (lf 122610245066907) (lf 122610245066907)) (lf 3277079))) (node (node (node (lf 1089541) (lf 15704580202) (lf 1089541) (lf 1089541)) (node (lf 15235080355) (lf 9150539925943575281722) (lf 15235080355) (lf 15235080355)) (node (lf 15503843527) (lf 7674701295563557027852) (lf 15503843527) (lf 15503843527)) (node (lf 125909249589412) (lf 7453367415764194721854) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 647215) (lf 9150503880653881835548) (lf 647215) (lf 647215)) (node (lf 837765199746654370) (lf 9150621005030519259220) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 5436465227) (lf 7453232285785140805654) (lf 5436465227) (lf 5436465227)) (lf 140203907735783)) (node (node (lf 14295474325) (lf 9371954890327439704108) (lf 14295474325) (lf 14295474325)) (node (lf 12953460881) (lf 630578721601978376) (lf 12953460881) (lf 12953460881)) (node (lf 117112149942421) (lf 792721502327144480) (lf 117112149942421) (lf 117112149942421)) (lf 136905708208312)) (node (node (lf 17594132414484) (lf 123157785346106) (lf 17594132414484) (lf 17594132414484)) (node (lf 864796144299262110) (lf 8781541966586139164680) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690034767) (lf 909818391173873702) (lf 53332690034767) (lf 53332690034767)) (lf 3227941))) (node (node (node (lf 13221601413) (lf 1008926172358901850) (lf 13221601413) (lf 13221601413)) (node (lf 11611185285) (lf 8412670166292385923136) (lf 11611185285) (lf 11611185285)) (node (lf 5973254153) (lf 972854492306014220) (lf 5973254153) (lf 5973254153)) (node (lf 1108016365720846502) (lf 936853183077679166) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 3288473613) (lf 8855464061865049227292) (lf 3288473613) (lf 3288473613)) (node (lf 97318390243469) (lf 8855473103149164445786) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 891795196571336726) (lf 16040714443) (lf 16040714443)) (lf 9372026984762097385646)) (node (node (lf 10134659209) (lf 128654940913716) (lf 10134659209) (lf 10134659209)) (node (lf 29140480991253) (lf 7674521149379438624776) (lf 29140480991253) (lf 29140480991253)) (node (lf 16577519767) (lf 7453367399271520305184) (lf 16577519767) (lf 16577519767)) (lf 140204243140798)) (node (node (lf 6375596059) (lf 119860458373196) (lf 6375596059) (lf 6375596059)) (node (lf 869299194036617376) (lf 6272559594774731063308) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 140202699612319) (lf 7674755355251759988778) (lf 140202699612319) (lf 140202699612319)) (lf 3309873))) (node (node (node (lf 1122437) (lf 8412490002516081475612) (lf 1122437) (lf 1122437)) (node (lf 12416508069) (lf 8412724216084984234060) (lf 12416508069) (lf 12416508069)) (node (lf 129206509478091) (lf 7453277320681902964756) (lf 129206509478091) (lf 129206509478091)) (node (lf 61030076604459) (lf 7674755370644922777670) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14027071633) (lf 9371756731943835041836) (lf 14027071633) (lf 14027071633)) (node (lf 7449600047) (lf 9371999954911015813216) (lf 7449600047) (lf 7449600047)) (node (lf 132505178595533) (lf 7453277323980437848090) (lf 132505178595533) (lf 132505178595533)) (lf 16174940336)) (node (node (lf 14563942537) (lf 9150503893848021368884) (lf 14563942537) (lf 14563942537)) (node (lf 1581241) (lf 7453223270889304653832) (lf 1581241) (lf 1581241)) (node (lf 1843417) (lf 7453250307880231714852) (lf 1843417) (lf 1843417)) (lf 3195149)) (node (node (lf 53330676293663) (lf 123159932829786) (lf 53330676293663) (lf 53330676293663)) (node (lf 15235342531) (lf 7010456379322219577356) (lf 15235342531) (lf 15235342531)) (node (lf 123710025179297) (lf 7969903263730184568880) (lf 123710025179297) (lf 123710025179297)) (lf 3277151)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543085067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 136354877866086) (lf 1335331) (lf 1335331)) (node (lf 1026932878448541828) (lf 7305676342096147333132) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15772442787) (lf 108864000032838) (lf 15772442787) (lf 15772442787))) (node (node (lf 918820095555379332) (lf 126454307012636) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 90068884478223274941366282) (lf 8412724220483030745172) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082885) (lf 7969930269934786052116) (lf 114912724082885) (lf 114912724082885)) (lf 62129856897071)) (node (node (lf 46732801122323) (lf 8486457131592242069548) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702701) (lf 9150666053121420951658) (lf 11879702701) (lf 11879702701)) (node (lf 1728707) (lf 972862188887408666) (lf 1728707) (lf 1728707)) (lf 16712130791)) (node (node (lf 102815008776339) (lf 9150611980239078457396) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738356244527) (lf 7674701293364533772296) (lf 35738356244527) (lf 35738356244527)) (node (lf 1843419) (lf 7453277330577507614758) (lf 1843419) (lf 1843419)) (lf 3195163))) (node (node (node (lf 4630585349) (lf 1035930175722176523) (lf 4630585349) (lf 4630585349)) (node (lf 55528894275619) (lf 8486529196882861523002) (lf 55528894275619) (lf 55528894275619)) (node (lf 7047012421) (lf 7453367388276404027404) (lf 7047012421) (lf 7047012421)) (node (lf 61029942616103) (lf 8781532989073698357310) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1433745) (lf 9150539909450900865052) (lf 1433745) (lf 1433745)) (node (lf 1053944579064422562) (lf 9371999948313946046548) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5302214727) (lf 891813891356016662) (lf 5302214727) (lf 5302214727)) (lf 140203907735727)) (node (node (lf 99516339626117) (lf 8855473077860397006892) (lf 99516339626117) (lf 99516339626117)) (node (lf 8855301943827497320592) (lf 828743704423596040) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14295802005) (lf 909828290536620064) (lf 14295802005) (lf 14295802005)) (lf 69826975227999)) (node (node (lf 10537361557) (lf 131953878499386) (lf 10537361557) (lf 10537361557)) (node (lf 1144019871287591070) (lf 909801898499457032) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 12913288357932668928030) (lf 7453277332776530870314) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3260711))) (node (node (node (lf 1105927) (lf 1035951066443415563) (lf 1105927) (lf 1105927)) (node (lf 15369281669) (lf 9150566950839874437184) (lf 15369281669) (lf 15369281669)) (node (lf 7047094281) (lf 7010456383720266088468) (lf 7047094281) (lf 7047094281)) (node (lf 9076870067985174806694) (lf 1071961172301643838) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5435957257) (lf 8855473069064303984668) (lf 5435957257) (lf 5435957257)) (node (lf 95119165653132) (lf 9371999951612480929882) (lf 95119165653132) (lf 95119165653132)) (node (lf 1712209) (lf 8781559988681230073878) (lf 1712209) (lf 1712209)) (lf 62129856913457)) (node (node (lf 12416458903) (lf 8412553066105004310580) (lf 12416458903) (lf 12416458903)) (node (lf 3557064724) (lf 828747002958528520) (lf 3557064724) (lf 3557064724)) (node (lf 1108004269683425430) (lf 7674737335355692335136) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3195139)) (node (node (lf 10805829787) (lf 128656551526476) (lf 10805829787) (lf 10805829787)) (node (lf 106115221553312) (lf 7231790286609372577804) (lf 106115221553312) (lf 106115221553312)) (node (lf 1843297) (lf 8781559999676346351658) (lf 1843297) (lf 1843297)) (lf 3350935))) (node (node (node (lf 352267) (lf 98966515908636) (lf 352267) (lf 352267)) (node (lf 12416508041) (lf 9371954907919625748556) (lf 12416508041) (lf 12416508041)) (node (lf 129206509461699) (lf 936849887495585812) (lf 129206509461699) (lf 129206509461699)) (node (lf 58830449360938) (lf 936857581124190278) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1543675923) (lf 123156845821996) (lf 1543675923) (lf 1543675923)) (node (lf 16040468655) (lf 8634112179761805312100) (lf 16040468655) (lf 16040468655)) (node (lf 132505178579089) (lf 891813891624452122) (lf 132505178579089) (lf 132505178579089)) (lf 811091)) (node (node (lf 972865490509791368) (lf 8634031088580233429044) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1531963) (lf 7969741112153366380552) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 7231979450987862016036) (lf 52232909840411) (lf 52232909840411)) (lf 3162383)) (node (node (lf 10625756950164884652048) (lf 131956025983066) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1613893) (lf 693631315408535564) (lf 1613893) (lf 1613893)) (node (lf 15101206689) (lf 936845486496284720) (lf 15101206689) (lf 15101206689)) (lf 3211631)))) (node (node (node (node (lf 1597573) (lf 12885426187) (lf 1597573) (lf 1597573)) (node (lf 3422871587) (lf 139653681234026) (lf 3422871587) (lf 3422871587)) (node (lf 5302181955) (lf 855785093665898508) (lf 5302181955) (lf 5302181955)) (node (lf 57181383442500) (lf 111063023288394) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 139275) (lf 139648446742556) (lf 139275) (lf 139275)) (node (lf 102816082665643) (lf 9371954912317672259668) (lf 102816082665643) (lf 102816082665643)) (node (lf 112713566560397) (lf 5903651740395191353366) (lf 112713566560397) (lf 112713566560397)) (lf 110620845065368920025317422)) (node (node (lf 10182981046450943836164) (lf 8486484153190006341676) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16174686383) (lf 5460866824533992112136) (lf 16174686383) (lf 16174686383)) (node (lf 1744981) (lf 7305658338692754096160) (lf 1744981) (lf 1744981)) (lf 2023655)) (node (node (lf 981886983952629915) (lf 9150620987438333214772) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11732696719070832476190) (lf 7674728314962298044424) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1843413) (lf 7453340380972290916390) (lf 1843413) (lf 1843413)) (lf 3326235))) (node (node (node (lf 4630683653) (lf 1117004865827602439) (lf 4630683653) (lf 4630683653)) (node (lf 10773132750418740527108) (lf 9371972912422530613306) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5436399625) (lf 7969885229540465754124) (lf 5436399625) (lf 5436399625)) (node (lf 131407143526599) (lf 891817186803892286) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695879) (lf 9371927859933582409756) (lf 1695879) (lf 1695879)) (node (lf 24741897609229) (lf 8412724223781565628506) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 7305793441184017317910) (lf 7449731143) (lf 7449731143)) (lf 140203773485263)) (node (node (lf 1252017190627065862) (lf 9150666019036560490540) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 3557187603) (lf 7674512142180183867400) (lf 3557187603) (lf 3557187603)) (node (lf 16577716441) (lf 7231979448788838760480) (lf 16577716441) (lf 16577716441)) (lf 69826907979838)) (node (node (lf 720662262378037388) (lf 119859653066816) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4362584112) (lf 8191327221019652587528) (lf 4362584112) (lf 4362584112)) (node (lf 15101321423) (lf 7453340383171314171946) (lf 15101321423) (lf 15101321423)) (lf 3195179))) (node (node (node (lf 581639) (lf 1053968763756265483) (lf 581639) (lf 581639)) (node (lf 8412526040113556504708) (lf 8043735291414593568844) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 50033081294923) (lf 828750302298767380) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642343) (lf 7969903274725300846660) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9731940489) (lf 9150666010240467468316) (lf 9731940489) (lf 9731940489)) (node (lf 3288719399) (lf 8634103170363527299168) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192783) (lf 7010483408616565243930) (lf 62128917192783) (lf 62128917192783)) (lf 62129789796400)) (node (node (lf 14564139159) (lf 8412580087702768582708) (lf 14564139159) (lf 14564139159)) (node (lf 101167217918100) (lf 693629116385280008) (lf 101167217918100) (lf 101167217918100)) (node (lf 6510288981) (lf 7969903254934091546656) (lf 6510288981) (lf 6510288981)) (lf 3293443)) (node (node (lf 10671579287) (lf 119860995244116) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 7969660049559096819724) (lf 5033746499) (lf 5033746499)) (node (lf 53332287299617) (lf 7231979457584931782704) (lf 53332287299617) (lf 53332287299617)) (lf 3293511))) (node (node (node (lf 42334217805837) (lf 8412526031313100505116) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416589961) (lf 9150611993433217990732) (lf 12416589961) (lf 12416589961)) (node (lf 1053962173398221003) (lf 7453367392674450538516) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 131407411765419) (lf 7969930299621600002122) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10134659219) (lf 131952938975276) (lf 10134659219) (lf 10134659219)) (node (lf 12819226791) (lf 8855491123045232099428) (lf 12819226791) (lf 12819226791)) (node (lf 1080978823360118928) (lf 7674701303260138422298) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 2023651)) (node (node (lf 972878685320413320) (lf 8265123228703135580212) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 34088820228122) (lf 7305703361494888349704) (lf 34088820228122) (lf 34088820228122)) (node (lf 50033282596890) (lf 8781505953182282924068) (lf 50033282596890) (lf 50033282596890)) (lf 3293455)) (node (node (lf 15100813471) (lf 126458870415456) (lf 15100813471) (lf 15100813471)) (node (lf 55531042021443) (lf 7305631306099873546252) (lf 55531042021443) (lf 55531042021443)) (node (lf 6913040483) (lf 972881985465417790) (lf 6913040483) (lf 6913040483)) (lf 3309935))))) (node (node (node (node (node (lf 286725) (lf 112159246352395) (lf 286725) (lf 286725)) (node (lf 106113677893777) (lf 126459138850916) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907840311491) (lf 7453223273088327909388) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772459235) (lf 936856486981271620) (lf 15772459235) (lf 15772459235))) (node (node (lf 95117487743109) (lf 102265050841116) (lf 95117487743109) (lf 95117487743109)) (node (lf 101166882275464) (lf 9371999943915899535436) (lf 101166882275464) (lf 101166882275464)) (node (lf 44535388921869) (lf 8191246162823429537812) (lf 44535388921869) (lf 44535388921869)) (node (lf 129207784521898) (lf 999917871512141912) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 12013723795) (lf 9150449846254446313516) (lf 12013723795) (lf 12013723795)) (node (lf 62125695688749) (lf 9372063007504822370404) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107603027) (lf 891797395594592282) (lf 6107603027) (lf 6107603027)) (lf 1728691)) (node (node (lf 85231410240267290920763402) (lf 8412724202890844700724) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 102816351084699) (lf 936849886690279432) (lf 102816351084699) (lf 102816351084699)) (node (lf 14698569883) (lf 7969903257133114802212) (lf 14698569883) (lf 14698569883)) (lf 3162391))) (node (node (node (lf 1597587) (lf 15033171979) (lf 1597587) (lf 1597587)) (node (lf 15235063971) (lf 9150503897146556252218) (lf 15235063971) (lf 15235063971)) (node (lf 13893165251) (lf 101164465848332) (lf 13893165251) (lf 13893165251)) (node (lf 15369781444) (lf 118759604682840) (lf 15369781444) (lf 15369781444))) (node (node (lf 647179) (lf 8412634117704157593628) (lf 647179) (lf 647179)) (node (lf 129204361715875) (lf 9371972926716181774420) (lf 129204361715875) (lf 129204361715875)) (node (lf 13758931085) (lf 7453205264187376533526) (lf 13758931085) (lf 13758931085)) (lf 140203907735787)) (node (node (lf 117110136283283) (lf 8634085127377715462188) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751766673) (lf 7305541231908302716936) (lf 106114751766673) (lf 106114751766673)) (node (lf 48384216547348) (lf 765699904562872352) (lf 48384216547348) (lf 48384216547348)) (lf 8121024600)) (node (node (lf 18143888236557) (lf 9372026952319524274228) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200686117023) (lf 7969885227341442498568) (lf 140200686117023) (lf 140200686117023)) (node (lf 1679517) (lf 7674755353052736733222) (lf 1679517) (lf 1679517)) (lf 3293473))) (node (node (node (lf 13221568645) (lf 1035944469373550603) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565667) (lf 7822338327135587500096) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047094341) (lf 909804097522712588) (lf 7047094341) (lf 7047094341)) (node (lf 131407143297191) (lf 8781560010671462629438) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187857) (lf 9150593952646429409308) (lf 1187857) (lf 1187857)) (node (lf 26391299260428) (lf 8855464095949909688410) (lf 26391299260428) (lf 26391299260428)) (node (lf 16040730831) (lf 7674737329858134196246) (lf 16040730831) (lf 16040730831)) (lf 9372026984762366017710)) (node (node (lf 1237139) (lf 123157382692916) (lf 1237139) (lf 1237139)) (node (lf 12550824083) (lf 7231799291609604079624) (lf 12550824083) (lf 12550824083)) (node (lf 16577716423) (lf 8191210140623480274976) (lf 16577716423) (lf 16577716423)) (lf 140203773386943)) (node (node (lf 6375612447) (lf 131954281152576) (lf 6375612447) (lf 6375612447)) (node (lf 106115691389089) (lf 5903624713299868942348) (lf 106115691389089) (lf 106115691389089)) (node (lf 14967070927) (lf 882798992432857130) (lf 14967070927) (lf 14967070927)) (lf 3211569))) (node (node (node (lf 1122313) (lf 6641602571436743295004) (lf 1122313) (lf 1122313)) (node (lf 15503581351) (lf 9150539935839179931724) (lf 15503581351) (lf 15503581351)) (node (lf 99740291179273090748661770) (lf 7453223277486374420500) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121032805) (lf 972885278631592004) (lf 8121032805) (lf 8121032805))) (node (node (lf 11879456905) (lf 8486313016404165951532) (lf 11879456905) (lf 11879456905)) (node (lf 7449468971) (lf 9150621011627589025888) (lf 7449468971) (lf 7449468971)) (node (lf 6510223377) (lf 7453223280784909303834) (lf 6510223377) (lf 6510223377)) (lf 16175186096)) (node (node (lf 14563844233) (lf 8486421107193269551156) (lf 14563844233) (lf 14563844233)) (node (lf 12953526453) (lf 7674566185375712411656) (lf 12953526453) (lf 12953526453)) (node (lf 16711885013) (lf 972865487422292000) (lf 16711885013) (lf 16711885013)) (lf 3260681)) (node (node (lf 14966841503) (lf 131955623329876) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 7453160222693544607756) (lf 15235326147) (lf 15235326147)) (node (lf 15101321433) (lf 7969885249331675054128) (lf 15101321433) (lf 15101321433)) (lf 3178833)))) (node (node (node (node (lf 286739) (lf 1008892087498440732) (lf 286739) (lf 286739)) (node (lf 15101075617) (lf 139653278580836) (lf 15101075617) (lf 15101075617)) (node (lf 125908377182341) (lf 7453232280287582666764) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007363) (lf 936857586492899398) (lf 15504007363) (lf 15504007363))) (node (node (lf 112711552835717) (lf 119857237147676) (lf 112711552835717) (lf 112711552835717)) (node (lf 58827831877675) (lf 8634058127770183745620) (lf 58827831877675) (lf 58827831877675)) (node (lf 43985633099788) (lf 8191264177221939052564) (lf 43985633099788) (lf 43985633099788)) (lf 69826572574827)) (node (node (lf 7748434236364146507923) (lf 8043735273822407524396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215908654132681342992) (lf 9150666050922397696102) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916739) (lf 909811794104107034) (lf 14295916739) (lf 14295916739)) (lf 8121147495)) (node (node (lf 102815008792731) (lf 8486529193584326639668) (lf 102815008792731) (lf 102815008792731)) (node (lf 102816283967642) (lf 7231979435594699227144) (lf 102816283967642) (lf 102816283967642)) (node (lf 122610245001371) (lf 936838889426518052) (lf 122610245001371) (lf 122610245001371)) (lf 3293463))) (node (node (node (lf 872488965) (lf 16107044875) (lf 872488965) (lf 872488965)) (node (lf 12013887651) (lf 8634058113476532584506) (lf 12013887651) (lf 12013887651)) (node (lf 1035941177349128326) (lf 855760901994168332) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15369535652) (lf 7674728344649111994430) (lf 15369535652) (lf 15369535652))) (node (node (lf 81605370723245044590002182) (lf 9371864809538799108124) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1053937981860438178) (lf 9371981933915436531796) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 5436465223) (lf 747680008495218710) (lf 5436465223) (lf 5436465223)) (lf 132507192058063)) (node (node (lf 12147925125) (lf 8486529189186280128556) (lf 12147925125) (lf 12147925125)) (node (lf 16174817457) (lf 5682263782215928414216) (lf 16174817457) (lf 16174817457)) (node (lf 14564368581) (lf 855785095008075808) (lf 14564368581) (lf 14564368581)) (lf 136905708208312)) (node (node (lf 17594132414476) (lf 125356808634426) (lf 17594132414476) (lf 17594132414476)) (node (lf 1144019871287689390) (lf 7674755336560062316552) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 69825498701915) (lf 8781559997477323096102) (lf 69825498701915) (lf 69825498701915)) (lf 3162407))) (node (node (node (lf 11074183301) (lf 1035947767908483083) (lf 11074183301) (lf 11074183301)) (node (lf 15369347237) (lf 8486457142587358347328) (lf 15369347237) (lf 15369347237)) (node (lf 7046995977) (lf 1071933684510949388) (lf 7046995977) (lf 7046995977)) (node (lf 1071983720075411622) (lf 8191327250706466537534) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5435957261) (lf 9150611967044938924060) (lf 5435957261) (lf 5435957261)) (node (lf 792728653582860428) (lf 9150621008329054142554) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972615) (lf 7674755344256643710998) (lf 14966972615) (lf 14966972615)) (lf 9372022478413690945710)) (node (node (lf 12416376981) (lf 131953475846196) (lf 12416376981) (lf 12416376981)) (node (lf 3557179428) (lf 7969669054559328321544) (lf 3557179428) (lf 3557179428)) (node (lf 1108007568621060294) (lf 7674728328156437577760) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 140203706269886)) (node (node (lf 4228112407) (lf 123158993305676) (lf 4228112407) (lf 4228112407)) (node (lf 106115624272048) (lf 6493920523659648335884) (lf 106115624272048) (lf 106115624272048)) (node (lf 17114587343) (lf 7969903260431649685546) (lf 17114587343) (lf 17114587343)) (lf 3162431))) (node (node (node (lf 1187977) (lf 8633850931400998748188) (lf 1187977) (lf 1187977)) (node (lf 11208532105) (lf 8634085144969901506636) (lf 11208532105) (lf 11208532105)) (node (lf 120410282221763) (lf 855785094202769428) (lf 120410282221763) (lf 120410282221763)) (node (lf 60480320979018) (lf 7969903275824812474438) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 14027202705) (lf 112161729380396) (lf 14027202705) (lf 14027202705)) (node (lf 11879702699) (lf 9150666047623862812768) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353743) (lf 7674638252865355120666) (lf 132506252353743) (lf 132506252353743)) (lf 974947)) (node (node (lf 14564139169) (lf 9371864822732938641460) (lf 14564139169) (lf 14564139169)) (node (lf 16711688377) (lf 7305658325498614562824) (lf 16711688377) (lf 16711688377)) (node (lf 2040025) (lf 7453277329477995986980) (lf 2040025) (lf 2040025)) (lf 3244301)) (node (node (lf 35736342732817) (lf 125358956118106) (lf 35736342732817) (lf 35736342732817)) (node (lf 14161633475) (lf 7305604284502109274124) (lf 14161633475) (lf 14161633475)) (node (lf 123710025113761) (lf 8191264192615101841456) (lf 123710025113761) (lf 123710025113761)) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 12080701492) (lf 1106053) (lf 1106053)) (node (lf 2617548835) (lf 139653412798566) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276495052932) (lf 7453250294686092181516) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8634112179769926238370) (lf 936859785516154954) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 918828891648401540) (lf 128653330300956) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 90068884532267570048622602) (lf 8486511196778003169364) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027432139) (lf 936830093333495828) (lf 14027432139) (lf 14027432139)) (lf 69826438324327)) (node (node (lf 46732801187861) (lf 8634031084182186917932) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751783085) (lf 9372026982006338224234) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728659) (lf 7305649331493499338784) (lf 1728659) (lf 1728659)) (lf 2040055)) (node (node (lf 120409073868947) (lf 9371972909123995729972) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823350956091) (lf 7969849198544423469064) (lf 69823350956091) (lf 69823350956091)) (node (lf 1794261) (lf 909828290939273254) (lf 1794261) (lf 1794261)) (lf 3244315))) (node (node (node (lf 1409392645) (lf 1116994970222804999) (lf 1409392645) (lf 1409392645)) (node (lf 29140078338053) (lf 8634103149472806371386) (lf 29140078338053) (lf 29140078338053)) (node (lf 4765294601) (lf 7969876222341210996748) (lf 4765294601) (lf 4765294601)) (node (lf 65427989127207) (lf 7453376422963449479230) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 1695889) (lf 9371900838335818137628) (lf 1695889) (lf 1695889)) (node (lf 1417261) (lf 9150666041026793046100) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 909828289865531414) (lf 6375989323) (lf 6375989323)) (lf 140203773485287)) (node (node (lf 117110136283269) (lf 9150620983040286703660) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466419) (lf 7231790284410349322248) (lf 1466419) (lf 1466419)) (node (lf 972894631594852500) (lf 936849888300892192) (lf 972894631594852500) (lf 972894631594852500)) (lf 69826438225983)) (node (node (lf 88521223348365) (lf 136351925076026) (lf 88521223348365) (lf 88521223348365)) (node (lf 1144019321196232862) (lf 8781559980984648679432) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 12913288357382577569822) (lf 909828291207708714) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3309863))) (node (node (node (lf 73735) (lf 1117015861950873696) (lf 73735) (lf 73735)) (node (lf 125906229502117) (lf 9150593972437638709312) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047159817) (lf 7305604288900155785236) (lf 7047159817) (lf 7047159817)) (node (lf 62129454243941) (lf 7674737355146901635140) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288604689) (lf 9150620974244193681436) (lf 3288604689) (lf 3288604689)) (node (lf 96768634421388) (lf 9150666044325327929434) (lf 96768634421388) (lf 96768634421388)) (node (lf 53331750412365) (lf 936831192845123606) (lf 53331750412365) (lf 53331750412365)) (lf 62129856716849)) (node (node (lf 14563942551) (lf 8633913994989921583156) (lf 14563942551) (lf 14563942551)) (node (lf 101716973740181) (lf 7305604282303086018568) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108007568620961942) (lf 7969885240535582031904) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3227907)) (node (node (lf 10805829783) (lf 131955086458956) (lf 10805829783) (lf 10805829783)) (node (lf 1597507) (lf 7305577262904345001996) (lf 1597507) (lf 1597507)) (node (lf 53332690018385) (lf 936842187961401386) (lf 53332690018385) (lf 53332690018385)) (lf 3211591))) (node (node (node (lf 614411) (lf 7527082315773431414812) (lf 614411) (lf 614411)) (node (lf 12416589989) (lf 8486529206778466173004) (lf 12416589989) (lf 12416589989)) (node (lf 129207314768067) (lf 7231979442191768993812) (lf 129207314768067) (lf 129207314768067)) (node (lf 495454789460115498) (lf 8191327255104513048646) (lf 495454789460115498) (lf 495454789460115498))) (node (node (lf 1812111379) (lf 125355869110316) (lf 1812111379) (lf 1812111379)) (node (lf 11745452199) (lf 8855473108646722584676) (lf 11745452199) (lf 11745452199)) (node (lf 132506252353681) (lf 909828290133966874) (lf 132506252353681) (lf 132506252353681)) (lf 811059)) (node (node (lf 972878685320429716) (lf 8855392017465150701620) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 34638576050203) (lf 747672311913824264) (lf 34638576050203) (lf 34638576050203)) (node (lf 51683154083914) (lf 7453340379872779288612) (lf 51683154083914) (lf 51683154083914)) (lf 3211535)) (node (node (lf 10625756967207516225552) (lf 136354072559706) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5167947843) (lf 6493974566855176880140) (lf 5167947843) (lf 5167947843)) (node (lf 123709622460577) (lf 972874283515314224) (lf 123709622460577) (lf 123709622460577)) (lf 3244399)))) (node (node (node (node (lf 1204359) (lf 13690830859) (lf 1204359) (lf 1204359)) (node (lf 6644097059) (lf 136355548954736) (lf 6644097059) (lf 6644097059)) (node (lf 6912794691) (lf 882806691430170636) (lf 6912794691) (lf 6912794691)) (node (lf 57181383442468) (lf 1071967774337515594) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 253969) (lf 9150422815860589019164) (lf 253969) (lf 253969)) (node (lf 129204361732267) (lf 8486529211176512684116) (lf 129204361732267) (lf 129204361732267)) (node (lf 13758980237) (lf 7010456384819777716246) (lf 13758980237) (lf 13758980237)) (lf 110621361578709332567638062)) (node (node (lf 10537312403) (lf 8634058105779951190060) (lf 10537312403) (lf 10537312403)) (node (lf 132504104607919) (lf 5534653800828964536328) (lf 132504104607919) (lf 132504104607919)) (node (lf 48933972369477) (lf 7453232291282698944544) (lf 48933972369477) (lf 48933972369477)) (lf 2039929)) (node (node (lf 981886983818403986) (lf 8855491096656953032756) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106115691405487) (lf 7969876220142187741192) (lf 106115691405487) (lf 106115691405487)) (node (lf 1843405) (lf 7453367402570055188518) (lf 1843405) (lf 1843405)) (lf 3178785))) (node (node (node (lf 4630814725) (lf 1117004866834595916) (lf 4630814725) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 8855473085556978401338) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7047159879) (lf 891789699013197836) (lf 7047159879) (lf 7047159879)) (node (lf 131407143526567) (lf 7674755366246876266558) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1433759) (lf 8412724189696705167388) (lf 1433759) (lf 1433759)) (node (lf 26941055082509) (lf 8855446081551400173658) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 7453367393773962166294) (lf 7449862223) (lf 7449862223)) (lf 140203773485231)) (node (node (lf 1252017190627065862) (lf 9372062976718496792620) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12550840499) (lf 7969660047360073564168) (lf 12550840499) (lf 12550840499)) (node (lf 14967054487) (lf 7305766425083811184672) (lf 14967054487) (lf 14967054487)) (lf 69826371108926)) (node (node (lf 1302559) (lf 123158187999296) (lf 1302559) (lf 1302559)) (node (lf 4362584096) (lf 972852293282758664) (lf 4362584096) (lf 4362584096)) (node (lf 17114603743) (lf 7674701312056231444522) (lf 17114603743) (lf 17114603743)) (lf 3244331))) (node (node (node (lf 1122439) (lf 1080990361923141643) (lf 1122439) (lf 1122439)) (node (lf 1324083581831888902) (lf 8412670172889455689804) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 58829174317131) (lf 7010483405318030360596) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584161895) (lf 909834883848290372) (lf 7584161895) (lf 7584161895))) (node (node (lf 10805715085) (lf 9372062967922403770396) (lf 10805715085) (lf 10805715085)) (node (lf 4228259887) (lf 8855464099248444571744) (lf 4228259887) (lf 4228259887)) (node (lf 6510223437) (lf 7305631313796454940698) (lf 6510223437) (lf 6510223437)) (lf 62129789599792)) (node (node (lf 10805747849) (lf 9150449850652492824628) (lf 10805747849) (lf 10805747849)) (node (lf 828761849185206420) (lf 828750301493461000) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 66526963769429) (lf 8191264183819008819232) (lf 66526963769429) (lf 66526963769429)) (lf 3318163)) (node (node (lf 12819095707) (lf 123159530176596) (lf 12819095707) (lf 12819095707)) (node (lf 3615931174303144902723) (lf 8191020978444014092300) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 53332622901328) (lf 7305766433879904206896) (lf 53332622901328) (lf 53332622901328)) (lf 3342663))) (node (node (node (lf 80999653353768227677749252) (lf 8486313007608072929308) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 828759099600830600) (lf 8855473095452583051340) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1053962173263995074) (lf 882786897804951572) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 129207851638955) (lf 936859780147445834) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10403094675) (lf 136350985551916) (lf 10403094675) (lf 10403094675)) (node (lf 16040452263) (lf 9150639028225121796196) (lf 16040452263) (lf 16040452263)) (node (lf 8855446076609906966672) (lf 855768598575562778) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 2023635)) (node (node (lf 1269787) (lf 8412697181293080428596) (lf 1269787) (lf 1269787)) (node (lf 32438948806682) (lf 7453277314084833198088) (lf 32438948806682) (lf 32438948806682)) (node (lf 423388398255423514) (lf 7453367401470543560740) (lf 423388398255423514) (lf 423388398255423514)) (lf 3326223)) (node (node (lf 123708011454623) (lf 128657893703776) (lf 123708011454623) (lf 123708011454623)) (node (lf 5704884293) (lf 7453205258689818394636) (lf 5704884293) (lf 5704884293)) (node (lf 7181475939) (lf 999903583229689918) (lf 7181475939) (lf 7181475939)) (lf 3342703))))) (node (node (node (node (node (lf 155659) (lf 123154362793995) (lf 155659) (lf 155659)) (node (lf 123708011454621) (lf 128658162139236) (lf 123708011454621) (lf 123708011454621)) (node (lf 125908377182403) (lf 738667311682322444) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789635) (lf 972885284000301124) (lf 15369789635) (lf 15369789635))) (node (node (lf 95118293082253) (lf 105563585773596) (lf 95118293082253) (lf 95118293082253)) (node (lf 101166882259080) (lf 9150666036628746534988) (lf 101166882259080) (lf 101166882259080)) (node (lf 42336231399437) (lf 891794097059708948) (lf 42336231399437) (lf 42336231399437)) (lf 1071985919098699946)) (node (node (lf 14161207443) (lf 8633995055385167888428) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446959) (lf 8855491124144743727206) (lf 62126769446959) (lf 62126769446959)) (node (lf 5704933443) (lf 7674755346455666966554) (lf 5704933443) (lf 5704933443)) (lf 135255098540210)) (node (node (lf 85232590831888008332066826) (lf 8634085131775761973300) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104466155454634) (lf 972878683709308936) (lf 104466155454634) (lf 104466155454634)) (node (lf 14698504347) (lf 8191264186018032074788) (lf 14698504347) (lf 14698504347)) (lf 3211543))) (node (node (node (lf 1597603) (lf 15301640199) (lf 1597603) (lf 1597603)) (node (lf 11476983971) (lf 8265096210403906191418) (lf 11476983971) (lf 11476983971)) (node (lf 127007486173379) (lf 7231979437793722482700) (lf 127007486173379) (lf 127007486173379)) (node (lf 15369781412) (lf 130854232637544) (lf 15369781412) (lf 15369781412))) (node (node (lf 385055) (lf 8486421093999130017820) (lf 385055) (lf 385055)) (node (lf 129205167055019) (lf 8634112170965712289876) (lf 129205167055019) (lf 129205167055019)) (node (lf 936861435992506508) (lf 720658410730946582) (lf 936861435992506508) (lf 936861435992506508)) (lf 132507192090831)) (node (node (lf 10537312389) (lf 8855446056262632734764) (lf 10537312389) (lf 10537312389)) (node (lf 132504104607917) (lf 7453115184498247565320) (lf 132504104607917) (lf 132504104607917)) (node (lf 46734747664404) (lf 7305703374689027883040) (lf 46734747664404) (lf 46734747664404)) (lf 16712122584)) (node (node (lf 15944730714125) (lf 9372062981116543303732) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200551866543) (lf 8191246156226359771144) (lf 140200551866543) (lf 140200551866543)) (node (lf 1008926177527169180) (lf 7969903258232626429990) (lf 1008926177527169180) (lf 1008926177527169180)) (lf 3178789))) (node (node (node (lf 10000375941) (lf 1117009263874179079) (lf 10000375941) (lf 10000375941)) (node (lf 125906229436579) (lf 9150503900445091135552) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436383241) (lf 8781559983183671934988) (lf 5436383241) (lf 5436383241)) (node (lf 135805189808295) (lf 7969930293024530235454) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1140957193) (lf 8486529180390187106332) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292645) (lf 9150612001129799385178) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 7969885235038023893014) (lf 13893198023) (lf 13893198023)) (lf 8855513644349823500462)) (node (node (lf 1302679) (lf 125356405981236) (lf 1302679) (lf 1302679)) (node (lf 837768498751226002) (lf 7305586267904576503816) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14966907031) (lf 855771897110446112) (lf 14966907031) (lf 14966907031)) (lf 140204243271902)) (node (node (lf 2080595991) (lf 136352327729216) (lf 2080595991) (lf 2080595991)) (node (lf 106115691323553) (lf 6051198665889813790732) (lf 106115691323553) (lf 106115691323553)) (node (lf 17114587355) (lf 7453376411968333201450) (lf 17114587355) (lf 17114587355)) (lf 3244337))) (node (node (node (lf 1188959098322862084) (lf 7527046286976412385308) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1035923583015338118) (lf 9371900864724097204300) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385855918090) (lf 7453232284685629177876) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121098345) (lf 999906876395864132) (lf 8121098345) (lf 8121098345))) (node (node (lf 14026940553) (lf 8633886968994110799916) (lf 14026940553) (lf 14026940553)) (node (lf 4228243495) (lf 8855491120846208843872) (lf 4228243495) (lf 4228243495)) (node (lf 101553901350691461298487312) (lf 7453232287984164061210) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 132507124760752)) (node (node (lf 14564139157) (lf 8633995059783214399540) (lf 14564139157) (lf 14564139157)) (node (lf 1515701) (lf 720650714149552136) (lf 1515701) (lf 1515701)) (node (lf 1777877) (lf 999887085186564128) (lf 1777877) (lf 1777877)) (lf 3293449)) (node (node (lf 1318945) (lf 136353669906516) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 6125012663782550487052) (lf 13624729795) (lf 13624729795)) (node (lf 15101321425) (lf 891809490222497840) (lf 15101321425) (lf 15101321425)) (lf 3162463)))) (node (node (node (node (lf 548883) (lf 1035913683047514123) (lf 548883) (lf 548883)) (node (lf 123708011454609) (lf 128658296356966) (lf 123708011454609) (lf 123708011454609)) (node (lf 1026937276964839618) (lf 747674510937079820) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15504007331) (lf 972886383511928902) (lf 15504007331) (lf 15504007331))) (node (node (lf 112711552966797) (lf 123155772080156) (lf 112711552966797) (lf 112711552966797)) (node (lf 58827831894059) (lf 9150566961834990714964) (lf 58827831894059) (lf 58827831894059)) (node (lf 42336164282380) (lf 909808495569223700) (lf 42336164282380) (lf 42336164282380)) (lf 69826572574823)) (node (node (lf 1220629) (lf 8265096202707324796972) (lf 1220629) (lf 1220629)) (node (lf 11216124826914795126800) (lf 9372026979807314968678) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295916691) (lf 8781559990880253329434) (lf 14295916691) (lf 14295916691)) (lf 8523800679)) (node (node (lf 102814874558611) (lf 8634103146174271488052) (lf 102814874558611) (lf 102814874558611)) (node (lf 855786745484361882) (lf 7305766411889671651336) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 120410684874907) (lf 972867686445547556) (lf 120410684874907) (lf 120410684874907)) (lf 3326231))) (node (node (node (lf 1409359877) (lf 16643981323) (lf 1409359877) (lf 1409359877)) (node (lf 15235113123) (lf 9150566947541339553850) (lf 15235113123) (lf 15235113123)) (node (lf 5436399685) (lf 8781505939988143390732) (lf 5436399685) (lf 5436399685)) (node (lf 1892455) (lf 7969876249829001691198) (lf 1892455) (lf 1892455))) (node (node (lf 1187975) (lf 8412670146501176623132) (lf 1187975) (lf 1187975)) (node (lf 1053944579064430763) (lf 8855491114249139077204) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 6376005711) (lf 7453250300183650320406) (lf 6376005711) (lf 6376005711)) (lf 132507192058031)) (node (node (lf 14295408773) (lf 8634103141776224976940) (lf 14295408773) (lf 14295408773)) (node (lf 16174686353) (lf 5903624711100845686792) (lf 16174686353) (lf 16174686353)) (node (lf 14564368533) (lf 882806692772347936) (lf 14564368533) (lf 14564368533)) (lf 16711876792)) (node (node (lf 15944663597068) (lf 126456320278586) (lf 15944663597068) (lf 15944663597068)) (node (lf 1144019871287689374) (lf 7969903241739952013320) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 12913153249393756454942) (lf 972868785957175334) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3211559))) (node (node (node (lf 13221666949) (lf 1026943869403299936) (lf 13221666949) (lf 13221666949)) (node (lf 12148056197) (lf 9150539929242110165056) (lf 12148056197) (lf 12148056197)) (node (lf 7047159889) (lf 7453160227091591118868) (lf 7047159889) (lf 7047159889)) (node (lf 1108012517094375590) (lf 972881980096708670) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 2214731785) (lf 9371972895929856196636) (lf 2214731785) (lf 2214731785)) (node (lf 96768634470564) (lf 8855491117547673960538) (lf 96768634470564) (lf 96768634470564)) (node (lf 16040714439) (lf 8191264178321450680342) (lf 16040714439) (lf 16040714439)) (lf 1974385)) (node (node (lf 14563860629) (lf 136351522422836) (lf 14563860629) (lf 14563860629)) (node (lf 3557179412) (lf 675614717875765256) (lf 3557179412) (lf 3557179412)) (node (lf 999917878626533526) (lf 882793494874718240) (lf 999917878626533526) (lf 999917878626533526)) (lf 1148553160883421374)) (node (node (lf 6375596055) (lf 125358016593996) (lf 6375596055) (lf 6375596055)) (node (lf 106115624272032) (lf 828743704692031500) (lf 106115624272032) (lf 106115624272032)) (node (lf 17114587295) (lf 8191264189316566958122) (lf 17114587295) (lf 17114587295)) (lf 3244351))) (node (node (node (lf 106507) (lf 9150359765465805717532) (lf 106507) (lf 106507)) (node (lf 12416589991) (lf 8855446073854818779212) (lf 12416589991) (lf 12416589991)) (node (lf 129206375243971) (lf 891813891221798932) (lf 129206375243971) (lf 129206375243971)) (node (lf 60480320978986) (lf 909835983359918150) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 7674638256168252833928) (lf 116559775957036) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702695) (lf 9372026976508780085344) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353741) (lf 855785094605422618) (lf 132506252353741) (lf 132506252353741)) (lf 974931)) (node (node (lf 14564139145) (lf 8265096207105371308084) (lf 14564139145) (lf 14564139145)) (node (lf 16711688377) (lf 7453232278088559411208) (lf 16711688377) (lf 16711688377)) (node (lf 16711950553) (lf 909828290805055524) (lf 16711950553) (lf 16711950553)) (lf 3260685)) (node (node (lf 53330676293661) (lf 126458467762266) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235375299) (lf 7453178237092054122508) (lf 15235375299) (lf 15235375299)) (node (lf 15101272273) (lf 909823888732012592) (lf 15101272273) (lf 15101272273)) (lf 3342687)))) (node (node (node (node (lf 1204357) (lf 12080021515) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 131957099724906) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276964839556) (lf 765688909446594572) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1876069) (lf 972888582535184458) (lf 1876069) (lf 1876069))) (node (node (lf 918828892453732493) (lf 131951865233436) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 90068884532266470469812234) (lf 8634085149367948017748) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114912724082829) (lf 972858890352525332) (lf 114912724082829) (lf 114912724082829)) (lf 69826438324303)) (node (node (lf 46732801122309) (lf 9150539918246993887276) (lf 46732801122309) (lf 46732801122309)) (node (lf 132503030849709) (lf 9372063010803357253738) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569923) (lf 7453223284083444187168) (lf 14698569923) (lf 14698569923)) (lf 17114783975)) (node (node (lf 837756402579759250) (lf 8634112153373526245428) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 69823350956079) (lf 855758702970912776) (lf 69823350956079) (lf 69823350956079)) (node (lf 1794253) (lf 101166210678822) (lf 1794253) (lf 1794253)) (lf 3277083))) (node (node (node (lf 2483134469) (lf 1035933474257109003) (lf 2483134469) (lf 2483134469)) (node (lf 55528894341157) (lf 8855464078357723643962) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973352519) (lf 7453376395475658784780) (lf 5973352519) (lf 5973352519)) (node (lf 57731273252903) (lf 7674737351848366751806) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1302663) (lf 8634058096983858167836) (lf 1302663) (lf 1302663)) (node (lf 26941055131685) (lf 9372026969911710318676) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 101165136936982) (lf 7449731147) (lf 7449731147)) (lf 131407411994831)) (node (node (lf 7822230220957683957892) (lf 9150638997438796218412) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959857203) (lf 7305577260705321746440) (lf 3959857203) (lf 3959857203)) (node (lf 14564352199) (lf 972878685319921696) (lf 14564352199) (lf 14564352199)) (lf 69826908110942)) (node (node (lf 10805813389) (lf 112163071557696) (lf 10805813389) (lf 10805813389)) (node (lf 1581121) (lf 7969930263337716285448) (lf 1581121) (lf 1581121)) (node (lf 15101321435) (lf 101166479114282) (lf 15101321435) (lf 15101321435)) (lf 3326247))) (node (node (node (lf 188423) (lf 1144037459715145824) (lf 188423) (lf 188423)) (node (lf 125905692565637) (lf 9150611986836148224064) (lf 125905692565637) (lf 125905692565637)) (node (lf 468422745127436296) (lf 7453178241490100633620) (lf 468422745127436296) (lf 468422745127436296)) (node (lf 66527500755045) (lf 7969885260326791331908) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5436088337) (lf 9150638988642703196188) (lf 5436088337) (lf 5436088337)) (node (lf 1433647) (lf 9372063002007264231514) (lf 1433647) (lf 1433647)) (node (lf 6510223439) (lf 972859989864153110) (lf 6510223439) (lf 6510223439)) (lf 62129454063665)) (node (node (lf 12416376969) (lf 9150422829054728552500) (lf 12416376969) (lf 12416376969)) (node (lf 99517816152213) (lf 7453178234893030866952) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568218308758) (lf 891800694129475616) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3252619)) (node (node (lf 12819112095) (lf 136353133035596) (lf 12819112095) (lf 12819112095)) (node (lf 4765294659) (lf 7453151215494289850380) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018337) (lf 909828291610361904) (lf 53332690018337) (lf 53332690018337)) (lf 3227975))) (node (node (node (lf 1155085) (lf 7822230220953321111580) (lf 1155085) (lf 1155085)) (node (lf 11879620745) (lf 8634103159368411021388) (lf 11879620745) (lf 11879620745)) (node (lf 981897982156300482) (lf 7453340371076686266388) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 131407411962059) (lf 972886378143219782) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1812127763) (lf 126455380754476) (lf 1812127763) (lf 1812127763)) (node (lf 12819226795) (lf 9150621013826612281444) (lf 12819226795) (lf 12819226795)) (node (lf 1080987069898670284) (lf 7231979445490303877146) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 679987)) (node (node (lf 972878684649324680) (lf 9150539922645040398388) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 34088820293674) (lf 7305676339897124077576) (lf 34088820293674) (lf 34088820293674)) (node (lf 51683154083866) (lf 7674701308757696561188) (lf 51683154083866) (lf 51683154083866)) (lf 3244303)) (node (node (lf 10805829789) (lf 139652607492186) (lf 10805829789) (lf 10805829789)) (node (lf 46734412128323) (lf 828750301761896460) (lf 46734412128323) (lf 46734412128323)) (node (lf 1013431976446263456) (lf 909831590682116158) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3260783)))) (node (node (node (node (lf 1335431) (lf 14228185172) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 139654083887216) (lf 11208532131) (lf 11208532131)) (node (lf 6912860231) (lf 891813890684928012) (lf 6912860231) (lf 6912860231)) (node (lf 55531914428452) (lf 972891881070067792) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 385041) (lf 8265006121918684200988) (lf 385041) (lf 385041)) (node (lf 102815948431523) (lf 8634103163766457532500) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027432133) (lf 7453178242589612261398) (lf 14027432133) (lf 14027432133)) (lf 110621361578709332299202606)) (node (node (lf 12147925139) (lf 9150566939844758159404) (lf 12147925139) (lf 12147925139)) (node (lf 12953460909) (lf 5682227753418909384712) (lf 12953460909) (lf 12953460909)) (node (lf 48933972369429) (lf 747685506053357600) (lf 48933972369429) (lf 48933972369429)) (lf 66528373178456)) (node (node (lf 981886983952621714) (lf 9150639001836842729524) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 106115691405471) (lf 882780300735184904) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843357) (lf 7674737338654227218470) (lf 1843357) (lf 1843357)) (lf 3211553))) (node (node (node (lf 9463472261) (lf 1008922871206674439) (lf 9463472261) (lf 9463472261)) (node (lf 11611185315) (lf 9371981919621785370682) (lf 11611185315) (lf 11611185315)) (node (lf 5973270537) (lf 8781541968785162420236) (lf 5973270537) (lf 5973270537)) (node (lf 127008828350631) (lf 7969903271426765963326) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695903) (lf 8486511165991677591580) (lf 1695903) (lf 1695903)) (node (lf 26391299309604) (lf 9371954915616207143002) (lf 26391299309604) (lf 26391299309604)) (node (lf 14027448523) (lf 7674728322658879438870) (lf 14027448523) (lf 14027448523)) (lf 140203773452495)) (node (node (lf 152834129715206) (lf 112162266251316) (lf 152834129715206) (lf 152834129715206)) (node (lf 12148170915) (lf 8191020976244990836744) (lf 12148170915) (lf 12148170915)) (node (lf 16577667271) (lf 7453340377673756033056) (lf 16577667271) (lf 16577667271)) (lf 140204310388959)) (node (node (lf 2214846491) (lf 125357211287616) (lf 2214846491) (lf 2214846491)) (node (lf 35738289045536) (lf 999873891047030792) (lf 35738289045536) (lf 35738289045536)) (node (lf 15101321375) (lf 855777394668585002) (lf 15101321375) (lf 15101321375)) (lf 3260715))) (node (node (node (lf 1237127) (lf 1117019159478976523) (lf 1237127) (lf 1237127)) (node (lf 10847144907794593103878) (lf 8486457149184428113996) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979623499) (lf 7305631310497920057364) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121032807) (lf 7969930296323065118788) (lf 8121032807) (lf 8121032807))) (node (node (lf 11879456909) (lf 98967589650476) (lf 11879456909) (lf 11879456909)) (node (lf 7449485359) (lf 9150612004428334268512) (lf 7449485359) (lf 7449485359)) (node (lf 7583965261) (lf 7453205266386399789082) (lf 7583965261) (lf 7583965261)) (lf 62129386946608)) (node (node (lf 12416458901) (lf 7822338320538517733428) (lf 12416458901) (lf 12416458901)) (node (lf 99517749035156) (lf 7231844327605877866504) (lf 99517749035156) (lf 99517749035156)) (node (lf 8120901717) (lf 909815092638990368) (lf 8120901717) (lf 8120901717)) (lf 3178761)) (node (node (lf 14966579355) (lf 125358553464916) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 666609717644263436) (lf 13356277955) (lf 13356277955)) (node (lf 53332622901280) (lf 7453340386469849055280) (lf 53332622901280) (lf 53332622901280)) (lf 3162443))) (node (node (node (lf 81000833945388945089052676) (lf 8633886960198017777692) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101166882275492) (lf 9150621000632472748108) (lf 101166882275492) (lf 101166882275492)) (node (lf 1053962173398212802) (lf 7453376399873705295892) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 130857656139978) (lf 972888577166475338) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 12013707411) (lf 139649520484396) (lf 12013707411) (lf 12013707411)) (node (lf 16040583343) (lf 9371999957110039068772) (lf 16040583343) (lf 16040583343)) (node (lf 1080987069898670224) (lf 7305793443383040573466) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 2023603)) (node (node (lf 32437673631771) (lf 8634058110177997701172) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911276715) (lf 882806691161735176) (lf 105015911276715) (lf 105015911276715)) (node (lf 14967070923) (lf 7453376408669798318116) (lf 14967070923) (lf 14967070923)) (lf 3178773)) (node (node (lf 10805813393) (lf 131956428636256) (lf 10805813393) (lf 10805813393)) (node (lf 6778626117) (lf 7674566187574735667212) (lf 6778626117) (lf 6778626117)) (node (lf 7181492323) (lf 1071961177267748926) (lf 7181492323) (lf 7181492323)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p34040 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa62817c2e700b201c4817837504320a643de87ff0f623ca2817c2e7039240bc657441b9b36377c67c8dbb172232e4614805905b601c410c80d1038e03dc01682b905263dc43de87bb0f8218bc3ff88030fda1d543ba87c50ee2004c056830f01020fd420d903589b238ac71a8ea91c793e766738ceb17de33a402c82e700de0ae47ce50339f660a62818c5110b2140be5bc80d11e653f66352874c9f673ecc3cb47cf85ce01640e48fd91e521ec43ff87ce8fc71f4c3f1502d90021e427a4cf29051a3d2212fc7ff10061eac3d887c5047a097c815c655061d40a60ef9016a04f075406150258296154a811c1470aa53cf679e8298a0430be43664f23815a1b54791501f80b2097a80ec0d9095e02b23bcc77901593f2e02c8fca8f9701643e5501b81da406626080c2a02f03b480ac4c301853f960098fe50ed9404e10a825ca023133c061500f8632030a806c31b0185402e07280c2a01317ac2a9500780e63dfa802c0e1012d400e7da81f49fbb0f6c7ee47cb8f9602b2800c2e11e513ffe0768ffc8fab1f543f0c8030fc13ff617680c29ff70ca40614ff98096024a7fbc2f107693fd603082ef01853fce0e480711e6d3fc602480989fdf0a6400681849fdb3e043de4feb89e6030a7f4c2f905653ea602a8031042e3ea414c477d8efa02b27f3c7bd0ffe1e263c4813c9fcb1ffc3aa4fe38e6a16d27f0c73507353f7e2ec85b0827b015409e4fdd8cd611a27e9c0b11fa53cae3b980ac9e473c8c18847b59e56097a0a0c7b50fda1e340a04fdb89420f7c29884109fa301547e84fd986ea0e623abc7570f793f5e7c087c69fab1d7c400878502793f4e25080929fa300c40334fcf819e0b6c7994fcd80aa3c827acc3b906213cce02a8f590fda1ed412e800d000a3cca7acc0550ece1e347ac47cb8f9609823e8c7f90fa13f2e07b8fc9838e01cc1ba81851f7a3f1e7a987949f8b1fb43e047dd8fa61f727e1c77501593f0617986e29f7f3e0c0f84fbd81ee04ea148c37505213eee560845f14e93ee603982909f6f0e541dd4fb59ea61e827d9c7f90f7d3ec603e8faf8f821fb43b84fad81be0b2c7b94fab844e0bd41594fa98f82004c3f6875a9f4f155c0aa854c9f4b3d4c3de477b8ef602b27d1c337069d3e8607086ea9daf1ee476b830c9f3f0cdc1be4f9d84323dbe7b78f289f3707741da4f9981ba3d3a7cbc4a101293e5619b83789f2713140614f9189a217427c7c0db1ec13c7e0588f1e9f1b0a4c79ec0ad1e7a1eea7c5c8010f713e262f485529f0f0edc1884f858ffe1ec27c1c7a11f031ffc3b14f7780b23dda7bfc0571e693df619b834c9ef702fc1da4f798f763d5c1874f77805e019a3b5c8030ed53c96792830e9eeb03847b9c04901213dc6039805904323d747b7c2930f5e3db640187ba8f971f2c3d84f6b80b23d727b4c3ff0c413d9e0df81a5015a01fc3b988010ed13d9607084a11ec7012c04a4f61807e02427afc77701591f5e3ff87d69ebb086412f4a3d851a28f27adc3db08453d66033800302753d5e40187c49eab12fc0614f519ea202b27a9c7ff0f113d463c487cb8ffe1dda3aec75d0f953d3e0da8f1e9e9b20043c24f3780ae3cda790c067015a3c843af4f4b8ff21e5a7a4ced906193d1e17d83b49e8b071c09d4f4390021eb27a0c8030f253cfe05687931e7b200c3ba4f3b8f3a07ca79cc1f1015a3c843ce4f3781ee3cd605687770eaf1d5c3c4813c8f171e2c3fc87b29e6704ec033878510021d7a798c8030f013cbe3ae87b49e5b17f43364f2b8f6a02b43ae877a9e53086412e4f278206067a792c0ad1e471f0c790c8010ee53c7e02380909e3b02c405983b49e371c3c39c4f1984a23b7a1d7c70b0e410eb61d780bd07593c5e35587489e2b199c38f422b8aca1caa114c22904561c1a789c2091e230cac1e94f0f8dee15da786c70d0cbe1c7a785c70b0e753c2618083ba9e0f03ac1084f05844a00a2781c5050aed3c060f783bc9dff134c3714efd867a04c41ad4efb8e221d2277cc1090e0d3bde1c4838b06860ab2779cef30e0d3bd6198831d01853bce01180250c293bc611782f905593bbe17b82aa8a030bd415644f789ee02d42804eed802e00942084eeb844608841c64ee987120e341108ee785ee0ab2772c3a107113b8e2a3854302193ac61f38eb09dc3131c1f3847e9dbf0d8c1ac4edd9dba2edc21c8ba49dbb3b4c5dc843d17453b6e1878ed98f5a3b5e40087c29dab02c405a85d10e32154a3e6c8010f993b4e227843717513b4676385529d9f018c38d842c9d9b1f64765c7f90f153b2619e83589d8f076438c85d09d8b02ec014422584460894383454f8e36153c03184c708593b0e38a87269d831b8c37582f31d7f13440614ebd8df61c042a84ebb8e261cb23f3c8010fcd3ae626184fe9d6f02f41084eb581d20cca759c2f30d953ac626384768aab155437e854e9d5f130c27f80b10ba13ab6128862c9d5715442a7871b1d513a761f08e9c9d531304753c06307be10b2752c4c109fd3a8e0ec85ed1d43130c2e84e9f80ba13042164e9d8926096625f8476848f144c28a870506b2096412380289d37117c2ba4e99844e0aaa74bc45f0ce13a5622f857a9d271914745450f82160662286c50d0a1e00a2748c7231d1f1bc41a64e8d86161b7a745c22705ea099a744c30b057d3a1e26f84e314e1) (ReplayFast.packedGroup 6 0x1d4640087508fdf20043f847df90021f7a3e9c7d30ff91fb63e987ee8fd71fb43fd47a98ff21faa3d1c7f90f451d4e40187528eb7200c3d440138eb6004a3acc75900251d563aa80128ea71d4c00947518ea2004a033c0cf00aa019a1ccc37503920b8c1cc4e8b80aa06fc068802f0346019a6efc2f70d4a0e8415947cf80b240023e0c0f70f63015c7a247ad837e1ec23c8c04b1fa51e060738ea48ee70184749426780c2099a216c06308590876389872684370184745414185fe3e4a056c141015a366c6ef821b1a7e36ec10e8b91083631dc0a68df68c6b3b5c149441b81aa0b6c02c8f770ebe20043d68f28843b055c6fb421b82a637da056c1411eae02b43e082dd043608746738bef19d2337c03782b9043240ba10ec1c9043a01643b98b79182a348c068802d07720694033cfbf00cd087603882dd1b222dbc68e8c0d06ea03440d2802d0572106a10dc7cf19d230546c88b79029231a47de821b043a069c6c88b7901a201640e48071005e03d416e8f770ebe1d8440088030f221eb43c081870236141437c82610c6a37427dec0d105ba3ddc7bac75f10021eb412e47cf82920b7403987cf18ae339c5ab8bef04320ae414987638f7a1ffc3b190348f9f01cc0a482dd03920dd43e7821905321ef43ff8153206d3d7659c81a7164d1f3e0398c0d18ce0ae407a81a7052a3ecc0c240ad828202b43e0cceb1b2636cc03881c906ea0b9c10c82990f821fb43cc8dd702a634a43d8814d18d51ec603880f503460612056cf57028202b46748d9116f207243ba8d2307721ec4634814d1b691eee30880288f73128427d47b181a2068c7df8f768eeb054c6da44db9b8e11046e8425d80b20972056cf5702823ef426d877316ae337c0568c57029a33d23b9c05f0eea1ec40a687731a651ec6630877387721f3a26dc2dd16de339c68e80d103920dd41dc903d18ce05346ca40ad8772070c068821900b201cc16e8f770ebe1d8c40087ff0ee61ee43d087c7015a0a4c0fa81f11eb20ad415b84db034233947ba8d068eeb0b74039821906ea0a643dd88030eea1ef43ff87b10eaa072402c80f51ee6068c5b180d1005e02b47ae8013095218bc1ea841d085a354281ec1a30f2607c27dec07305ba3d5c0a08fbd0432054c0a490370ffe1ef414c837519e940de3b18b8318e240d60688f769f7b05040a98d949eaf05047ab81571bad3d5e0a08f571f7a055c6da5033856a3d867b08fef8b4a025212fc0590f7a097c3dd4fbd85ba01cc10c81511f7a3fbc5f78cdf057240be14987bb10061f147d84fef84320b740ab8c211a66032c15c81a51fdd407680e81a503462f5a80ecbfd034e3182809c27918093fbe039837505321f043f687711ee6000c03e4fb185ba3ec27decfbd02ae33d27dec21900e60b741ba82991f7a3dcc07a81571fcf052c6384fd58b5638627dec0db03423d8415a81571f793f2669981a318e13ef63dd88030f8a0b746998fb181aa0ee41864f7380e607241ba903303093d5e6c88ce702a234741dc80d506ea0b747ab8d949edf17646d4479380e61e8c3cf87f910061efc3c98fee9eaf01cc13c8d69042e0adc76b829899f33d5c3dd441b9f620a520a0c41b0282366c6ef8dbb197237dc67c80f7038e01c47b782b704f235d27b7c21905b601647b947979aea09e46fb4141828233ac6c98db3196201c40e4837501ee01641738219206d050616e87971f92050410c807300b20b747de8bef05723dba7e4c2dd1b22339c6558c0d00e607241ba80f705720a543e087ed0f3206140d281a71a3a0574633479785ba1e5c7e4814199d232bc0e48db501ee01640a0805904f2404c6b54fc985ba3ef410c807300b23ca43d887ff0f7a0a4c15b8ce504f233d27dec21900e60b741ba82990f7a1ffc3d8805905ba3ca27a7c1c900b23ef23cbc79719cd390607b8e3580ae1d5a3cbccab01ee015c0e48d9106ea036c16e8797034240f23cbccab01ee015c7e4477784f235a220dc41b0f2e366c6ef8cf91b762e4465c80f7038e034410c807105b601643f28c771c6a39043bb8d3e9c8303747a782b51ee538d63f28c77008e071c10c807105b601640d081b51a7e1e1471a80e11c7a114c721478581ee071c3af88010f0a04f271ac0d11c6a0a4c3dd88030eea1e7c3e280ad03e60c3c25485d309ae1b3c27f8e3c9c6b034403380331c560ad404a8481094238f4273843b08a2390471a85391c7d1f9607b8789838e034402c8fd51eed1dde3bb8f71052618bc3de87bb0ffe200c3b187750f8a019c056830f0066107c81a477781a20b6c02c82b5056e35d40248091013203842408e3d09ce39043c487ff0eee02b42568e350a72114471f44e7a03a12bc2ec877310021e743f281f50616139a7b9c75705251e5e20d902f1b2636445b78ce7195601cc1ba81c901ee1e5c0c281a1207e34747f380d100aa01cc16e82991ee600140708da500ce36ac3b186d70ffe1f1c7ac503f8342015416e80dd207b1d5c7b9c07305320a5410b82b51ee635a23cbc0d100aa0dd403982dd0f2a1e5c3ff87f90ec61efc14c800500cd40ee02a8066a05f0b9c8178b5719d6327c0689039839a3cca7cec15f18cd106e20d8f9d083601c40e4902f1b2636445b78cab181a0b741ba805501ee0ae43ab8294a05f0724038805905ce40bc6d98cb106ea086407b90378eae)) (q (ReplayFast.packedGroup 6 0x18cc6685037a0f2313a7c3c4a9191212bc2588c8d1922079483147a5816202cc06a81bf00b20b6403983ab076a0edc0f8879d0f4a1fc436a84af176a1d145d847a5816202cc16c87a50f3a1d747c3908e9ec341bc1d54f359fde024263dc03f1ec11f9602c82d900e612c479a47b18eee086403980ad07221ec40688c7b0fca40da848d03b005a3082847c2191f16422614c905386e60eaa3f2cc7b0f6203443bb821905b21f940af8c21057200b48294d5b81a208643fe865d1ef11f9663d87b10eee356c0a9816d210e0ae45eb87e517c9421e10c82d90ffa0a4c31787bd1f02421a6adc21905b2308463882b9206a3fb41494c7b98f61ec43bb90891a66420c68b804901a20b640a68ca5038e03dc0b38d5b211a0ad484780e108a23562847c14d194a025407b81c708a235642508d4b00663f8a846c219208d422e1b98fb3830a3ecc14c508998f61ec48418d17009203443bb821900b20b6403980ad18c203d481a802f0ebe1d847c58f3105260a6415a907306e606840bf80910fe202cc05880e1076a356425884af1ac21d146ae4c7b8f621ddc63d80aca10b089412d504f899e3a9a63dc1d701a231ec8428f99036a058415a904f076e037470b907d08a23852842cc7b210a012484180dd04320b6463880f5206a00bc3af87611f163cc41498299056a02440d0907298f7421402480dd04320b640af815302da42243d78f2f1eda1d9c149903518f60ad46458451012a12846445089a106037410c82d91ed618bc843875f0ec23e2c798829305320ad404881a1211203d40179072a1133d343e08c4ea10f40d463d8c8b08a210fc6448ea918fd42168418d6f2106057c0a98c650fca32a263dc0d1206a40ec0198c7aa107034416c82b720a91d8e10c82d90ec60adc63280f5206a00bc3af87611f163cc4840c29920e73df408c476381a2086416c905505261d8c6325071875a0eac38c906f85fe1d1a836ce7f0c6e39b2834ce1b0c6e382a3d8c7b1019641a45fe8b27019605a461050698f6202743bb906916c641bc10c82d9056e0a4c3de8d331ea6058c0ab8c6120e23292834c0c520d20a040249073056a41b2839c77720d2027410c82d905261ef47a99073170541fe34e8bb4a0fb17cc108507382be2ce407a815302762d22834c15d20d241cc3bb507b8e321d1a839c21905b20a4c3de8f53013a05440b48c71196a41c607a813a8f631ddc10c8073015a0e443d89071206f2ff415c9036a0e3086416c9073164e0ae414987bd1f8a3d4c3b8907102921f045a4507981ee04ea838cb271eba41c459c5073872241cc13c8c21057208640399036a0ef0bfc8085073872208641de8073208618d415c8c04a0e300d403e47b18f6241cc5b1907120eb06e47c7507382ba057c5c147b18eee1ec48398b629ef30b647bc8292a0e7318407a90711f1e06841fd906fa0de345a838c2cf20df09e469943fb84320b6415b87fd07f60a4a830c03f01b601cc1db90330c691ec63bb906117062ce406e87b1056a0adc5b5804920db06dc04847b181ea086416c82930f7a3d4c0a987b1169141ae3a282ff07650fee10c82d90f7a1eac3c18fc500b201cc01c825f07f541868309069856a06dc7c750678f9e41963c587c0a0c70bfc0615061815a41843bb43fb8072004c11e811b0c020fec30d5061843201cc31a905f87220ef27cec0f7037e1da43b7902d0f4606140f887b986e60edc1d547779f3a347406a877716de1ee460682b9034a00b403e903d0ed91ee63dc8d94a09f0b64039830d0c6a1f1c002903d9f0240ea7cbc1bf034600bc03347b9a09e319c0a687b9195536761ef84128f73011c06a87b9056a1e1481d80331b3a40f46d280e11f2d41761ef84148f73015406a81bf05b201cc82e800500660a4c6ce8f6d0f8a3f0c18784a909b21b3c6d280e10f71417606a905b81ee416681d90578ebe3d3409e5055842e00c4829c29320a33fb481d504f80aa03540df82d900e6068c07a802f20761d7c3b08765205a1fc479887a3030e046c0f98505209b16ac2ba47779f3a1dda825c037042e412603e8faf05251dde68e8d95037e055c65580f70eee0b6415b8217208f38d414950459ea604ea821c073056e085c31a504182be365281fcda5207b114c6d55037877a18d2817c59d04213f3e1f283e30e0d3e766ca8fcf16de03447ce81531fe632aa80dc3ab075a0bfc800c7190b7a1d1a7f9c02f01ea071c7f1d03b1fbb1d7c7e9cf4d02753f3e0b48d949f7f1eac3de4fbd834e3d627d4c0eb09f13dde26f848a9ee7181c0144f718a0a3d9e1fe85229eb71ecc765813a9eb303d479444e781b2139a3abc1cf0ead3d2602c8f489eaf072c79b463585b218d23dac0590f693d160648f669e5701cc7d4454f8a9e1542794c2e31ee50a4603982909daf0b747ac4ed380ea3f72752c4bd1fc53a4e1738ff2900712d47ad480180c6406a09ec1c102791ffe0e08fce8ffb0b847b847fb88a23b4a0c2c071030902060378080852f01cc14b429380e60a4a0c3c071030d062e038818a80fb01bc03e446580ea1192211c05b08450626038818884c30164130413f80ae04fa09dc0570275118e03a846288cf01d4233407f80de01fa041c06f01051fe6270848a853301cc14c446980ea11a214ac07305291d563ff87548f571ffc3d547838ffe1e0a3f8c8011e55) (ReplayFast.packedGroup 6 0x1ddc16d878901aa04646748bef04320ae414987bd1f02373406a8ce904320b6c5f782b9052609e4672803704be343208cc7ab1bc2305401681a501aa0e4481d875f0ec240b4798811918d205343ff8cae823303d408c4de185b608646f4802d1bc137a620d8bd702ce310422a8c448f5703546f48c1516f2069413c87ab006e35aa3d5c2db04f237446b58215057a01f43b687710f563e143ae823d2056407a6f8c14d17ad37be05980b1075537a606a81e71be237a46f78b27169200d40a68b389be3086406a81e705b601646f48df11bdf058c6f74e7b986e18dc6224def85b640746f79013006a09e46324df181ee06fc03880d5164e0ae40d282931f660dcc8374def856e412c01c8bd69bd3086406a82db1bc22c9c809821905b60adc149825f1889378606a81a5057241223c4c77705b60fec3c48ce917de337c10c82b901960a4c3de8f8102d237365ab87a5805a40ea3c4c3fb0f623054691816916f2032c3c48153195d1e26016903b0ebe3d343e0477799ce1ddc6c843fb815a1e941fd8d9319d636cc5be87891a5237346f480cf037e01c46f08deda07637ae3af8f430f9d378e07b8fe29bc30384170821900b200ac0198de10942025415a82930ffa3db43178fc31d52107c6f14dcd88a637ba3c4cceb1b66054c0af8cb118d600bc03881c70f1237bc06e844d08aa11046f08deb1bc612842fa8cd1898213e23c4c3c501ba075c6f480d305c2016481d875f211e1fc405c8dec87f71e9405683fb1b222de43c48c6919a2372c6e88047089a11542208dc31b9a3f6c6e34d5b9fba3f42668c4531ba11e26674839101ea00bc3c48d23034640d43af8761205a3cc408cc7ad0232323619b83768f1333a407a81530f1232ba3b1c0e10372128c04943fb991a03846f887a51faa0fec5ab8f7518ae05343ff8c9e87f732340708fd51be20fec6688762997b0354070821900b20b6403982931ef21ef47b686cf1f023d4c7e1903b0952000c01984fb094204f465e4cd1829a011c070903719a13426019903a99a3086416c82931ab61ef48438cd08ec71d8c02480e11e76356c15a84a3012932363d28c8d16ae341c2298d0c991b342406e8e7f1be21e9405683fb1cf63a2c8308c8d027211448404c8d81ba031416c807302e6313c64684af1ead3a2e05880b305b23a2c81a83b7212f423c3af4c8d991a10ec29c8c7ea11b0f7c2084f35804e104a73fc7b119bd34266f887a51cfe2d5c6838f7518ae059c2288d089cff3f546f883fb1cfe011c02487629cff3cd473dc1671cf6114c2288e7e9cf739f422a8e7aa11706fc06a821900b20b641498fb50f7a3334843cf53210703dc09e4f35837e035410c805920c23cd47da50819916056c6275061883632227eacdf104320b643d287b116ae337c841815f02a605b46728c57193e421c024802f206a03cc15a875f0ec202447c58f31034242027bac21905b23dd481a4fb585b201cc1498f791eda13647e14763a1061d8c0d18c649e77106c64747a58f4a3cec6c98db31bde33ac0b18c6b01ea05a46948157196205bc6f581bf007e036c7da82b5012a12842248de09f6b0b848464f3b8f4a00fc06d805d015a3cec6c88ce902d2348c0df80d502c605bc0ab8c691b9a32bc0d180f504f235ac10a80391ba23ed46e781e50986030c17f8dd30c660b6c76d901f056a1ebc04a8f310942046c2908dc29f6b175c0f98fb502753b6e16d86330da63b6c80f4f3b85b237c410c8fd502d2337c0b1815718ae418464f80f30526070471a4df18eee339a3d2c0db00ba02b43d28d9319d636cc6f4805905c201c46f6816902c605bc6948c6b1bd606fc06b8f3a9bdb12bc6f881e51bd937c625484b101860bfc6f847a581b6017405687a51b2233a46e5805905b601c406c908b02d2058c0b78d2318d237340df8f3b8346176c3f88f3aa11712bc84581e51b9d422e25484b101860bfc6e947a59faa339c68382190f49418615b827919c91e9606c82791a1a339436b87a49fab01941fd479d85fe1b2a348c03f0f6203543bb8219015a418479a80d5037e086402c82d900e61ff41498f790f7e3db47a587a31f8631c43d68691034603d41b98e1d03e6061c1d687451fa90fee3d880d5037e1ddc10c805905b201cc05683fb211602cc05880db01c22eb40b38baf0bb6425c3bd87f11f8a1e7414c87b903e9425e25784b117622ed43a2836b0765422e05687770f620fec0df8163029a2d2407b8047206e418e10c82d9208d40de15a81b901211f9625484af095a12c45d88ba1176a079403190628f4b0adc7bc43fb837e086416c83fb01b6038459c8bad034603d484587a487f703540df821900b20b6403987e51672068c07a8fb307f60dcc5b5804920de40da84ac5ab212704ec7e38186a0df06fc3de87bf1eda3d4c7a587a31f86061c0f981f10b560edc5d883ad0e8a2ed425d813b1742151c5a4503785263cd615a8f348fcb03540df821905b200fc830815702de40dc1498299056a0adc1b98091012a068413c8c651952361407a83ad0fca360c2508d7d0076148408d8d8b9fa61dfa3f2c2b5012a120415b80d500b20b6403984e70fca361c3a28d8aa06f03540df805905b201cc3de87bf1eda3d4c7c28f4b0f463f0c7b584a9206e068c07a81f3030e16ac1fd906f03ca09e46c3506f80ba030c17f813b19a6))) (q (q (ReplayFast.packedGroup 6 0x16c40f980031eda1da47e184d500fd03e604180f903132d5c13d8cf481f302b4170821900e60164041828b0f2e26c46238da917222d8c1ba8f290f260a6407c81f30f7e3db47a58fc3209a06226d4c2e10f5609dc13d8d6e99cf09dc6544c4780ee0b8410c81a5203a2d8c69f837505321ef47a98f4f029632923cbc2191b221e5c5c88fbd1f96311a3cbc2e10f56339c3cb4d9180ee0b8410c8d9117223d741ba82990f7a3d4c7a78149169136466c88ce785c208645b7c37519ce0a62145c0ad05c20864039805901062dbc14589b11b522e445b183751f961e4c14c8b4903e61efc7b6805f1e963f0c0c484a90b562ec40f1854701862e8417984bb176936a605680831b2208647948fcb01ea35a413d8fe69ad309ec65a428b96de02b410c828b17223ca47e580f5188f2d240a48b3885172dbc056828b18523f2c0a88be485172dbc056808304f60a2c6b48c468517020c13d8b6f015a0a2c6b4c1b5197b37dc10c8f2901ea31c25b7c083015a0b8410c807300b206845b78cbd136235a45c88b2716c60dd40d1829916721ef47b680471ea63f0c0498f4f09522d2402f80c303c62ec425784a3175935a66b48d9584f630826c8c27b1bed35a610c82e103423e3c68ec2b50526339e3de8f850f9d32f65b781a1015a0b8410c807300b2311c5c8837503920a643de8f6d1ea63f0c7a784a91692319e02f9026988f02b4170821900e60164041805d188e30a41ba81c905321ef47b68f531f863d3c254902717c9311e17082191f1e0ad414987bd1ea6054413d8df71e9e32d2621c1c9038e32e25b7c1a1015a0b8410c808305162dbc5c88b6306ea068c14c8b390f7a3d4c7a78b49029a2e0a5b7c2e104322dbc614901d06ea0a643de8f531e9e052c5f24b6f83422dba4d8c1c9037e34fa14bcf531e9d0a560d08f8f01222d8c02381a316710a2e04182f3017a0b8410c807300b20a5c108828b0bda0a545c88bb517620dd40e484bd1e790a5604182f3017a08442f6815116de30a46238c4317ca12f4749428b81060bcc03989b1052a2dbc5c8828b17692dbe1898f8e936338f41ba838b13610a5e18a83c918423e3c5c1429580e630a4623828b86ea07242588f3c815b020c6738d91015a2dbc14b8c0d052a0bc46338cbd1a3a36546b4828b01da40fa145c2e51b5a06fc063802d20761d7c3b08765205a1dac3d1807d03e60ad41458333030a062437080f91b4a17642ba4da7890201fa6cac3c31b2935a60418d91015a0a5c6068ce71ad22dba6cdc5fb0c3d1e9606387a49ad3319c06387ab1ad209d46ca4c67834a069c68e904118cd0a560568b6f052e30340638d9119ce366c14a87e69b27030427c4d6d81d232ae2f984f8852b339c6c880ad16de0a5c60680c7005a020c14a903a873315c40c54295834a347407481a11b3607241ba82e3018e0154038875f205a3e2c3e687f105320a5400682b5031615c46558399066636ac2298da50dc236b425e8da903b234362f6821087330edc1cc4cab89520bcc6d684b1097a36946d485ed1d463b1c3a442978106037c0568b6f19ce364465e8d1d019e0a5c3f38d9b05e232ac018802f1ad2319c0dc8fac9957033c0df805500e240ec3af87651f023d343d181f31a1a420c6554d2983ca0eaa686c05f03c2030c2548f5f05ca36b40a084e71ede3692675c055209a1fc23f3c5b10ebe40ec00180051e5116c61ba82e3205a3e2c675800d05310a5e06781bf01be06840d18fad18ce35a4023821700620244049903b056a1d7c82a8f8b0fce0b5c05582e305ca0a5c6cd8dad06e6060418f8d0d03ca36a41d687310b6217642518da49a1b0ec43988745094636a47ef8da49a1306dc7d64ceb86ea07240c24cbd9b2a02b45b78dab08aa05b46d349b18d0626c2056c0ad1b2932c61cf80c298d70bc40f29016983307942734b7d842e0a4c7df823c8f631b2c364860b0d091e7e35380c2815b09ec041c0ad0106375a0a0c1e100be05023cec1f300fe1e263b5879e810702b40418db48eef3f3c20a4771805a069403343fb89a20fea348c2db0c661b4c34d44e785fe3afa20dc6050d09097e305864e82331e2c1304083815a33d43bb821905b6046415c82931f8a1dc43df87a3019601cc02c80ad0f6206fc0d281f30ef6097c04185d30952120426a8b831c2a039c27c4119815a33d40568c210f621ddc0568119170606fc20d8691196a139c0708e1508a2385c21d85411c15139e023821905b6016427387631c29139e02380d500e63ed415a80950902139c70c84510a7a385a3c2cf8303e51a4634880e11c2a114c70d46918272106c02381bf01aa1a4470b8789197a0ad404a84a10f0a34247014789827206fc03982db00b2385484582b5012a12042738e19087614e4705469181ee106c02381bf01aa418c15a80950f0a40ec01984511c06128470a441b883631c21fdc7450f390466056869107f61a443bb87b102320ad483a469181b602b434843fb829632d208cc1bf05b608647208292815b0fec0568d9319d636cc60c87891a5206fc0648d0d16fa00b408c8c6b029a378c6584d0d9832364c1708ceb1a52069406487ab04f235b23d5c2bb20951e266d98ceb183205a45be811902be31aa12fc02d018e412208cc1a701ea00b4063821905c240ec3af87611f163cc41498299057641ca056c3fb015a) (ReplayFast.packedGroup 6 0xc47e8875f0ec23d0c3f8875b203e12a431786330c6e374c6e382f3018607540f18d231b9e12bc6e586e11d52370c30c823d056a0ccc1db80671f2e068478f8c68830703e40418b7902ff09ec6da40f9815a020c07c817f030606e45f7802d05c2086481d875f1f1613520dcc18319ea037c17882e1078609d46728fd103721d7c0de908e83730bc4170807300b241547e882b50ebe0ccc3f8908f052a079468541838306072c0df81bd05e20b8410c83dd0372311c5fe8d5d005a40ec3af8f431f163dac14c8373076a1d146b086390a8e35420dcc3dd0372060c0de82f105c20f1c20f43dd8372060c1ee850701be072c0df82f1188e357402f89b118d613346ac843b1aa10f760df81bd05e20b847e8875f211e0f1c69941b98306071c0de82f105c20f0c847875f1fa240ec0158033005a00bc1ee8df117c9060e0dc84fd03060e441808c211a660eec3b844fd8372060c17882e1078e075c20fd08f0ebe42420c1c21905c2107c14c837305e20f0c66784fd04ea0864170841f0526180403980590a121d7c3b287f1211e1e8c0f28d17030632a43f38d868c0300c415d8be520b62ff2284cfd1207600b460244fd87860bc40eb83aa837313f417086010ebe08647c58293056a0a641b987650f461eac69981b90a1231c20dcc2f101be011c04881a103e20edc0dc83aa9363017c0f080c28f5718043af8f4305c23dac10c8f8b05260ad414c837300b201cc3f88f4d01be0bc41e18ccf06660eac05b81b90f5603d4284813b194906e60dc8f1e8fcf07cc07b90948f57323c7c386330dc23242300cfd1207600ac019802f07ba037c6b78fad05963fba1eec27507ba35f46328d8907be11542298d851b0614c4250841089fb0bc417083c703ae425c7e884fd0a0f34246b744fd9fa2075c1e380df05e22d5c25480c300c60f7613a8d7f088236220bfc0f902fe020c1ee80ac89ab0a4c15d8ce504ea33d21eeccf51bd63f4413a8ce485171c642de874a82ff03e4056808302fe037c074828b185234fc0d282e10f5635d413a8df6851726c4170821906ea107c14c4183980a069468b417f81f202b4170821900e601640418bb509aa07244d8828b185200b481d875f0ec23d0c7c5876b1e623dac14c817f0306052403f875118ee180408d850707ee0f7431b8e42851707244d882e105163e6463b802f1bd9135604180ad01f22ed4170821900e601643f3841f05320dd4614802d20761d7c3b087651e861fc43b58f310f463dac254842118ee052469f81a500fe07cc24085d309aa38f427e86e11c8a18cc7214421a05a108220fc2e100e601643de8f6d1f023e147e1903b1ed612a4019802d083e18bc6198ea7186d1f9e04180ad01f21f9c6fb87e719a637ac7e8450985c20864039805901ea00bc0d1903b0ebe1d9481687510f46061c0f9850919d51f9e170821900e601641ba87e7053206843de8f6d1f5a3e047c28fc31fa240ec7b584a90066107c3178d7d1d4e35fa210c0f5034e1d440c3807f02361804210850907ee0f725dac2e10432310c65c83750fce0a640d087bd1f023f4481d8ca9005a2ed2621c2e118863cca669c2751ae92ed67d68be485170ad416590551ae903e6056808301f20a2c0c44bb18d761d1a14ac4bd095e343c3708d0685170b8410c828b0162039406f80e9164e2d8c0d281bf052a2d245c1814d199e2ce41b980f51f650a560df82f105c2086407b8fb306e60a52368c2f1052b1b445c1428b85c20864145829516d72d245c187e5829a333c59c837305321efc7a587ad02a62d8a14acb8305c20a54593875716c606943d5827516d51d5e3cb815f1eb90a561e180f7038e0bc4170821900e601643ab8b63052a3ecc1b9906f05260ad419983ab03ca2ec47ab84bd095e2ed43708bac852b0f0c3ab80f7038e0b8410c8295056a411a3abc1c705e2075c3cb81a116ae075c3f2907d17590a2e145875705c209ec6738cd29ad318143124ce7834a34ca3abc27b02a21d5a669c7ab04ee35ba3abc2e10b621eac3cb8ce68b63069c0ae8c70851716c41458756999f078417886d187860eaa145c5b105163652273c6a50d050a2e02e81e105e2030c25482e1051606fc0e58d5d09ce31ac2668d611ab2354431c8f6b0f6e1f4c34d86d11abd0a2e02e81e105e2030c254803f05c20864039805905161dec7e28293056a3fba3abcd9504f6311c02e82f105c2086403980591ad21d5c6528da903ca333c6d6877b0ef23f143f587a305320a4c0f881f306e60ad41db85d9075a0ccc70a87310d9e1b8434e8cd29b5b079466780bf097a12e42578cd31986385437087811b57167427d475784f6311c02e82f105c2086403980591a6636a405f81e51c323d5c3ab84bd095e0a4c70e8e15056a1b8419983a50f6136a6170807300b2030c2548b57076e3ce26b4c27b007e311c17882e1043201cc02c81a1052a024c14582b503ca0a4c3de8f6d1ea63f0c83c8ccf095e128c70a475781ee1d5a623c1bf038e32922d8c1510b612d5e170821900e601643bd8fc5211116c62d881a11ad21e5e0eb83c705e20b8410c81c701ee1e4e8298fb28b63075c1788169196a0b8410c8059038e3084145c05d00e63e3c06182b509523e3207cc0ad05c208640398059010603e407280df01d203b45ab8b9116c62c9c4d88bad06ea06943c98fb30532)) (q (ReplayFast.packedGroup 6 0x1c9c42f44178dea187a207c40f0036105a62bc0e10129313e1f08410988f1c0c3154c438dea186a430c06f00e60b02429c25506bd21161b2836086f70dec430870b108a214c620c5610e4530de19686e49867142c29a4c2984a20d82422c37b10c21c2c422872287c71c04313862500a20f8c20848458abe166c4224c15881218aa602c2a307192ff6346867097cb181433f4bb5840e0f3a5c8c55d16d52df619a834e96f318240144b6f8b5a15e25b5c70b0e452d8e19683d296931494377872296731bb430d485b8c123dca426c3171ff520e635980c285830c2c16047e585fe1b1a1bdc37b0fca214a41bc115035d1f9603880750b26166c41c47db85461a021bdc7e510b61c64038807500e619c433986890de61d242bd837b109a20dc2cc87da901f181431347db8fb6203a419c5c70e950dee038807307220dec1d08832964f0a8c1c347e580e201d43f28b27101d217677f848c8fcb1f943ed88368ffb1a9437147e58e321ff441983a10e961d242d486a510ba1f9403880750af12c9e2d18599107321143d5884c90070c9c37447fd8e3201c403a807306f60e443a587490b521a942bc885d0fcb21343f2859710711fd611082ac8fcb01d403787e48fcf0c7c1e647e589c212323edc07100de06b60f781ac8f9f130c3dfc4f501851eee2fe86728f5714142bd479785ee0e0c7cd47938e321d3a3c8c0590fb61f5c7978f5f0012407a3c4c37507351dd62ce847a8ee303ac686476383b203ac80a475780ae200c766813a8da3182c33f46018b2616740cc8017012516c601f80928a130bcc37084c50d8d141e0ed8103032d13f62c5850e89b71c643a4442180fa1e240f940678772070c0334295839a04ea12fc53d02f5062615b82171ef1060e365825f0d9103e630987ba815b18ec320870681370fac1f48706810701cc17183751e7900e604180ad01f2027c01c809b16f2033c0698d231b9633a40c18d6b04ea36d20c1c18305e2075c40084da830708546dd817f0eea32ba0bfcf4f0f16097204dc08302fe00e607c809d015a00e406780d3018e026c66f8d0717de060c2108c568307060c64f815319e9060e0798f5b0f9d026e07c8039018e033c04d8bfd1842311422a816d1881026e04d804701f200e406980cf015a027c0c187631ab1060e10c8d1d1f31026e07c8039015a020c04d80d3019e027404f818318c23564699802f01ea08646af818903423ecc1b98ccf194a3f4c3bf811b089a110428d8d4b1aa2012c250908c83130bc46af844d0882352c6a887911001060e069809d013e060c6388e1505e2075c04f83c701ea086404e818903421e4a0c4c1d7078e031483e418385e2075c13a818301ea0624400829502da361421f8d7e89ab3f3c208429585e2075c400816d03ae0f1c178821907560dcc14c8f2b0f7a3e147b5906d083a1154737418982a6075c1e382f10432333426a83aa8307075c1788c89100231fc21f816d1915026e07c803901a6033c05682190136027c02c81831a7e31846ac837501ea00bc14c87bd1f0a1d541ea8f6b083a18bc0dc8d50830703e401c80d30136027c05680830306062463880f5005e37dc10c805906ea0a643de8f850eaa3dac1ea841d0c5e06e4705418982a6027c06981830136062407a802f052a334c72184fd0096113471544fd836e027c062809101260ad42508b7d0c3238aa14ac21900b20dd414c87bd1ea63e143aa8f4f1ed60f5420e862f198606e6260842c8313419c6274183843238f41ba82990f7a3d4c7a78ccd02a6385201cc083031203e40568083037200e40c18295164e03245b18b83029a1d5c5a4429584f6057427e418380720a545c1814d03050a56062829504f634cc06b8e150843011c3b14295836a108201cc219013e00e414a8f5d164e03245b1879716d50a5613d829509fb30840648d32852b09ec0a88c210b621e5c65a4039813a027c01c8b3909fa0a545c1809f013a13f45b180d7175a03d410c8fb306e60bc41e187e516920eb439890450142027c06287bd0fea0a4c15a83330d9e1b8483f44fd9706075c07a81531692086436884d586e638d414c4039818a027c26a827b05e2086401c81e11a66035c70a8141100231ec15a82930ffa1efc7a5831f07560dcc3d68c910c7231fa01cc09b013e031469980d71c2a09dc6b78cb5007e086407b8c71007213f43de9033052513f610c80591f0a1d547b583d50c5e3a7c83444d5884206843cb827b02a232d2210c1d7078e00fc10882978b3a024a0dcc1b9015a03e404f808308422e0c0a68296884309ec6fb8219013e2dba0dcc0ad010603e404f81b9197a02b410c808301f2027c0dc827b17223d6459c429784322e445a483751e9e3e9414c41b983723f240dc8b83034236440a88219030630847c782b505261ef46fb8297196906e60dc827b052b2ce40d18b628373054c13d8183a0ce2d2207cc08301f2060c0dc82951b69107e358874687bb14142ba429599d20a54634814d195e03dc0e382751ab635aa14ac02f20761d7c8168ce91fe632bc0a98ccf1a460dcc3d6423d80c6030a0dcc0f91b6a03e40568183010633a46dd81b9182a00b481d87611e621dac0e4805900e20b9c3af87f11e863ccc65782751ad6085480f8421029a31a20dccdbb19d2037c17381c91e6632bc02f807100b209d46b58dd1042a) (q (ReplayFast.packedGroup 6 0x2d0431b8b3d8cca214441e884e8bd7017c02e85eb0ad605ca2f5c5eb0bda2cf421b8b3a9fb7174c1d88fdb0bb9409e3ec87d71d963d7c003813a9fb7174c6e680bb016e018c02f85590ac2156c4248555165a16542e84f458c06189a66ec7010df6154a659c0711e89307e1738f3297db1c6c82947d5817602bc0318e751ce213fc3ea871b2095194624f84f888c70f6c25980bb016e18bc3ea85d10ae2118c211464d8ca21bec3264bab975611545d9c43f1c252eae70784411c492e9e5d3844d086a384a5d3ce01088238225adc4351c0900b605d80af00c6017c7068cb31a6213e40678b5b19e603dc09e8ecb0eca40ec0168033183e12847004b5b817602bc27c904716a10ec6031805d16b60ec4402cb8108a6384a272c4e519ba069c5fd44e58352068c5f643b187622d6c272880508a61144031805f199639dc643816d005e03cc82c8d56907b1c6c81348058762114c2288b5b00c6059c73b43b189ba37341d885610ab620f42d08848876313745ad805d00c62e9c40284d709ca2e940b3816d166e2d8402e806300be2d1c0e080f300c22db405d80b9016e3dfc17482e105ce0b6c5d58b77171e2dec3a283c30ba20ec42b883831fb62d52402c05d00c601d4038880517422d542c68b5096b7138c5ad8439086e3734392886296eb085480e4b5b885e10ec21c84d709ba139426980bb016e018402e8021002a41845c5906716ea2e7c8208411176617443718b510e8a2d6c7498b96a083017421c843708762ef4217852d173d2ece21c843b00ba10dc5de81671682419c8308bb302da2d9a5d9c1c10ae203cc7ed813b16b61e1c2c687e120e62eca3eac7172081118e3ea8462a0e70f6c2314f37838e3cda5a8c0b7003a16940cc4b2f8a0a148a596c71920a52c8658f8b2f163606945964b1f963e2c840d38b50963f06a40d18b1ea0df418c5c0506d80c601745c08439171541a6031805d168210e459b506780c6017c02e8b4f08722d1a5b3c06300ba2d9c21c8b60a0c710ec2238e00a0c3018c02e90611cf2114c5d35061887610e45df505b8e2a3dca82ac56d0e4d412e05d80b700c6017c82585d0a0a7018c02f850b0aa54136387868f0e6d412e28885529eb73d6c80f504988662e6a823c0bb015e165c27c504180c601843558650a07f110466a50378b4a1042819c3a107a140b63888728a0570954623cc4706b1409e03180610c06193a80ec2db0f69404e10a8ffb85d2407a7f9cec508593fb6267842c9fcf1adc30586489a2f126c3b7c3e108ed162e2c5819e85230dd415c8291030a000c0068d1685231e647a58fc50ede0a44002807c9fc715cc0c54fe183a20bac7f04d1785b2345a7efc057039e1dea7eec51307de1c1a7edc1c701ee068c8494fd59fa61c1a7e4d0010e1a3f542c990010d1227cc7e4859d13a93f5650886b5142d3f4e26586771f970fbc23c4fc98dda37aa7e1c07b03613efe38887269f7b1aac7dac7170e8d3ece386871e9f5f19841d74fa58de6187a7cdc4011f3317f430d4f978dde14927c6c3ff0cca186a7c3c61d0dda1c827c1c1d71a113de67a886f30cd93dd6385871e9ee70db43944f6f8c0618927aec6591eb317ec30d4c4f8c4e18940288c4e9887310c1a74f57868204941af4f518b5a15d27a7c68b1e7b17fc3364f3b811e0b4279cc04b01313cae12483609e5316a42f04f179b6e309415c8dd89d9b1c5c78b4ebf87221d22753c4df0db13a7e2fd86f89d1713842ee4e7f841a0f4a722c4030c35390620185229c7b0cb43754e358d121ce270ec6a30dc9316e1f9862898a3316c62881a5179d386608a834e9c2f12dc34f87eb0ef537c62fe861c9bdb15745a44deb88be19b26f4c45f0ce537362b68ec298bb180c3834bf98a22171c2c84beb97d6373462e81a717f12fae5f58cda9bc709dc1e94de18aba14925f8c1a903462fc26ebc3010db9374e330871e9b9f1c54629c56d0e552fae62981a917d537360d181a517a1372e34a8f1a9b8f0a341bb422d845a08bc3834dc380e60b643bd4dbb89660f6c21187d508d11d4602c82150ea136ce25b83db0c72108a6d6c4790b2e11fa6d4c075096a1fc26d3c2e703a23d7a6cac3651b2304b41b045b38baa16ca6c4c0df059202526c3c1dd0706065a6c2c0e919d1360e0748d7f83b2030a6bece07088e387a6bac2ed058e35be11082aa9ad71c343904d618cb61c826afc5130a8a0fac3834d4b80be352a6aec5fd0c3d356e10d82809ab314142924d5186160eea686c7151a19352e03185549a7f133c3a34d3381d603745ec4d238a720fac3a3863b0859347615b8fb89a2f0ae403e8faf1f71343e32282669a1b15a43934d0b8a0a3a6a3b8c0c7005a1dc42f684f90342369a684c2f70185341e3408ee099f303cc07b8bc299d704240cf4ce983ae030a673cfed1f71339615c82191f71337e028802899a7085c15d8fb8999f02d405987450d913336192808905a1330e16c830d19f23ee2632c4c718c932f60e08f51027d32e60ee838305ee0eaa65ac3831ddd32be03d849099530e4414483868ac7158c2084ca581be025264fc4d11d65324624185dc991f15bc3974c8b8bf6187263fc31f07a531ee094835a98ef09241ac4c7182620d941ad4c6181fa065a42fc68d0e710dee630837b0ada217a634c2f7076531961f3842c98c30dec42f871506f6) (ReplayFast.packedGroup 6 0x2e941b78b61007613642f78ba289b3174c02e806300be2d1c0e080f302763d4c3d080b7015e035c0f981a10352068c592860116a900ee02e806300be2d1c0168b8106de2d840e080f302763d4c3d0878d0eba1e1c01d8ba301ae0ec40f981a10352136459243b18bb20ec226cc0d700ba018c02f8b47038203cc09d878d0eba3b2c0308b6d015e014c00a8091056a212c5bb88490592138c26c8b7b100e0b6c3bc484b81ae0174031805f168e0704079813b1ea61e843c38f6d00c22db405b801d00e60b8410c8f7f1f72135c1b981f3032e068c5aa403b80ba018c5b080bb015e13e427f86cf0b4a212c01a803b164a12845cc484b89021dac02e806300be2d1c079806116da014c3bf8b2509422e6424b884917422ddc1ec8840909302bc00a8091056a0184031805d16da0b245bd82db01aa0c3a3bfc1a90efd210603982190ea51e0e01a877f819201fa1b7c06300ba06dc0b68ba4836f017403180b7015e008400a81b70a36156c290855f173210443bf87830b3a08441b788548f07017402f8559021e05ca3bfc1b70a36008400a806300ba148481b8b98836f017403188410efe2c940578015036e024c031805d094612945d18443173106de02e806300be1dfc5928559021e06dc0b9477f80ba018c02f8b4701e61dfc5aa81c71b16212a3bfc03500ba018c02f8b4701e602dc00e8199033e068408d877f0f063d343b6829502762e3c04e838300fa2da45bb48418ab2018c02f85950aaa16dc6e688410ac22122425c035034e046a3cec021002a166c42b416783521e72016c06300ba3264016884b19062cd40b38b36966b01745a0816716692d0602e843302ce2d02641c84b005a018c02e8c82990f018c02e8cf3190e2e62679cc7d173e10bc5dc4c87974611145d44c83907a2e025b4c2b905762dec13a8b6899031c6c3274b4580be01745a2842f169531f621c904898f310bc5cf4b33968a10cc5a7484b96661134425802d1932018c5d3806302ce321a3c2c785207531be3af903a970739542298e589667018c016884b1c0232640b38c78909700b40318ba7193200b421a844102ce31f2298c5ef09f100b664c80bb015e008400a884b005a10442988b33087611042b18c94966701740108015082214c405d80af20d22cec2b1c56309f100b60168c9902ce2ccc4258b830882127c64a4b8380ba127c59d4b339096017421d84391681212e031805d10962ccc6408c83166d2d4e3f685ae966700b40b38c98909732643eac5ef017602bc328402d993200b40318021002a14b4208859d093e165c24c8b5116661f546378e0d1c1633cc2b98161109617646984b3380ba008400a852d0822165c5a88499093e16745c28b3317062d4c2b98161109617645ae47d58042005464c852d0822127c21d87d49ed71c14731c6ff0aad38467088b8108963802708c43f08622dfa64cc02d0b52352a642c0d105b62e263f88f7f0ebe000c81d4b73887a11245cc4b3d8876387a427c4511c1917ae031805d17762dca2f2c5e51cae115472c45e58896213a231c435088210fc732402d8bd600b423185e5171210ec21a843f167a398c2f38e5e97db08643da4bbf846e0d4a5ddc43f088210ec7404b8988c617940318b3f005a118c2f285e717112ebe1708f6a9713018c73a84551cf11796231806300ba179476e8ba900c601745b9cedd177a018c02e8edd086e2ee259ec021002a14cc42bc59d082121465d48431173d20164028ba48bcb00b423185e71a95118e01685eb00ba118c2f285e902ce2e222f2c4630bd601744288857177e1794016485780ba10e40b38b8490a3118c2f5806300ba059c5c047d588823882231c5eb005a1794031846302ce3842231c43b088217bc741402d9fb6373442a802d0ab2118c786885088c700b47ed85eb08c637343ea483d971610cc5bf47d590aa01740b38b3d1715118e0318021002a059c5d38531107a1052016c02d1fb6373442a8bed10a2197c42b402d805a3f6c6e6885500ba21042af87d508c620165ce84331779118e7ed8dcd10aa21042af805d0faa2eec01680630042005420884631dba1c92231c48100ba02ec05784ff09262ebc030805d16e62ef4231863710a11f567ed8dcd10aa21042af802d08821c92016cfdb1b9a21542f5806300ba1f5440288410abe00b45d28e57109f113473b402d80c601740b081671702418c01648058bd614bc3ea806300ba20145d28b990892215a402c7d5017602bc03188051cae111c73885a109f1201622a88568fab3f6c6e688550bd632143ea884f09a6373442a806300ba21042af8c9900c601740b388048fab3f6c6e688550bd6018c02e90411082157c3ea816702c200b45c047d59b9a21540318e770faa197c42850419fb617ac6e68855190a213e2988409109e199442b4b2d8de20d3a42bcfdb1b9a215459683af10ad321605d80af00c60174010801509f210442989041190a2cfc5d15041817602bc27c8021002a1044298806300ba326659f8ba4990b018c02e87fa967f2cfc22884531ced2cfe73884551ce517ae031805d0bd62cdc59f8c811907114c6434b3f8bd63f6c02e8063166e32146438455190617a46e68855167b197c59e45eb817602bc2f5843b086a110421f8c97192a31f464c85e90ca12cc682b8fd08bd7373402e806116622cfc7ed85eb10aa))))) (q (q (q (ReplayFast.packedGroup 6 0x127c59940c780ba007c02f803b018e017402f81b7166502e62f7805f003e017405c80c7a0ce2d2a05cc03b003e017c21d903e8103017c5a28435087632fa01ac5590e49007e05c856b007600b402980b9003e031c01a8081087205b42ac856d16ce0ec4392885481031f540b680f300c201745d68b7116ca12cc1ed81c102761e3c3ee84230c6e2ee201ac0c70172008400a88070172031c040801f00a605b401680f300ba120424d851b006a2d940e0836e806b00b401a801f0172014c0b680cd16ce07041d881668a37007c01d805d165210e4595441d8b1a0662040c49301010dbe0d4851b0f0507ce0e0836e818f00ec02980b9003e031c0b6802d017602bc02e81f30bde13e4240841d0b4a165c2198b51163e15b405c85590e4a204220ec05d16be17d459141f38bde07ca063cc87003f02e4029816d007610d422085eb0c02007c0db8d4e803f180401d84410172014c0b680611a3e180401d802d005e02e402980f3003e11040b68c03083a09d468c401f8c0217ac05c805302da00ec0168651003e031c0688bf4803f0204240816d01e602ec0578753206a1d7c7a6811b003e1d4460086cf0bd213fa040c0bb015e008400a8562803f40d43b0876b005e007c0404753888234aa3a8c441206a0b6c3b3875d061e300c00fc2b501e640d43af8f4d052a1d843b58441005e007c03f82b9034e338c6a38cb51a491946300803b088210d405c805302da353a300c785005917ae01d802d0172014c0b68785087611046b1441d842a01bc0638fd10ebe3d347a1875102761074053901e817300b4087805f00ba02e40b9436f81aa3dfa05cc03b0bd6014c01680bb015e1d4c27c80b906ca08042d0881f1012045440a40b9817602bc3a9836f09f1014e02e8053017241b45c240b980ba014c01d883d093e02e22fac03501e607043bf851ba08a1db205cc0bb015e02e21fac59b082106de05d80af094202e63ce84f880a700ec05d80af00c610ec2208053018e033c5d38bab1c42309469c84a10bea13e2029c02d005e40ec01d8441087600b401780bb017202bc031806100be014c00f875f0ec21f7c3b58ba71756365c65b8e21036e17d407984f90902124c2508e1b184a12cc1ed84650102210433482b5055a36da0dbc02d021e017c02e81708237073c09d403b80c600ec0db8ba707ea00ec03181b7023602ec0578e1308a638342fa865087eb00ec0318bab036f046c01d806307ea21240db8de508aa379a0dbc849101a046c016803b0c02018c05d80af036e146a300c84b01e6034405d80b7015e018c0308053167e2c9459b860108aa368c73782db206a1d7c3b08f4d0ed60a5471d83c50ee2215c73c460181a202ec05b80af00c601840298da10c0239b416d9035078a1d7c3b0876b0ee2215c73a4b37804200542498e9d166b16542084b25987a115461d4857839e36a2425c06300be331c22a8cca909305b408d480d823600ec031816d0bc91e8618583c08ea717b46a5460181a2018c030805f198e368471c82db207114c65c18447089a39ca1fac063017602bc1fa816d0a3732ac59f44d984ea189a1fac3c906df02dc05785a5205d06de59f84a10bc9046e01d802d00c606dc69884d91a4e046c1b78d5700c602ec057845508a635542988d5286df018c3008d568237018c02f8ca301e6018468d802f00a6008400a8bfb00de031c3d0836f0eda01fc24082751a2a3f4410a87610ea63cc41fa811b1a92146c208436f80c62fec063836e8f43018c5fd80c700be328c0308d1b005e068427287a11a7a073460f47a1803a02dc0cb837300c6361c69087a1057609d468a47a180c2018c68d821905c2031c8288fb889b300b4031805f036e328c07980611a3600ec05b801d206a0b6c3af8f8b1e9a0a5469e84d903421e845fd84e51b0e065c690837319c91e86016803b036e018c26c81a100be328c07980611a3640d43af8f4d052a1d9c3ae82db01a202bc00a8091056a0ef4186460188a611346a984a11a911366031805f194603cc0308d1b206a1d84798876b01a200bc08d851b09b2354c3008d49089a355a300c063004200542088481094201fc5fd44d980c6114c6ab41b7836e0ec401d84530c0200b4067802f09b21e821d8c5d307611e86031805f199506de0db803b005a017c0318cc50f0b03cc067802f20b118060db803b005a033c05b80af00c6018402f801d002a06840d481a30c02367c6628c391a0607040488197056a0dcc3c28fad059236046e48fd1042a0b84673478580be018c66280611b3e1e147994601805a068401d84530c0206a403187a11879201e29684108f4302bc00a8093016e00742cb81988f0b018c00e82db05ce0b846ee8d871b6118060d180631a0913660e08784852f0ec440641b7836e070402f8063038a332401d802d0bce017c03180cf005e02ec05784f90902332c2268cbb207612843b08be30ed61dfa0dbc03b005a033c01780bb016e02bc031801d036e13e424081f30b4a165c24f819909ca0a5c22684d90eda1dfc61e44d9819e0dbe017903c852f02e405b806300be30c465d8cff0efe03cc7ce876d1c523d4c14a41f3817602bc25184f8836f00ec01680cf005e06dc81e87a0836f174c01d80cf03e602dc0d0801d00c600b40db84e50b2606620dbc1a1015e005414b403b80c601740168b81036e) (ReplayFast.packedGroup 6 0x60446348bb9542232c45d8a3694530a2422c8a2912a61eec5628bfd159128a65858fab1dc20a2422c89530f762b1433886730d1617e45678ac086fb165c33a837d145a22541448953145115a62b48a358e2a1532514cb771452352c51a4b7b8802149a516c5970cea28b41be4b7783023e7a546cb0b0dca1b8c17684bf10c528b651688b7151a2d3608a8fa29617132c17c886290932124339437d8b2e19d44a9837c959f1c5c329495392a60acc060847f12e70fbc5bb495585da2dea4a9c22f0442189a1bec28908b22d844aa87bb06fa254c4be818110f525564aa897f10fe22ee0c087aa90c70acc013847e8ceb0a6c67985971b9a22ec5dd828908b2218c33a8973159e19cc37689a4959f2acc557c70b134b199c390497395622ff455c4675959e3b841448459155e2adc33a89a51551218e4b9829b19e6165c6e688bb17762b3c144845910c62d3458586730bf21bcc2af8cc8961732fc7708bfb134a2c2a5fdc70d1ac12d3665f8a1e90c70a7c144845910c628645fe867311ba17e437986f5022a2fea4d2c60302cd25d638086fb0a99218e770845916262c6456a88db0a0a045433a8b0d0a4a15644318603198215540a2871b180200a24b9c59719e622ec5dd828908b226944b9897917fa25d24d2c459051233cc6e6859711762eec5a68cc5134a19cc376855f1e29269665f89a49993148c1f98624998b11641448bbb169a268465fc55f16d5328e0ed81030331316e37b852498030fb44ce4bfb86a2149c1188c5a97771c643a384cb0f1e11fc30183ed1a1d2dde1f08624962b0e845bb48bb9b9a33cc2cb84591aae0a242ce88ba95cf1eec5fe88ce95a335645624acf89961b224ceccff0a4922ee4ce8acf1802328c5688ae711762cfc3dd88ce91772ff445d4ae7822a2eec6644ad18f7634ac5814acf959e2abc5598ab11f5e2a7a567cae7159e2b4446c88d717f62322568c11515a215746ac8ad3197e2b0a568cb171a062b42567cacf1629267666289a1133e263c4ce898712e62fee3858bfa965b2cb43904d6b9e0222ba6abcb7720f6132c3a0847f07da0fbc6874d55822a23426a9c1ef0361353e2fd86550c352b3e6818ace9a9710046a4c1151a7b14142934d2b9a062b12690cd21155d349e10d827e9a4b1c4c3244d2384f209ec16a4d218d1e2a9a68fc68d0d2a2aa268dc029068a346628a87069a2b1c4420f465186461b9a300c6010ca1343e3838d0586fe1d2a2efc1ef0bbd340e2828f5099ff15642a64cf386463392673cd7d170d339624a86ea99c7132c3744a338f7619c451b868b14652ab63458aac998b1eec6624ccb863e0b52664c7bb160a2ff45804cc7822a1492662c671132a1a344c84cc18816095c3154cbf8cc23dd265ec6f5069d32ee46d8115156932de3478f1a9957014416a4ca784620d4a651c7bb15ba2ff45704ae795d62b6c5748faf15cd32663dd8673152622f437a8e18990f1a243724c838cbe2b6263ec057197930ee08a83529873093431546758d2a17fc33a4c31872a0ef25ddc55d17761492601c24d0c5930063dd8aa517fa2a825fdc55d1ba52fd62008d5c97c709343134bbb8de619ca5d6c24d05a92eae08a8528974f198c7cd4ba189c6178a5c1c1ef03552dee17c86e496ef1d343a587170f1d2dc6388874a96db07bc52c4b6983a608425b3c24b05a92d9619082d496c325c43dd897296bf14945aac6f7069d2d465b588d886fb19cc37a85fd06fa254a5a7c70b12a12d364d389a317fa267a5a5c1ef0bc50a4616e8290968f14fc691442181921082041c1c9010518d60398634968b195c6b54b4387fe3d725a0c0591b4d16ce25785b28eaf073c3ab478985c61e220bfc2e702fd0f2607483c88d8b134c36245e5888231f2231c4630bc92cfe3468f78966f072c7f14b3385e23612595c0d51dad2ca62598ed2964b0744752429783be0a5a20ec1df08392c8e32a8c8a963f0bf46874b1d83ca41aa57bc363185121a619e83868b17077c2c544fd83be13f242bc6791de1215617a8e989097012412d48498de615ea420c07100e63e7a41ec2f90185207e2ff8672902b1bfc1c348118d12375a406c6610e4920263898f72900f0e843a447fb882a1f7e2d0841287930f2410840678e06193a017c02f00cd1f5619e83888f3b0adc7d8478f89960be433d86c68f0b13440f287450ba11e0e38c85110b8e15323bfc04d026d1dc670d8e270cd636da3b6c4031ab91d4e07680e90bed1d46331865d0cce2bda362c43b0a611b0e30186488c03180476e42c7871a0b1c77446518c022ee43fd8bbc8c032eec59f45eb9556100c53f458b8216162a2d8c78b027d158e06d85b08a37219c435840310d114063838fcf0937183c01443b1871a0ed21b7c2270a010a5e264858d0ba106de308846f0cfd059e38d8648818f07841d940b9843e099a040c6c301821b12029c2a3059d00ee10083ce805b3f1c0c5401f8c723fea00ac05f0076007c00a802d087e110466b402d80be01745a6843d169d005602f805d003e014c01d8015005a05b45a1402d8882017c0b68ca6802b02e400f803b002a10d421d8441005a017c040849f1981020602f8cd4805b110421d805f017602bc27c8cd4802b02e400f803b017602bc0108015005a13e44038080805b00b400f805f00ba031c58e81a9017200ec2d282971696)) (q (ReplayFast.packedGroup 6 0x2efc70088838a423572432c59910ce21e443548439ac21164441886510fe259c4b98479097e132c42188b110f9259e22c887f10ea21ec4acc4030f76123c15d876c907f22fc0d6883f12b2258622c8960920f04546b08459120e274c497c07b07fa123a483c907125e24dc20185290a4e15642818a3492c3045447cc8f912c201ec2478403140d25865df8a7692b3116445f878292ab0cb42c148439e8a193413486e6907f210c41f81150b0e2df41c648e787de2d82421c843117f25cc6e948b58e363172458c5ff0d2a19b2421c83f1ac211642c3838d0dfe1c0c4a3884310f3100c43bcf2d0d123bfc245484392da375c79686890c9120fe0d68dc908f2009c40ac95505590b0e03d82c28f07239c4c78967080615a603d848e83d3012404941ad8b2e16642b48a3b035a161c1c581e90f06345423c8021109a030c7d082d08f0728ec51983b283d302c405f84790036024c60041ad90f2165c2cc85691ac207a47de8d0f1aaa0e442c9878312ee22cc52781ad15311e0e40a8843107e1e0c4584843949a1e0e38687830e4520fe0d689dc902b256443b8f0112dd07a643c85970b3215a451d88bf1ac228cc0f48ab3102a2ac20f4c5970b3221e42b48a33147622fc6b081e9116a205445941e98b2e166443c8569146625040f48a4f035a164c54c41e98b3228ec45f8d6103d2294440ac70b102a1c8a0f4c59303d107b618086e483d316643678459077e07a20d6c1ef035a0f0419a83011bca0d320f4c1e9066a0d3411882cf06020f040f789dc83d30ad41c38391077606b41de8a9b107e210c64c8a931e1607a40f682d91e5a12f4792489f86460b3a43cc5970b32358443c889f1296258444ac115112929b618082ce92c32864450c7831691227e2cc88790b2635547de896114da228c44f88a10aba3c32679c68920f529b62b4859910f2343c2c9896107223ef41df8a6d11320eec18082cf04623a442ae888e94db3774440496190f215a42cb8d551f7a11641df896114da382c5004a6d822a37b473a49619cde25842ae89471292195c7d948158ab2205243cc5930b2e16642b48a3310f12056679854d0766205243cc3bf10f128ee05980c1062e11e4168801b012528ce1938e6c917f1c142c7838c877f0c8c6ab41ad83de0e341c3817d072206b41df807706020b4243cc5690b2e35842cc8459147621e456d88c114da261c45ec4031b4d21e643c8adf1bce29c243cce75117a21e47008559168a28cc45f4e7592c204541a9834f04620cd4169838d00ee05f441b4961930a379c4b04a3b8b3228ec50c855d1cea380443f4e758aba36845b589a0947715a42cb859908b228ec70588cd1bce22aa705ce0b14ae379c5234e0b83de39bc08a8b83036205f403b838b05a20e447054e6f932625ac6f3c403091e379c6ae4e6d859e0b44375824b1c3703840494e0b86020efa51dc55d0b3228ec6d08e018e461bbc38587251d22148c30c88ce9bcf08c403b82d29bcb08c41674a3b8aba28ea6eec87b168a21f26ebc96312ca1a5479645698b2e15a4191858308f20fbc6274dd388f2372625f8db189961b8a6d1c3910775368608a8dec9b3f08c41a64d85850e338e2b182d496a325cc23c4583897e338a2b4c5690b06278c14484590f7515a62c18569064e0a242cb84590f762d444e94583940e15a414485829ab315645194583864e11642c14d5587421d2c2c38c878dfe3b925b0c4bf08f128ce2888a3296a3100c24584d30dd5160e64386708ad30a242cb8d610b3211642b485831f7a2d445b087bb1aaa2ac45a28aa69aab1eec50c8fbd0f061eec5a48b451aa91e0e2ac878296c33ef45a88b61153e144438c8cff1b3d2d8640f8a0496a335645a887bb132f2d144cb45838e222dc43a3837f0b063f525a8c98f103e26322b4c2890b2e358422c851116a22d843dd8a61156636845588569152e0ffc6c24da18e161c8c39085590cae153438d8aa696c32a7c40f8a9d0ce619c438d85f90dda1a242a68d250ab21c8c5514b518a222d8414d82890b2e35842cc84591b42368c5a84da7822a362e5aa852696a3362c3dd8da7080614a408a8b5111ad369e5418d97115136862888b6105360a242cb8d610b3211646d08da38ab215342aa86ff018e161c1c44da19b16367e6cf8da115fa365c4644da18ce61bcc7b34d9f94f622946cbc11516912d862cb8d6116c2160c6c5c7151b0f15b42a64d8589ba122a6c0c1ef09ba178a5b0c59316c135f63328f7496c311642cb82891ab22d846b08d7d130e2e444d04d7d8ce219cc3dd86890bf217fc0b3898c9ac30f9c26384789ab3264c3dd899e9aaf09341674d4b87c230e21bec37d093a3002687c8150e9533ce6878cf29a571a247964d0f83ba0784731838c99e70e1c1c586ff03b6155a664c38703ba0662662c3b3070d300619182d097fb0234168465189961942546c0b115192eee38c870690c702cc05a886295cf02fc1d94a8d833202d4012847e94772d3c3914a37828e15521bec5a506f902ee01080ba945b144c0144a298a9a1c040b3495382fa1eaa0fbc1f7018522ee6818988817702ec23f4675909a1ba21bec5970cea0a2422c8a8d06fa28a45168953117528ce38d854c91771eec45d8ae717fa21240c08a3a945b28a45858fab1dc20a2422c89530f7622ec42486710ce61a2c2fc8acf1466) (ReplayFast.packedGroup 6 0x23ba089c113017626e2089c1ad122a044c05d81ad0f060df43c1859d0f0611642d5868909961acc23f8027055a16946878f2d072235ac54945ab9b9222ea089c1ad122a044c0d687ab10d6044c05d8aa515461674385845914ba2dac43b848b089e0eba089c0bb022606b422c87990bfa16ac5288a4f0e1622c4526866d0d1206b477088b68b57279c44a84591dc21eec2fe86731e5a0a2417285ab153622a41d745ab8d9e0dcc2d585ad16de3c2c0be8391071516ae344862f116e1bbc3f985750b561a7a45bc71b0e46156451447f38fee1f443f98f410dde1bc42ba857b069e3f843d683bc912b2a2c45f8a908f772d144f047998176277a3bac3ff0c35044e4a080bb835a245408981ad01761dd45b88d15074e0ea423d88e701851dd63cc8a19035a044c3cc87bb1f7a22dc770877508fe0fb42d287190a9a156444a8b48916f263c4cb899e8f3322dc2ce81ad116e1eac3cc48b7916e06b448a48b782263ef422c88b70e221d1c34488d891cf0cbc67248d99e5a19b42ff8a0491830fb46c348b7916e06b408987bb06fa1dd47de845911761a242d28f2d11ce217450548bb88fe009c05d874d0e8e0e9c1d486ff055a030c2d28a8d071922de08984591222251a3ddc113035a1e0e23d87758e32107a089c1ad0eea06b4089878308b222ec45b87ba9177236445bc5a512c1229620b834c8f77230468188b68227044c0d68961092a3b8437186eb114a132c366847f0e260fbc394826f0c9d1eae25f89248f3336c423d4113822616744b84113835a245408947338e1a285228fc3fd030b156c5974113948a1e0c0d684590226061428f85050f3226742fe8f2d0f760a242ba87ab0e6605f44af86f88f3314143858d0313f217f443288bb16d5147e4fa870b0f3217f44328b6b0a3e22ee37c834b8a420d2c6ae479997222aea0c2c185117614143858d03130a17f433986f905120cd44a9418592f62e444c1411388b225444838a210a0a1b3c1b98a0d1e5a1eec43282e5022615d43d584bd039606143cc87eb168a1a7a483cabf15ae2b24490855d11f308dc7484867866a0e1a328c4bf0ca11e0e0d68915148a219c0d684590f06045447c871d1272241c2ce89fd1a0627c247cc783022a1164491891d0b3a23e2491c783022a2b4c4918b170a0a16746f08aea924b13bc23d47759b921dd248eca3b177e2474681892492732bfc5df89388f0711644bf89a10f06340c2ce8986948b06b41be896094772b0c6818ada9467069c247492395a62bfc4d08a850a0a045448dc4030a4d244e1968ce490db008c1564867835a2454519897106fa244c0d688670b3a045422c8a3b1e5a1a2434a8bbf1dc211644368dc908fe0fbc69289231a06246a51dcee108b226746e4847f07de22c451d8689197a19b251dcd251582340c56c499d95be340c5634867946625c41be8913022a06b44ce84591e5a1a24433823717e928d611b8df0933b3b845828ac91b92141423f83ed0e2a2672519c971122604540d688651466132c23f89730b3a2172519c96712e306b44b04913835a258448984591e5a1a244b3c4950dc5244e0d6896108b2244a4b0cdc908f5254e4a9838c92bf0cd41c6495592aa11ea497c6ff0e061922489c913122b25cc6e4847e922725f44ca8d030b3a2612488ccf31e59240e1d08d0e835b165c0d648e79e7a231a470c70d12912346316862708162de2464c3911e1122fe3858c4090ff134c43f48ad865a0f32454c6651525229e0f783c0914b3f0437548a18462189a2c7c58f0e0d21ae22c886a90ff0f0418086ea90d717f443586e290f308dc61d487598b60d42433c11510da23fc458840111ee219c294486d880214a42ad86e309de24a2432c353069e1bdc37885270c321c8242ec115169215744fc48438abe35f228dc32f201906b62cc88bf108606b444541ed8e221d1a0d6c1ad0a3622fc42189e31aaa11640f68a4b1206217452241ed88b2277c79686890e9a0e440f683ba908706b428d85991f7a210c4328875115221b446888c9080608dc6cd487588b216644488879111121962cc845910ea21fc43c887a9087146c0d6884312c206b428d88431ac2116443288a110f23cb434487470e22275a450c9cf125e23d2432c1151141210e22c87831f7a11644218fbd10ca21e44c689930bfe1c443a3886b8d1219b2432c96b12c61c4469587469087210c4978965168a258a421c8e3168a239228dc5990a36222c45f81ad0a36210c48a8a6100f6116454f83ff091d210e45f851b035a116442188a510d6116445888a713be08dc7968689115a01ec2468865058922b66b08a5f14ca34946e48fca914f358422c8911122e244c79687130d121b8c4738648914b23844af897110bb01ec796868910b9210e421886b0e1623bc4e4807b091e21de39184490e4121ae5338919154a01ec11b8f2d091a0b14344886589a60c04373484392be25c441fc5fd1f19146e2cc8d61035a20fc421851b115221b443288bf1191219611b840310ca235c30f86f30bf6148c46888678ab20872432c6210cae187c46886f31ab2148a28dc8bf035a166441f88431ac21164432851b08b2219c4ac889090cf358422c88ab114a22b46e48f2d116211e434488a707de349228dc45910ce21ac28d887690cb1664432896712b2233c4588e011ab2231a4b3c8a5046e))) (q (q (ReplayFast.packedGroup 6 0x3f1e0a281709f8302cc05a86cc9f7f131427c4fb3898613e2642c05919093d9e7ab835f067e00a2529ca5314a92aee7b3855f15753e8651583fd14493e761fe8ab89ef304a41b04a919522279a7b9c55d135129262af8a489ecf2ae42ad8af09ea31c3c5094f3d872a26d2798ca2b145e289428f8a309e1f0e541bb4f0993ea275c4f3851f140107fe07f81010e0d07de0ff81f69dff067c0dd4ef1866e26aa773c60517c5294e5238a530a3e293a041c21901053b7626e8edc92d313744b44edd87fa156c72f4ed7810e0b426a5c7410e0d32c62cc85a50546181434286810996352c23b439d873a32c2769c36d191d3a9638d864a9c9b1c2c50f49998cae19844cc4e178b3e044a6ebc1490aa534ae05980b107651efe27687be977f19645864b918e661c7a5a8c36316c52bfe58a835895371a2480049978b7a3ef24acc3a105152436695900091f30ea40c6838891df0e9c359874889d30e9c4cb838683d713c427480c28227044c57f81eb13f1220e2ff866e83d7168c0f58bbf02262bfc45f8aa50aba0d2e5b58a0c8227220c4fe85a3022623bc44188f306962772089c88302260cf44a248ef92b207ac5a888838b46375a432cef507a5209e21486488227168c089460f8e361c1c24dc60d0935044e413811313f90d2e11b8e4c8227209c48681eb12b2166408988830e1617f430789eb0a0a1be41a588648c1f209c4ee42638c1e098a441ca9b110624aa089c1eb12b224340898827977e2e442ae890d11f2209c2d68e170b4623ba70bc70b046e1cec1c88389069a05f47874b91977e2dac413490d8b4624346a18dcd151924363398bbe91f32efc6a188270b32168c47c8b91121923e647c855d13b5209e2d1882696fb16a45be4bbf8b46256258ac241049e00a2413c95903d639e44f446738cca1c921bec3b305fe0bec326430986d62d8a0f5c37d15fe27e40f583a1162907ae1be8aff11ea256457f837d13be2efc4df8a070aba1cc44a3882710521c8c74887250dda1c3450281eb07223b34181c667141107ae1dd83bd1aa20c2418182b703d619bc70b8672977f2bfc503855d15fe0cf42cc89ed0a0a1494087835f1dd205f457d85a5139d25661be8aff1b9a282a1becdd711e6375c6aa837d12b227f44a28883846e2efc4418e909baf16641be8d5512b2375c46f88f10aba3a4459786190e49375e1be89590aba35542cc88f90aba375a47cc8f9128525666e688fd1b9a0df44ac8dcd0b3227d274cc6ab1f7a1b9463586e292b328644ac85a513ad3a1639186ed0c3939e63328d9a9ceb1a247004e6f8b9a1d1a4a0cdf10db60adc700437d95fe39bc6aa89e3128219941be4e6f9b9a279a72dc2890d1219ba726cd5d0a420d4a393c2371645159638a85650e4d256622f89588aef1bbc2bb4e4989c2178a705c68d1c0317f43374de780c640426f2c45f1e59378632c8c8a9bbb156c6ebc401165d374e1b4902c9b93100c7cc4da38aa2154c26685d0986b0ff472f8e5b090a30d257fc59915fd366e2ae87249b0f02fc27c4d7d85f2136a6b5c25106ce3b226acc7170e91355619e8d429a8b144c5dd4d4386ce31ea6a0c36518f53456264847a99e709443144aff9b9a2bfa672c3690e51326637f872898d30e346348388990f0c2c36d4b4984622d2262ec3351b3d22864508e8898b7132423c4c01851219ba5bec6890e8d2676643899c84c7098c3274b798aee16a43a54b5196d6280a5a5c36b02f52cfe38c898695ff169457f4b1586d600ea57fcb3f15fe2c545a5855d07fa2b6a5a5c9cb0aba2cbc1f98f0d1ede274259fc5a313ba279c4e489db0ac22cfa5a4c3f30c592cfe4f1845f09ba3c3424589e107e63dba58ac9f50a3e275a57fca010abe27347b889ea95f7141474a4aeb8032009c208484988be212256dc7230dde148a56cc45f09152b4e2af8b2e9593094c3164ac3880a18aa54ac56115292afe38689e09577158454d4a918ab62802524c56114912a364b789890ab625da4b7c5610abe25ba545c55f13b92a167408d650bb23a12540ca1b070d1cce385873294bb01dc2484a518bfe1a2c3374a4d879e09d41e84a4b8aca3efa522ca1b071128ee2858bba946b28d472485db1a8928d62eb85d51a8128a66a18e470bb2393250dc343068a00a24d0cc87130d267e1d083ce933b0e8477b838b132f0be43a4498f870e215c383498787421d2a4bfc3e108f125ee1a186090e0d25c622f8b3e92c3199c392495f96aa15da4aac20507a122c622f88b092a7367c31549398dea0d32492c68d0cda1bb439c49238616138c33386de924301ec6a948a78616229a48ec30b0db924566d187929227180c314491189c22d2a483c2bd06a5240e333866515f5239e58a890291b31c2c50d48c18b5a1cea45dc4dd195d22de25f8b508813102431245018e361402454c5610e492256138864c8123011c06f809090ef0e34773838890d713742ee47ab87160a2433940bb8f5625842d080ba8fe7113c224843d1ca91eee38183868f57165405d47998c12090c31347838e161c3454046518c12091431345ab8e361c1a0d6c04f0825044e5b58e91046e24aa05dc0bb13c606b448a8113017611644b386891e5a277a089c1ad12aa06b423d80c10226345405f847d07663b840138651055a0e1c37f88c08227044c4898113035a25521bec9df146a) (ReplayFast.packedGroup 6 0x1cda62ad0590e952fde5ea8c5f034a31525f4cbf703462fa266cc1a719b1439617f86c8a1c70cdc1a850e183ca0ed286fc22d05554376264876ea1b715c40cc4fd7845a3bba186cfd7061932760e18c9ca1b302c405f84fa92ff12fc4bf50d5802e435264cc0510052101c64c4f2385be3c8a661c217056e330a86bcbcd178e410c5e550d5804a104a801c027004a0d1c7e74ea18382400c09d4a3583c63a82514ca351451434e00590d180221ed2839c20d0b7a41cc2fb50cf82620d82866c2fd01713266028825a86d30da41288c9906b1430e1b390c2a197099406150c99fb600a408f835aa18f09447a250c58c1a10a43274e858cc23a12861c2510f323ab4313835d07ca013c08f8028a1831c643a385c7217f132423b50bd8e0a1bfc2a841878b5e061c7a087e8a1770a2464645838b061a9c33f50b9865a3d1437586e50c4e131430286cd05fa42de1b5827e9a4f14542a9480987160f440e9905e86db20241b68d26846b08d47be50958bfa425430e50b5864e0f42859c05120cd291602f8a45020600a2153c2a70536044a3acc3d9007a1d6280ac0e700ba079480a50b185ea030a117c2af055608bc33f50af81ce17a47d950ad8c0a1a02855c6a50dc942a627085e0a14f1a9434050a58c161f6a851c2310501428622c867ea13f19ec23c509d886a398284dc3c7050942661b58178a12f14442e38556a12b3804849c23105120b3a836c6a517c9409e19386e49e931f6c15187ba8f1307243c44b0b8cf62c2a147c28f1e9136ae02b902695371ecc3b2903b000a407a4f8c0711e6d13be27786a308f1274e0218f04920f241c1e04315864a0c540614711849a3d12278c71109e21314800482b8e2e1b043a444f18e2213c46d589d3143241b4415872493a70dc454d44f195361c4427889d30b26166c4f889e30a0a0ff4291855f06e22862839c28b20020e941d184c5018603b41e94a9b8ade28642b58a9b10563894836c55f0b36278a415c82b0cbe283c74cce991d992a6e2b78a19142e199c50b871109a6270e54d86d88e23270c800456f8e2215bc3955061809e10424e1c28b13861d142b585f6a0bf03ac7c944e98e920be4274838b0212066241cc20f20b11ac63588838938708340f389c320be0a2a6c1c2f31b0541661d283a3018540de2db8a978abe158454b5035816602d43644fa1817a02fc3644f638d022154329402180423cc612883671fc500862d28020900b118c40246ad88561ab40b34f098dfa1bfc0864ac988162b2277fc31b0d521b9a010c021049a0c8c316862705aa1c0c37d804b0b46135206dc0db0129398e30384070c490a4606582909b1318b431386070821247e2068ac88043168c6c4906d00423dbc48f859f1f4126267a08760923f0084316832d046236248368f6f0b3e2a442cc89891ec61ccc48f4ad78c861c1a010c59f0041262656b8e9112a1140625f84f8804336242cc8eed07c600848398fbf1f4202bc7a2825304860d1c28040219b12398c2cc8eed07c63bfc20880270c0e25cc1a3862713121354118870915223cc47768411004e0d1c01085011e113d8e7848f318e463cc2784cb6b123d3bfe1978f63063636242cc80190036094c02282ab1e8a4164133909505063c247f686cd017e3bfc0b690929e13362431386fb07c61b8c8308cd102da1532731c32d1f7e02cc0588205076a0f426c4c5a30b3e044c302862704a6189462786851cc63d946c486ea9cc7167c0898605189e1a145f282f90d4e18943138253206e0f8c2cf81130d0a104401081f71cc6086c7848fbf00da0a12784c599065e09dc7fe818d0376043c78485591f3b051c0bc4f099e123f547ce4e638b32167c81a841107be09d47df80b11a56174484b81bb071205347315097870a1354384909715761c8c56b50979e122a465458a909e132dac7845035865a3efc10283089f3b2aec7ce9034a12b3ecc37184d10d99424e0a98554a12335d415980b301820be4847c4f90dcd422e29f809aa113182431350878052063c522504b8a260fc2752c2d305aa0c5c1594d198d461a02529c71b1a3128be42a8ea493134104407491f94a628bc8258989072a247a841c1e5071142061ca8378a0ff0bb41798680a0db41b4407507d85da0aaa839d073101d2b5e7ce8ad69b0f02c46c34fa19f7e3f043724a2f94563e845978a2ea0f301443124eff802e049c77f4ad795722cbc56b4e519a8e392c2ec8e50a0e741048399056a0eb0cf41ad50738d4e160c5f2506d8c0a313c820506b83ba067a834c28d1f3d419e1f08028944f15842af8a269e632ae47988af0a0c316942cc86270c5a1b8c37286071dda03b427c8411017e013c77f50598c0a1a0434286a720af25cc23b4f9d9f3a2a22798ca890a3e2b5a48fc91f0b5a3cc439d86f10e1e371c584505389d61ba248fc909123e147c48b498993123df4518505187da11da825c9831efa28ba545c56115153d467a8873aa093078c0b9504785fe1b32822c4cd08594036806893ca08318145f2868504423f8281fc1b91fda1b9a81ec14502e540e62c1847aa06f1a8c5f24fbf8dd63efc3724f3d9e7a271a81ac529157140be1ef8fdaa0230cdc6e3500d962e0a345214ffb8872114c5c04fe38c4e1c0c1ac4fe18d0a1aa41554123824600a27edc33f068200a27eac7330e453f2e494855b122d)) (q (ReplayFast.packedGroup 6 0x2f54175c53917b90b9617581d705ca2f127c1cfb916350bae7dc82eb00e22f0c0e9917f17890bae58d8bd105d645fc5e281d303b22f0c5ee84bd234600c45e382691f0603445e651a383b22f7425e82eb00ae06f479080d1230f41945e6517fa0ee2f7a172cfb903ca2f7425e81dd17862c6c06782e513e141de83290768f831f045e15077a0ee2f845e6830d96362f441dc82dd019e45cc5e3830d056e2f2c3b9917d88822f5283bcb1b019e2f448328bcd0da62cac3e391731f023f445e3506584de2f3a7e6c6d306213e0e03881bd18df41947e642e5817e02c405b8b1b013e0b9417582df17962f445e68f8303c207745e28bc119f209a45988bc68d2f015417486330f6a1fc40028c6e8d23018c0618d0905ae0bec1788bcb17922f3410c8697203e03443db87d308a61a445ec866b22fe2f5a832c0310a8940de0748c669f7309cc5e74f5b88922f6a08cc119027d341e04d842c8d3f113421683df17a51a5e31b863317aa41dc5f040d997c21b5425880d90c5e0b5c06086971782015c0e68ef917920bd431f8bcb1b861fac34d869f0cd61cd45eb8bdd0afe341a77cc1cd00ae3b647af8f7f1f0a466a76cc00700123d6a3fbc6d501b20b5c17d82f717922f2c8be8bc7175e3b648c3469788521fda2dbc2d705de2f2410c9065203d08765f084bb097a12dc5ea8bdd17ae14e45ed91110a72358477085a10b6e171c10e8abb0d2e40dc574855b1561016e039864517aa016c5ef80c5016a02c40598ef91636039c071900b17b22f145e684ad0dae0b6415b8f25038a2f748c1843717b53be632288628f730b6415b830d0f723ee2431cbd50b1711045ef44ab80c612aa2a2cbcf04d62f1a255c3830b1613340f28d0909562f5c2c688630a8a067c33e8ef8895713340f28d090956468629c8bda997319a415944ab818a015c25580750ef21e8c2ed81f5076e32e2809c5b12026467e3198bdea027404c8ced17b178d466e006901ea0170174805519982a62f3a7ffc2db05c22f347ff8bca99bf3f3c66f51838382460a8cbc53d17b546560ac8bdaa32718dc5ef5191a31634ca80ac4b9202a2f720b4c169179d463e5e6827b84f62f3a8c6c43917bd462e21d8437163605ac5ed5189899619ec2c3847aa30f0adc1874bed80e62fb28c2cbcb19722f0a8c1c53d178145f621d917c92ff124c4bf5015895a40545ec42af8da618cc16d918100e601c40048bcb17863b6c80f838305ee0ad43db82af0fa619a434d518185b601643da877b1e4a084c10c87eb056a2f2c34d8cb51dde19a41bf8876a2ff131c03186d30c660b6c6848bcb04322ebc76d87b7056e1f4c5e3869b0cd235842498bd3089a45f658d917b84f22f3a8bccbc122ef151c5ee4f339e662f028bac15b179d45ce1358bcea2e314f48b7cbdb22db10f45ef516b887e2f6a0adc15b02a62f120adc1c517ba055c0ad854716362f6c21f8bd4a2d3007c5ea47f785d612c421685470a8218bc5ee8bdb0e6a074434f85b30f521fda1ebc63907ae12ec2115009a012155a8b3c0c30d62107c26186e8a2cb45945ce843b1cbd45962178435176d444e285911298a30c8c4cc4be997d231424e0c9bf072a26b24d7c9c1072a26ba8b1c53f0a6e1c1a8b0c5430a8a08a28a6c0b9050d3cf679e8a209ee73cf4524ca49072a3dcc8a641f1819e07c2527ca4f114604544ae515f8a961c1a644d15f1912121c5ec515f8912120c5eb515d8b82107a8adc04f026d050e0a1810ca2b30e340ee8386a2af07ec2fb515583be16040cd515381c2128c7d951518e0619e41d8514f8e0e0dfc342514d872a26aa0cbc109032d10860d2842098f310ec63c514b888a39c286ecc4f081d126624c857f21b945262ff8dea9b2f157c6cb51478a1616aa7f1c2511fc545167a28267050114c6220853097ef17bc37544e589ca2fda8a1c2790c4d32063018c8080cf1bfc03350ff8e2e182c87f472d8e2a1cb28a0c027004a0d1a89fc2491ef144f609081450ace05da89dc2c905e20e340ee80c2a273181401282a3068a1f6c20d838d0996065423b51378546014c89ac2d32267037c049499984920b3a19dc5c720f5044619d8111069d26468998976931b26644c6865b132144ce201896a894312847fc513184ce09f2897c7330e4144b61068308a257173420f5129918a045454c51279546156c56f51258abe1584549512395462ad432a8aaaa2431acc372511f84623df288ec65b0cc22a7288dcaa10cae2aa25b4cb69071144666c186e2a22f1abc82f511588561552791c0d91e45444e7f68556a223182c340510f86c622b24d0c1d903a62682886c60b22171ad43404a6d851229b2884c08705a9441e22c86d0a12b0c0484a510587420f32881c22d05593afe3448ebea20308dc7c350ff8d6a192279ac0191e6943f611b8f7c9d33005474c50fb87e612426c1c4d11b0543e638c85cf0e95420e0ef9082a1ef1c5c35a864aa1eb144482850f386720d3a186c30d1fa13bee33088c683db07b46358efa81b7164c2cf8198807f00fc06d50f18092315a2aec55d165d43ae346866e8b1f163c1c650e585460e2c1c38703021210743424d1989a2439266cc60b1a312fa68758cd917d143be35186d0a1db0be482f50eb83522fa2130c2e704c1098e38d8263218a00a2874c67b0559439e04086c709a21d2a62fc5ad0aee) (q (ReplayFast.packedGroup 6 0x12aa31ec6c70d9619dc39f87068c7712e45ea85d9815a3fb22c5c01d000a031406980c3098a2f6229ec1031786027c5e4801d000a2f8429e80c501a6030c5ec84c1098612fc5ea8bdd17ae15cc2c545b18cd212ac5e5458b9b661f64592453d97c2040c5e181c9013e2f2402c807100b614f426b87791ebe1ea43eb858b17aa18e42d7d0d10845162e0818bc3039200942a3854117ba2f6c39a85b303722f6229ec71b0c5e2f840818bc303920e4404f8bc9020e041402d80230e0e182c2558bcb17da135e0828103097a12ec5ee8ee317a912ae1c482b2813f041c082802304ce027c5ea82e98c7e191c38342e188d207561b98cb8813f3ee42c58b1a80b70b5c00e800500b607545f08023013e099c35b80c317be0b845ea843917b2039c173c44116350b8604f82e103aa2f82170c023163d07560ea809e858f0074073901880b7027c02d8be103ab0b7c8c3405b80b6133c055cbd5098a05ba02dc09f05ae00740118005018602ac1598bcb05b22f340ea805b0a89075619786c681570b5c00e809f004a005c0118a1b0a2a099c053c63d15ad027e04f82d701e2009400b801d004600145e482e905ce0b6c1708be117a22f345e5839917b212ac061900b1636135c1b98a1b07062f0c05382ad058e21345e38ccf0d8e2f74055851908fe2f5c7e88989166d02ae05681d4814f2f241708bcb05ce2f4426b8383004a007400b8a1b05d22f840118679014e2f7428a8d1b0a920432053cbc905c22f2c1748be10cf62f5c1738bd109ae0e0c5e1837305b62f34255801d16662f141cc8bd90156029c07885d90ae62cdc5a9879a89af2f2416d8bcd000a0b5c25582e717a2007406182e11796008c7778325075512ae5e482e917c2133c5ea801d02de0e661748be1000a13147ff427b8e8219e438342618e8e1bec33f4227899607d633b8dac83ab10ec5ea40d782d22f14267800f0c5e10b41ef80d6801f0b6c06a81c1042a407c3d98f2f0f5214e45ee84af1fbe17645f6807517962f5c33d8ee10ae216ba005cbc9042a2f5400f87b30f6e3cbc76587dd09760ba431c805902d22f14211800b001e07545ee80a317b2034c21b877b23062f6a0eac11b178205648b7417f85e63e4a051d18f17be01a45ea817f17c218c425d805d0986039c00280c305ae028c5ed90af02d22f148c180d508662f4c249853d17ae2f041ed8dab084505fe02e84c301ce001406180a317b605a45e2918300d22f5417e82f917922f2c31b8baf0a7a05fa051c06922da2f52034cbdf00d20f7c5e985391eb501a6266805d000a411429c8bdb00d22f245ef844f17b2039c865406980d2028c5ec84cd02d22f1400281d505ae0b6c8058bcc83ab411431785471782070409f8bd101a62fb44f88bcb09562f0a034c0a317b205a45e28547178207042a190450c5e017400284b117c202b409f8bd118321d1417f83b500d2286a09fc5b104c1028e0b48bc5099a151c5e081c1208a18bc02e800501ce028c5f080c3027e0be43c68bcb037b3cbc5d740a382d22f145e081c1202500160de8227179200145ec80d307322c6c0b48bc501462f740f181e503be2f045e88bc319f20b9c0388f7f09ae09ea06bcbd3088a2f7a051c00517b20e6458d8169178a176425780d3044e2f2402c81bd01462f040f081db17a22f0c17380710ef21e8c06b81f4814700145ec84af07322c6c0b48bc501a607545ea8227179218ec0ee8bd105ce028c3178c6517ae01d463e463b87322c6c1138bc90c760b6c8c7463b978600145ec84af01a627c21ccc00517b20b762298bde84f73a8406bc3b9231d028e1138bc9000a2f6406980a3037a0b9c3e540a3800a2f640698227179201c40518bc303b607745e08ef917a1034e06980d705b90756002816fa31a2f62002c16f179a001413d8b1a82ff16c45e0416f800a2c6c8bd830117be001458d822704fe05fc0ea816f1e8a2f6c754843d17a90756022816f17b610f45ea83df0ff505fe113830104fe001458d8bdf17a611240b78bda81433b2c09e400597be089c5e480a1019e2f140ea81d303ae2f045e18bd10f8205fc3c68ecb000a3cbc3b291a70c5e098205bc6e109fd02868be839917ae01d41138bc9183e2f7405081bd016e1a5c5f0845517b63e042268fd120762f4c5e3802b000a0f7c754871b0a6e18bc31d87070f6a407450d82e1179a35d45e54f8180ea089c5e4875f1f023d345a091a517a10e661cc8f83889a2f4a277c22d05650e6663284931b0e35842cd860b21b9028605f80b101420e645f08c1f17ba12e425a8bd517ae0f9c2268c6517a6124c6c384ef09f5307e1138bc9037a078c0f28bc1183e2f421ccc0a10156089c5e481bd097a2f740f18f3285cb0acc23f83730731089e8c3822701a3035406882dd978a05a458d42279f0606f405e8bcf04e609ac58d8bdf178e015417291a30ece2f743ae91a917a20b746d48bd720ee2f040ea8bc507721e747d88fcd17960ad45f0822721d141de5e7827323522f7c8d18bdd1f063d3483b8bc503a633e408d51a99f063d348d24f838ebe0b947c14fcd85be3f32172cbdf230e02f40688fd108aa11045e38bdb17aa02e43228be10a820b945e051a7a076034c226844117b22f4c7548bd48f8307540e987c0a34b07840ee87c18f822f028d1c1e503b241dc5e247d98f521f628bfc4bb097a) (ReplayFast.packedGroup 6 0x3cfa00fc08300222f8417e8bc905f22f2c10c805b003e464c80f401f810600445f082fd179201640818bc305fe2f4417c8bcb06ea08641798bcd01a202b4060807100b603c401287af1f0a3db47a08f5f0532062c2598669003d00460418011179a0bb41778bcb1792027c3d7816f0c5e2eba0b7c09f0f5e020c0088bcd05de2f241768bcb043245a40418011179a0bbc5e4810317860bc45e882ed17960dd4082838f0d123b8c3c98bdd17be1cd43198a3e813f040c5e1808300222f341788bd105da2f2c1ba82ef1792086405680c100b603c40128f6d1e820a640c586690cd6007e2b8847f17ad004600f8bd500222f2404180c1004a0994216401f80222f2400f8b1b00aa040c5e1808305f62f4406880ad00e2016c25d877b0eba027c1dc91991789027e0688fcd17bd007e0818bc3010600445e482fb17a20bd45e5837517a205a45e283b901a2330c1368bc6802303440568103178601c404f8bdd097a004458d919f01a22dd48ce4011815a01640818bc300e2016c7af87d70ef63cbc0aa8bd50c72004400f415597be150422a8bda813f135c02c80d1015a020c0818bc300e2016c3bd875d1e5e05545e8809f163605a45e28b2b0da62f7a0aac2f71796086400f8646815b040c5e181cb037e2f745e281691636027e2a38bd5087e465a041c103178607545ea8083039645da041c01d000a0554061816f178a34cc0568be1206e2f3436a84b1018a020c5e8809f1792040c5e1807105c246020b7c0ad17c2135c0818bc3037e0b840b78bd7015a2f8400e800502aa030c062809f17920164038805b01e2009401187790ef63d2c3f581f517da1a845e5866905c90b860568be1013e467c5e441f582062f0c0df809f179202b45f08731233e027c5e4805902062f0c038805b003a00140aa80c3018a1de47a581d517aa05bc5eb808317a2041c08280f1004a2fb45e583b506e6062c2b8847f0cfa457a0eac0ad17c2007400281550186031404f8bc902062f0c038805b0c7212ec8c88bc5037e1e442d740118022108a0b7c0ad17c2007400281550186031404f8bc900b2040c5e1807100b603c401184b702de1cc40fa8bd50c7246445e281bf0ef21dec8b88bed1e961fac5ee8bcb166e075435041f582de1cc40568be1096e007400281550186031404f8bc900b2040c5e18071020a016c7718bdd03960b820b7c0ad17c212dc00e800502aa030c062808317a2027c5e4805902062f0c038810500b603c41d88bd51dc60ed45ee837303963cfc59b40ad800a020c5e88103020e04140fa83db015a454438340ad83ea055405686cb0d9e00140818105020e020c5e883db02de2f5c00e80c3018a2f0c02d80f1076a0ecc1b983b71dea2f3418887c51e822cdc2a48bdc815b00140818105020e020c5e883db02de2f5c0fa80ad07622f520b7c6770cf605bc38343db83ea05540418bd1020e04140129047015a2f541d88dad17ad0ec600e800502aa030c062808317a2027c5e481031786016c07884b3076245c45ee43b180b201c40e587791e960ed41b98b3683eb00740028155018603140418bd1013e2f2402c8103178601c4083810500b6009439887410e8a1c1c5ee81cb03ea2f5c25a82e18ae61de43d485b482df1d041d84155813e2f240aa82e1179608642548103178601c402d816f17aa13342678bdd17c2072c8cf87b482df05bc0aa82e1179612a405a808317a2027c5e481031786016c260814109862f545f08bdd0c72072c5f64155813e034c2c58bd909822f541ed8b1b019e2f140aa916a87b72f840b48bc501aa2f340698bd9098209dc0058bc685c345d417084c7097e2f545ec843b086e465458d42e182062f0c038805b0952027c5e480590ef23d2c3be87e305c203c40118bd707b60acc1b98b3717ba13348b88bd487b72f5c5f084a900e2016c02c877d0fc61dec3f5866917ca119c2b98bdd099a130c5ea8bd90c720f6c34d84df08c9119e2548025002e11a423383d90902104c5e942e1895203c401184cf09a2132c5ea8bdd17ae15cc59b83db05c1020e04f8bc900b2040c5e18071020a016c07880230722072429e858b0bb23d2c04184a9099e1344265877d17aa2f745eb87e30ae62cdc1ed83750b6211a2041c5d91e9614f42c5810317860e4404f8bc9020e041401180830c5e02b45ea84f309562f2a279c1c900b603c4012821906ea2fb45d7818b09661ebc2b88bd71eda11fc3348298895712ac33c85aa8107009429e863b0b16040c5e1809f17920414083801d000a030c27985d90fa20e44011808309561b345e587310f11020e02c86690a921c1c33c80828c7714f42c58103178601c402d81c9013e2f2402c8025020a041c00e8005018613cc3be87e30bb23d2c1c880f100462f7431d8bd70ae62cdc1ba8bcb095619e4334870708d20f6c2a58bd48c772f0c6d680590cd219ec041c083179513ce2798bdd097212d45ea8bd7044f089c8af44f38a8e2f542568bd909e612cc5eb44f38c7a13cc7e985490e0d176629e858b02062f0c0e4809f179201640388107020a016c01287790c762f742ec84ad0c8f151c5ea45d9804a0414083853d02062f0c0e4807100b6027c5e480590b161de400e80050952030c31d8bdd0f921ecc1c8802317b234cc80b8bc5179a0ee418886cf0bb22f542598bd70c7a18bc5d78bcb0cf6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ebc5e88f8500162c6c22a8bdb0a7245fc5a08bdc8147027c0058b1b000a3fd4215917c813f002c58d800f22fa002c34f8b1a801f002c58d8005018211045ea8801001d02760058b1b000a007c007c45317b1002e8c7917b013a2f8402e800f17b2039c002800b0982030c5e3809f17be1b4c16b80d102d22f143198215203e3b6c7c282b70f8e2f2c59582f717a1027602e800f17b2039c002800b0982030c068830102d22f1417e82f905fe2f245e58bd1077245ec5e390d7051e330a005c00f17b2039c0b48bc500ba00145ea809d00162f8426280c305fa0be417f8bc917962f445d78f850f8e1e748ce400ba2f62f1c7dc800a813b039c5ef805d000a18dc3188bc917c20bf47c9400f813e2f7c0078bc108722f542a0809c801f2f7c007843917a9003e0b48bc503820b6c02c8bdf0dae034400780a317b602943bd875d16562f445e782af04f22f8406b8bc6814b12bc17540a3889e2f7a007cbdf001e02762278bda801f01d45eb84c707ce01c45e18073179602940b48bc505b6034402e80110a72319476785370c5e274c77c8bc717a2003c081406997820734799405b8c0a18aa016cb1b019e2f148cc8bc101a22f341778bc905e22f441798be10c66027409f401f81da05fa00ec015000a00741799016803b2f1458d8bcd0ffe2f2400e830d17bd00765e28b1b0ffe2f2400e8745005a007c14b8bd709662f54322916104cd007e0028745003a33e45e1801f06e60ed2016c139095200142f481eb0f9e0fec322864317aa12cc5eb90f50aa5007e05487850ae200b409e401d85fa1ffc5e44011800a00740128011178201a45ea801f17860424085805b095212ec25c84b3095a2f845ee8bd717b2163423f84770cee1c1c39f8ea3052e2f140f582fd05e62f245e680a30ffe2c6a02dc01f178600445e0805b01e2007400280ad17ba046c0558be10316134406180d317b234cc8148bc503e62f32069c11b015a2f740698119179201a45ea80111782016c09d8bc50382075209dc06923162f52055c06917aa04645e48639015a2f7408d80d300222f0402d801d015607045e281690ec62c6c21d8bd8823704645e4806917aa00445e0805b023604ec0fa8be10c723be45e882f105ee2f345e587f7175e2f643db87dd1b660f5c5eb8e9d17a504ee08c8bc900d22f540088bc101e202740688bcd05e60bb409d8be117961e3431c81bc83eb00445e0805b01e20bfc17c8bd117960734803411b815a2f7400f8bc300222f0402d80f10b1a2f5c03a811b03ea2f8417f8bd1039a3dfa0fac11b003e2f0c0568bdd0b1a2f5c2b88119179201a45ea80111782016c31c8ef91b762f4433582f71795046e0568bdd00222f04078809d01a22f3417982ed02762f845e587870fc2007c5e1806917aa15c42c68b2917ad046608d82ef179a03440088bc105f62f440e682f5179601cc08c411b83ea02b45ee80d300222f0400e800517b21d8c2618bc5018607040738b1b015a2f7400f8bc300d22f540088bc100b603c47bf8075086a2f5c5e9858d1d39034e00e8005018a034c06184c317b1040e7da8796815b02b40818bc8815b0b745e6806917aa0b845f08639015a09cc16340ad80222f0407882ed179602b408d42e185ba2f340088bc1039e016c07882f30b163dfc0c5c01f17860094011807300ea2f2c0c58bd685bb0344163c0111782073c0348bd500b607568c980aa8317132c33d82b3032a11fa055c79121a6108a00fc01f058e2f840088bc100e201a45ea805b003a0014179858b0156030c0768bd9095a3cda055c2c717c201a4055401f979a007c0818bc900d22f540088bc1003a001416e8bd103aa12a425690150316030a0eacbcd01a2075216ec01f01a2040c5e4801117823a4c0348bd500222f0400e8005095212b40618bd901ce062e6998b1b0ffe2f1200fc0d1058e2f840818bc9002205f47848bc1038e01a45ea805b01e2009400280c105fe0be45e88bcb06ea007c0ea818b097212cc256857117ba2f5c5ec847f0d7a3e4428a8f88858f0b745e680d1058d0b7616e806917aa040c5e4863900222f0417685b717950b760348bd502062f2431c8273058f01a45ea84bb00222f040e3805b00e2040c5e486390f9509ce0348bd500222f04078801d000a031406980c317b2130c25f8bdd0eae2f5a113c2ef04cd07d6034918d17a9040e0818bde83ab00445e08071038e0466078805b1efd040e0348bd5179e09cc173409f9f722f22034c0111782016c07880690952133426384c117ba2f5c5ec81cf00ea034c7bf406980222f0402d8025000a10b4317806917b2027c58d8169058e2f140e0826502322f2204fc09f179a009428a842d00222f0407881030a722f740e7813b1d96034431780111782016c54d8bc905d219140848be1178612f44f8410397b611545ef406982062f7429c8bdb00d2114458d416f97ba14e4083c45117b5040e0698025085a18bc28a80111782016c07881cf095e3dfc0388ed917862f2408482e8813f00445e080f1004a027c17782f105da2f245e88bcb085a18bc14a80ad8f162eba04fc0051002402c5ec82dd1635020e8328bc8803f1e547c2821904b9004602d80f1004a040c0828107178601c404180ad00222f8417982ff05f20bf45e68bd117962f24068837500b2007c5ea854717ba089c5eb8b37096a) (ReplayFast.packedGroup 6 0x24a00ec255003a027a08ccfdb0e0d041e35284da82071a1416984cb1a2d03c63a880d701b3199432f8af481af1d4458086170ea22efa069c02705560ac417c81b681a30d9c7bc40cf90b618a2062c2a305a502be27086d8815b1a943a440ab86364482054c3270dd5028e354879e81433f6c1af409f8c521c0c1af408393d6015604180552001020e38589f680d3183441340558e1627dc03480830d5601544f5859d0b361a2436c84df14b602762af872481071c344f740698e1a199c02a86ab13dd01567e48abc806724ec49484e1121100c62648d7e805b45942238ba4805703b475c401d880e10342998f668023197436c400f9fde06ea006c6650c41002e1518684801311c4342400785fe33a2002c2f30dc20cca001c497012d00060008bc920ca002c58d8bcd0006218a000c001001e02bc1cc80a28007000416c8bcb05be2f8416d87731791000600780010006007469940038002002c015800f01de001c5eb8bc500222f540548bc1163600145e480030ebe3d347a18c650c5e466c09e400781522f0400584b7096a0032001cbc5000a2f240548bc100162c6c015800f01de00040088bd5018a40ec004800317a63aa431780a1153500162a2800b163600ac5e6800f018a02cc0028fd10ebe1d9c7c5875d005a2f2c3ce800717a100b63b3875d0ebe1fbc0158bcd000200445ea800f018a086c3b9862f17c22f7c3698fcd061e2cac1db82b517a234ac1b787310cd21a62015c001001e03b45ec801d80222f540058b1b095e05ba008c0a91782003c00584ad097612e45ec8d33001b2f8400e8bdc800300b40004007842e1ee2000c00700022f24006800f018a002c6378b1a801b0044002807300ea01c45e58bd717860e0c2c3819e8003001c0548bc1001e03140058b1b00aa00ac1db80010ebe1d9401887a3178a07040f887f100e206ba000c00f018a002c58d903b005a00040064031878a2f3a015c00700560034016c00f01522f040e08bc51a66073c5ee800b1636462c22891a117a900360068bcd01522f040058c85163500360038bcf07860034015c07300e24612006c0a91782003c0748bc5038203140058b1b00aa2e22003c00f018a002c58d805501522f045e881cd000e3d7c7c28f5300562f2412e800d052900ae0548bc117a207340058b1b00aa003c06280070fe21d7c0048bd3005a00ac0188bc7043e003c057800b1636004401483df10c500b60548bc117a207340058b1b00aa003c06280071e4100260058b1b006600b2003c0010012001c5e3802d0ebe3d0c12e9173179100b600780c5001640ec58d4007801e001c5e280831a65001e0058b1b000e02a45e0800f018a2cc2007c09d17aa003c03484cd005a2f72034c09f17a2003c034809d17aa018c0058b1b000a02b45e081cf17ba30640558be0815b02b45ec809d17aa002c58d8541020d027e007809d019e2f52007c0ad17b2002c58d800f088e2f4a007c09d17aa0f7c0698bcb015a2f6404e8bd500c6003c002809f085a34240618bd105f2036204fc00b1636015400780d1013e2f2416d809d17aa131c5eb84cd17ba36a43e180ad17b2133c5f086d506220edc060800501ae2f440788731076503c6007809f17920b6c068800b16360154034809d17aa131c5eb80750efa1f4c3f680ad17b2133c5f086d51e4a0ad42668bdd0182034c5e585b30d3a2f6c33485370a7e440a06bc00f013e2f2416d80d100162c6c02a8069013a2f542638bd700ea1df43f684cd17ba36a43e180ad17b2133c5f086d50e6a2cac2d98bcf178a05b45ed40d3815a2f64034809d17aa003c04f8bc905b6002c58d80d100aa0014039821917da370c3178fc50fd6111c5e983df18ca3fb42168bd717c2030433586d51e460a6434e83b7072a2d5c5e840ad80d202745ea8063001e027c5e482db00162c6c0688005098202b45ef80c305f22f2c0698bed0c5e11347548bd281a702b404e8bd500c6130400280c305fe034a056cbdf015a2f5c03a8be1013a2f542608069001e027c5e482db00162c6c06880050c661a443e580d397a2033e0e681d122f102b604e8bd518ca18bc04f809d17aa003c5f080ad17a201a45e482db00162c6c0688ef902aa2f02056c09d17aa1304034800b16360014055c69117bd01a604e8bd500c6003c04f8bc905b6002c58d80d1000a12a4054806917a234245e580ab17b202b40678be11d522f4c019903b0ebe2f7c7a18633175d02ae0558bdd001e027c5e482db01a2002c58d80a900d22f4404e8bd500c612c460c8be0819f001404e8bd500c602b4254800f013e2f2416d80d100162c6c054806917a2342410e40ad81562f74007809f17920b6c068800b163602a40348bd1013a2f540318c188157003c04f8bc905b603440058b1b015201a45e8809d17aa018c00284af097a12d45ec8be117ae0bfc7aa40a9813a2f540058155163502962c08198813f027c051c08317b1027e04f82f517960bf45f0800f01a2002c58d8bdf0da645cc5e381890cd219ac5eb897f1f05027e04f809d17a9027e0418bd900c2001480c409d97be002c173402d805a2f3a041cbdf0016114c58d402d82b6073c5e0400f979a2f7c041800f000a18cc31b8be117aa0bcc6f3400f80162c6c007806322f9003e04e8be10016001404f80a3179219340078ffd01862f2c01682f100e6)) (q (ReplayFast.packedGroup 6 0x5412340c3802a030a014c0150051143600a850c92cf1a9415184e70e8d24e600a8719092e16f4145856b11de0ea43df80c3041617da481c6111a8922b619e836718ed221e07c87da910b35842c845438a86437a431c2b31fd20bdc3a448458d4a259c130483d8c163d8a413c23703a91fde18f82490fed023e04782d28fff425436d47fb96721c823e7c5750b523ed233ac01522ba1f3c33a47d385ee08bc2c48fd689cf139c3e990a684c3005435286e32156098433f8c6b0df602b23fbcf2b050e05741e946fda1fe3ac416345898dfa41442c48bb08fe307840ad47ef8806353a3f6ce671cba15cc68047bb85461eec005404981323ce4024805a8fd741fc06f833281f3005407c47e3823e1f723f0c6b5214916e62dc87468fbb005457f47d9802a090458a86110a311f5e1d386bd0e911f4e30890be8fa31a9461b47cb8d6a3ed23e4c5c70aa10dde38b81690e8e0e4434483770dea19ba091c0150266048a3e3c365041a0f3a3e2c25505a91f0e7458b7d015d1f062b884768f73094440747b7811e0b523dac70506b51ece34586d88f3f0aa41c6405d8ace01723bbc32d01e11b163318aec8c9f41640bf44af86d63c4a254c4af17724274739405f85be394a02ec13106ca12a402e805f02ed12a6098884518e21c1429a805100c616841b28efd0682166c37f879f0d8a13dc85987031e561ebc254864f0c9208743bb827707a605442a94777a13605ea327c3cd04ee1802254c7030dfe1ecc254827704d205ec327877721cd12a637f8705079a12a42a647b381820bcc00347af8cfe1a1417c90de8f530bdc25d46c5861222b4104854d1f66306437144af8d8a12bc5d447a387e618823cfc33f18e113ae2758fea8cd7394c721866b1b7d1e764bd8d1a876707fc29583b2835f06bc82c84da834715ac8ab40018002069c0d28c62800300040d18bfe8f37198c520479592062bf43318b128f272b1c2d68ade8bb7359c2ed8e828f2301ec000478d8376044c0cf478b8e8e0ed23c4c43322951e1e7328e77085e3a023bec06f00ea2fba2c4c589099241423bdc4b10a69146638385178a32145c014458d8e0216323bbc0e9078e0cca2d8c5b1052907363bf915b0c55072600584cb0fb5071e30982a10d0107060e481c70382073466d41c98eee06fc0e48ca08eef327464d476785460b423b2c4cb213d1d7e0ee8381032d1d7652f840114e91d5e05880bf09fd001e1e683d30412001a3a8c4830cd91cfe1d083868bab39a46e2866b1cb916ce2d98ebc80b31cfc2ea8d6280af015c02c8cac8bab1754542473f8bae2a1239ac11d03751b5e0788e248dab032c82146c99baa312415c8df28d8f2c4458c86551609076e0ed81ba8d5306ec2cc906a8d43165c25941db8b32076a34fc0ed09fd0ec670f83b11c1d0b867b98aba85bf0b8416f469d80e601bc609469b854642b234ccfa311391a5e38788c08d2706740cd8ca30216009405f842d0aad1a460ef819a8cfb1c641ef84b90859191e1ef90448c87131427f463d88b20b1a31dc1d721f117a6388894886e319941b845d987e6016a2e4c4cb08ed16de12683230c5a1bac23482d4826f009400d81368b67411466e45b18d721b422d7c89b022a27a22c5c58b110908fe11f824b0051162e2c588868b573bb48ad458d821a126a2c5c395113515be1fe84dd0ab614a42f181a9092115264c2887b03de256a2a2caed16da236a29ec21b04ce0bf485645378ab62ba2279c1a3186113a64e08a0c89af1a9419d44bd872a3e5225dc6ff0e0a13ba25cc5cd1a7d12de38186ff0e0a08b47d58fe90c9512ce084819c89630484097802885d703ac17544af887231e2148c1c9052102de07680b680ab174c02a40698e3601a2256c5e722a50016076800489570d9c89f44a98e8a3462250c60b21ed06d638d90c480c30184858411b836a046a24bc7192255076e0ed8f2688d303842504467874e13a2232c2212121108e7858f5087b70e8c6be43d78cfe1a14267883c878b453414243c381ba3fe21d9c04d1e090ec621c8e248367168c20740a583be03f40d980a487330be433d87f4805b00b48b2843f086e10c45cd402d805a0e64225844317450e6672a8451173100b60168e56871f41bc70643718e3e1bb47c6436f8a0a2cbc648857486230c1c34986da861f15845d042ef8cba0bba186c38517fa286a14cd027053202a217ac3710add0bc626886c885df1a3c36c42eb898a001a016c02d1ce10ba618f8d5685cf087410d8386835704540d542e58b3a103a170c2e1161a1a5458942e18d1a1a3c58442df96222c643458b16816f131405b42dd8e36154a16dc2db0186172c62a42db8b922ec216bc07b05890b1e35a86d0855f04141a34299898a22b45b180eb000d0a56342867f05f21b2a147d1190dd509ce8a0809a84bb09f410ec2fb04cd08660ee83b283eb09a437241f38bf639120bfc17f0e9507c627086de83d71a2436a8f290e9d075649c861c83a3100429440a78c86029c1148346837b10041ff8a6283071c6c0c141afa0b243e4358418b8e2e17040c4c6bf0e8d05fe1e783cd1b061d22031c063205d05be011802715d6234420a416d809e1dda0b4c7170e95056e7b0874a82ab0a345284101820228b209fc5bb0bee13042aa413da042411c1c3413b81fa066209cc0471c35046e06e809f808e) (ReplayFast.packedGroup 6 0xe1a1cfc0bd055a0e7c43448c78dca0f345f786ea814f029c463871d140603c247bcd8715d1231e05388f713aa231c47d894893ab3144124832304360d9c13f48c7918e23dc4a4892d84a23d5c61148c791ee3cc44f789d50cbe19940538a9d118e24b453a83fd14ea15a42c98af293df029c4ea89ef14073cc447b49ef8cbe199454e88c714ea15bc5ff49d5929223dc564879918420d0456b492788be0fcc2b448f7814e197c3338a11124e168c47b80a70b6e230a47bc9270b36249c053865f112627ec50788f70b42274426e807b091a117c2ca89ee938b051460c49b398c60b3a4bcc7b705aa022c6c449498cbe19940538a04924f029c32f89270abe2782493c65f014e230c4a4865f014e27847488b4915b5230e32f86651409225e055826681bb0374168486b8bca3efa053cc9b014d0ece7e48e4c8327077c1d940a792f21c444bc80a70c0610240c98667161a064c33389ff0326230c4bc80a70c061024333886b0226225a47dc25101a1225e4e289d51b02225a461c979014e180c20481930cce280c08988fb0892113c2b08927118629ba47dc1930cce280c0898b990e2e0e844c3899d0e92077c2e383b290d7029c333819312f2180c2048b99142e23ec4ea886b13652e667268722961b11242278561124e29bc2d188c3995e230a501c979014e0dac5018251219d280e0c980a70cce168c501486b90d60a342d483769407285c47d894d112e26cc83481810b2a27ca4bcc1930cca0c0a0c9c0a70b36064a21ec43d171d064e0c9871112f1179607082d08a6314c42f28b99088a2e8a45dcffb170a11047064193814e166c5868f4504a22c3405388bb089e11542ac8f6f081a398c30184091e8a3a6438d850b0f3a16548a38225068e04146d180b11b0e3efc13b82751709050e0c9814291772c340538f6f07e6180c204871d1d3200845b589d91406226c45d88fe9937166c0534b0d814e166c4bcce990cca27e445f8a0c814f2c34053866713c904de7d083b4814f326c7a2825112f2326c7a28f6f00a21c7474c8021151616742088eed07c601a40da8137014d25e664d8f4504a2326c74c8f45161a08c44bc4b0d8abe32b209bcf45036a09ac3cc8f451ede0144301871b0ad62c94289813707be01a40da854d0aa609a413685bf04be2c343754cad99363dbc650c3f315b507a616782d10b3e07a264dcc9b0cca199c650855f0ac22a844cb8a9283132ec4257818915fd328633386651412326c33284970d563ef44cb85a90b9e146c37384d30bba27e264ec667160529e61fe8a7897a70d9c19e8ec917a641d264dcc9b0cca283264dcb6b0cca157c4ef486586ca0e7c1ce820910c90a06671828099330bcc1424c91864201b41434c8581be027a641d0ad083631f635d847698f313ac3754c718f32094c0144643a06a190a637c85b0c4925e65b58e9112f12a562af8a9498d7361c7834c6383d20b4262ac4690dcd308e3168627081a216a610c02910b6307e202862491a318b420288d09833181c2d94c13816a02fc1084bff8cca320a579cfbb15e52ff6191805297df0bac1e9422f845e1a0a283c5990a0e40c25f6c0b1016a17425f0c6a30dc52f7e258817297bb0a7c167413593a61b8a092c13502491f7e3ef85348ea71d4c0cec4f50dd503f607e819c824b049401446c18d821afc0614bdb84623a425ecc66715b92f5e1858fb697ab0d8c83a833d1dbe2f4e120824f17a3040408f860e979f144c3074bcd841e3c425e5c36b1cfd2f263059146978f1a8c61b454f8aaa153c2148c648d731adc35c80c2978b1adc7f384c70da12f0e11682b08fa71a943e980ac97830bdc273429986d60a62419c71910651f4e3e984e6977f12e42a64bb186d61f9a5d4d0e70e912e961b58ba18e2e06245c4c4af0c9d2df6189832101852dd60598eb696db1c5c35a874e96c7063418a4b578b9a030a244c31f2065121e07c86868907121c244848509063072244ce0309123082243cc231c2a121c70241898e3217340c44b53a0d643e40cf4b41a006104a58dc1e10aad263e13f900b050506be24b81ae89fb0cac58d43b389fa06641a2898e812f037c04b4015802a0eca275c01509d5193e00a864e8a33005428c4517802a145a2c6c0150b191dee00a877a800f0054003479d802a1e7211fc015047d12c600a84b087af00541eb42eb802a0baa16dc01505b505fe00a817e851f0054147430d802a0c3214cc0150531146e00a851a803b005400e40cf802a033a050c015014100c600a803082df00540b74101802a040224dc0150935183e00a860e8233005408c40a3802a028a0d7c015035d2ce600a8f549667005466f4b31802a42ca00fc015003d2cae00a91669653005489d485b802a216a592c0151a352c6e00a900e962b005462a41ed802a07b2589c0151931098e00a8262961b005488b4b01802a43b2540c01515010c5600a831495ff005482c4839802a20e257ac01520e52ba600a905e95af00548614abd802a4322358c0150d61202600a88089537005484341f7802a07da531c01520cd0e7600a839c94bf00547ed47bf802a1efa432c01510c9296e00a8b149437005450d48d1802a234251fc0151ff928b600a8d0893e30054599484d802a21323b1c0150ec5274e00a8c6a938300548144989802a405a4c2c0151de925fe00a8ec0848f))) (q (q (ReplayFast.packedGroup 6 0x219483a8ec9025a05840a48805100610943ee48038aaa337426885c50b06200c507480599a214ee7d9855488a714ec383444f87be3b3a225c601211a1126225845308aa11242278b9a88c720142318b7310a1111e6838ce3086a111c71b4d079c5a2e3421d8e28979f294c5e78028973f31947f68be48897114c5cf844b08862ee25cfcb9f08a2398220ac0250829046638d81b5093604625dbcec90769114e2298bb7088a111c5de4bb7976e11347404ce58b461694207441f88f6345420f439f867a21dc1cf813a99c72e3c2178b9291bf237c7124c879ade1a12623cc9b07c224ca59ec4f710e5213e4278b3c9267297c49947b58f6a14d260fc46f0fb913fe27f84c5036e1f725d9c39d1dde1a12447ce11111d2e765318684890f13ec2628b39090d2e2e27b80b7036d2e1e7438a87156a3b745764b3d9c1e2cf45c34b859986273a5c0c2f90555140607c868088a7399472f845317390d961b2827711520f4c1e6806d20ea07e428086e705fe1ac41da450185d630da24ac4950a0109761ac833f04b92d8624a8b6096ff14a45584b5b87be180251ec405188d276619e8518937b130434f47c5922e3e6c49844ef86c204b476482550f8a0b3c04980b309dd04de17f81368a630a1410e83cc895314c4254425d84ba0f324dbc65d0cc62812428c46310a1237e5d98b8a90e721cc46f8453088a2dfa46fcb8b088e382245dc8bb136d0e3e1c788df16b62e12427c84f170a10dc5c0484f887e213a4dbcb8b1c4210ec70949398e060fc2499c12506b5249e51e8932911f223c7034921851a245a476c4dd150d237e831842f16fd23660608f7a915305746f1488f970e10d470748739c422e142268e04907f10043fac5230de6186a279c71319c90ece7cb871e823712f42798fa2803b046c00e89fd014e22a202ac0550237007427888d880ab00744fe80a70b46366c4f1401d803a16743fa801d107e029c08d8721124201541d9411b8fea21cc00e856b107e223c05387210766046c49040558dda40042c9868900aa19b422f88df11d921ce41f801d014e249c49c88730e4a1c8480085930dda1a2402a866d08be25062af89c8924f167c00e49218e4a0ebc2af89e88feb0074447859f014e1b643fa859d0b261c841d7873300aa23fc4ec889b124e3dba3fac88f0fea0072476c9b708be26ea25dc4bb01263a9246fcc8711d90bf617e8748911726e444589a913b627a40c09080911f20fc00e80a712721c8437689210db240042c983b30d12015446f90010d12223c796894108be23b2490c3af124227a2439c3af0e421bc443949398b3a0072490c3af183e283420189d891bf19b422f89ce911f400434487fe90e7226c4a88e1913d120fe2cd801c86bf08c47c3425586be09548158359025a338a00ec5e90b4200742f4ca8b18c1007641f80a70b4617a4098801d0e4a156444745e9814e168c2f487250ab224e4439810f111f165461983f31586158444788f313d6117c2b44873965a251449f88731242237a2f4c0a7107e168c63089bd0bd22b0e2b089cc8bd315642ca87210bd21bbc61983f30ac2223c4f58a3388be28ca4dec10f0bd31c84596870d0bd124e62b089bc90d321a438f483f814e20fc39241eb83de3c0405783c1072207aa41fc56113f220fc4e6485395221c923e4c5110e321f223d6cf4b0f590d7e12a835f10a61c0c561485384aa0d7c050870319811fd62cf85b68db31c648ae8997051616f42b5893920e2333c68387f48237095480085bd05161a2436d86d90602134c3e282cf0bee119c08d88529a2f213488480c2803b04c400e4d098dfe3fa42338748853f04ac14f84b09a03146c3744cf98d1a3a9a14fc343053e33a61c6915902752f760138323047e2f72671c40514bd337e1d789e8983f0ebc7cc8a0c954f101c52f44bb81660ca425d82ce94c32a9c5a18a6096af173c5ab4b4789722d1a3f1c33d0fc5050e1a281429833180c60c41a38b7e068a25cc71909711ea63038c1e8efb01c43be446786fe1ea2081c1030d01072e05e8466830f072c0c3416f803205ba3acc0750eb12bd62b58af499b73f2c487c55f0ac2243a667c56b051616f480d81e121792d960448b64998b456466246538e361c0c3298a5e8f6f0b5435f82d2811f023c3db86bf86260aca327c6bf0c9d14ae3838fcf0a5641823b1c24f1b211aae3558fbd07461d8c3734cc38802272265cc5cd171132b63068d448ca710a43294ca58a22183a64dc24f009e0d82631c3a9074e030a46cc0a711b21c823eec36714be1f72630c0a70e492ffe26d85cd15fd05fe38b874702fe0f4c35f832b15fd1f7655e80230fb92e2638c8b88961f2c0c32b8b0e85970b2c65247e386ce1f8c83a4bef849e3652469c8d30cb63bea519ca331d2905a61d081689747158c6ad48d391a6195c4654b99872240425a5c20d16952d2618f8bca961b130c262878a8fcb0a2c3f2900095e727e44ef89471b42224256dc68d15f12b5e4e9874694eb01340dd4a6f83c21d2a50bc5cf20f528563868a04935f26bc50a4a0f82763ba2501d0f90d62136a4f7c72310d31bbc3868abf10d227424a4c3a921f121a67208a0482671d7c0ee8c6106b5048e099824f0482048a099c35906c204cc52f41238246297c1ad47f583ca07842aa4219867a3b243fa82191dd11fd619e8ec90fea) (ReplayFast.packedGroup 6 0x3cf419a83ad016e1e043e2ca1d1432282c33187c51f361d5a05bc36102c205941ac833f025a103c27b84470a7202dc2148abc816f13dc06b8e51016d1756015801d0f021754400c05b14c61eba2eac4f7005600742ac83ad081e1ed422385d50fb91ed611584e88f03307c3d7405d845601743338f151eea3e5c552422b8cca0dc441f8f7514cd018e09890cf06b6093c38286ff045616542b387b500c6154c2a68147146a3e44371880102620d6c37f8705219e093c128824100560eb479e85950ace1ed43638c4700c60ac450c85530a9a051c7c8892f0f01200e0d388da900304c48678241005600742b386c68fef01b47df46c786b61c0c37f87050f6a311c3d7425d84ba1b1a3e3c59116c236c46d642f18f8e17445f680c105e11f1e05e80b105e11e0606b866a885f10bc7184771887210cc71647579562371c51546c99c5e2e542268e4e8d0f17ec30d8b43198519de7238b95087638e221ac4351a61121e86c84fb01820aac24346438c3a198c0de861e8c7f411485e462987fe2e122eac3e7084a10a414a4531935e1964274446f99b2182c3518a2e878f0f7c224439f9fc219fa1b2c61107e2111c23984f886c702f4058833285f7066463442f1866644c2172c7190d7639ba134c5c70676145c81884750cee297c5dd42658e0607f452f425d961e196c3308af8848f1bfc38281e5163507f62378684816f02dc576413f8c221a1a072c68b15b502de54c8a7115be1fbc572405d95a22a82020c403156900ae020802b06c639fc2b5820d04ee09c418c836106b2052c85e813f0b7e263a020c36300ba010401582011bc63de202ecb51005605741b28360808301040158f1904a22bdc12386ff0e0605940a5855310a218a2020c7f700560104136827700863e3c1208dcf01ca41d41ad8705066a1bfc3818a5f036a03c402e806d079a0e4477781fd0f0221442128c65094e2ecc1e9816b1c4a336c05b8b870d9107f61e9815102d6154a072c02b11520102033c09b0aa5010682d802b06c205741e98ec906b200ac1b0804114be0cfc38186ff0e0a3e3c072827120fa06d402e8165029603c485e85531c4a32e464f8eb910a2319425386871c422e1c22185d5152d00ae033802b06c607e610083d282931bfc38285570b321742033c0671a8200aa033c14900cd075e53c8aa082db2a4c1fe8a6a82930d5c19e802b06c6093c100817103b616941654091953e0ff453b406786c63de4015c02b06c639fc033802b0ad62d2a033c067005609442cd82e500ce02441e3831900560d8c5e68241009a15ac55e90991362109423140918f8e00aa033c02b06c6019c1ac86ff0e0a0d841e9825d02920244804406780560d8c18c8067078e15ac57a9099028e2eda09bc9310cc624ea033c31906c60d841ac802b179a1bfc38283cf029207f480480c30856341a015c3631b9e0d8c0158067118d02de54b8dc7144d019e196802b80ce00ac1b18b73193500ae0158363085202dc1b0835b0682296a05bc02b00ce0d8c048c287009a0d5c1208bcf0c7e0a12033c02b03f20d8c4de806706c20d6c7d6834110a2129c1f38a5a80cf07e417d802b00ce319418c831f0122200c128824f20ba129c3ab880080cf00ac215869f00561c6c17d8363218e019c1ac816d0482093c68d844880cf00ac2148bef14bd00ae0fc80670056165c1b18b51065a443c0eb825d0482093c09b9075141e32e405b413782c221940a481010f0a414c76840b791b21742015c2fb00ce07e41b1813706b2090401580b7050a0f1410e80c10b2e0f2c7638a0e816f0d8c09b835906b6013478c87dd0482040463b80b704ca2e2c45d42658b2e0e7a05bc32b06321c6437d80f1009a0d8c6ba88bb0eae02dc27f8b3907e20fcc46f810f0ab22e443b88b7e80570d8c0fc82fb00ce04dc1ac835b009a3c64120810102da053c298802b095104de1b1833f0a621bfc3828bef100609440788363065604dc01580b709fe15343a3855917220b7c713413786c622ea033c36300ce2d44196910f17aa3a640eb8f470509019e0fc836317aa0bc41248241049e21cc1ad87030682297c0698ba100ce24bc1348265026e190c60f8c86826f0d8c2548b9d026e0f32439c35717a10bc65ea871b06c60d841ac87050e060d0419f8b9b025a053c2cb8cb91d5e21cc18c831f20fa12a44978b9d05e121ce13e83cb04ca4382401c36306b20cfc29883191a0d0bee2d081f9900613dc1b182fb06320cac4398d15167a3464120824f03f2112c68dd16307d62af20fcc36306ae297c212844b018615040fc81708adf15bc5764b3d9a2a0d8c68d8241049e24cc1ef88031679346e43982fb063234661b18d06829f053c2ab4d1586c6200c27b88ba9a0f0d64141833f04cd21ce1b188730852341c120824f1579341e1b1836106b2338e0968a5e90e7200c27b805d218e0e3e20784a885f7200c27b836300ba0e3c17d8af7081e21ca17dc4f706c6326c128840f078a0a1417d83cb02c211221c7c05d100613dc1b18ce306c20d6c57b824f081e297c214838e99c7326c026835704822f4264dc363050d2e6e0b08dd6829f053c2a64b73848214c2401c32d1005283e432835b0e0a1bfc7d34865829205842aa48519936018a401c36307a608241e681d7100606bc1da88d905fe3ea4374480387a608241e681d7067a)) (q (ReplayFast.packedGroup 6 0x129416a81d1193e053a0e8c3f3021e1bfc19a87050d720744115c55920450746294888a82c30fc42538773059209fa08cc4e905e208ac0e8406380ba09248678c77067e3cac01583ad0ec6018c00e84bb1e7a103c27b8119026f0d9430c8aa2823338b45c38e8702c2151469d406380ba092403180d786463612031c76300ba1f7412490cf18ee1c0c2d384750d0a19fc1a08705081e0fc4267877302320a5202ec063191e3f8c031859d00561d8c031859b00ba103c04c83ad04da007406b8f3d06ca04dc61382bb0462097215dc36506b235cc38283350dfe2f0c1bc8db905763e6c49b426d80c60174136859b1416277c2af8fd484db00ac031859b081e164c02e876301320eb40b88433046209b409bc6650cb20d9409b44338b360d6438286ff0e061ebc22c84330cca19641b28a7f126a15a446a443382e2103c1d6912f06ca3d6409bcc2714fe24d403d88d480bb00ac031859b00ba11bc06b840f0056007479e87630132018c2cd83ad06ca309c3ee8027056236e409b82311aba24dc541807b11ad04de00e8f3d075a35cc15d88fc80bb01742ce806280bb00ac1d68763013201741b4825106c20d6408f87050dfe1c0c19f8801003a0ac479e8f4501020b7c6178dc11af6403415d8f1b126901760318c8f00b9035e00e8a0a80bb0174031859b13be035c09b8303141504de5068f751415035e2af8a0a80bb018c2cd802b01ae04dc02e872f016d09766f886210802298205bc01d05be3cf405b8f1b162e2ae412e8dc915110af688d8ab484db188430e8c8b0dda1bd42f5871f11161474201826d1d3e2742136c78313ad01760318c8f00c6166c09b80f100ba08c415e422b9e7a157c178405d805604dc07880630b36103c06b8763075a0d841ac810f023e1c0c19f826d044e01740368171090e38c42218e20826f035c3b1809900c6166c015822b1d76007479e83ad081e0d94613813706af08c43108d5d0f2904de1b083591ae6043c38283350dfe2f0c1bc8db90a4e0aec37981370c350bc64f489b9072a26a2115c06301ae166c75d860b0ec6103c1ab822b04da0d6c08f8ca4857b18a4310426d8e0a1bfc178422b846200ac3b18099075a08ac32186f504da10cc1ad84b3057a157c2008621184e31d467b8663100510ce11886430de6043c5bd86430dea222a1abc02b01ae3aec031859b0c161d8c1b08359021e1c1419a86ff05e2017415e855f08020b86293850513e90af6015888a850710a43ee426d9e7a157c445405d881e0eb402e8f3d06ca38ba115c22b0c860d9437986210a46198c55a40d78ad6018e03180d70e59089e1438227050505c627489af0a621a1a06bc56d00c502de00e8a1280c702dc128823100c605c406b8a1914162fd44f341b586ca05b66f08d5d1611035e06b80b7049e09040da80b7049e09042a08063016e05b406b417181ae02dc1278241005600740b881b5983e15041cf417181ae00ac00e80b7049e0904031854102db093c120839f0fba04fe23a85a681af02dc128823102da035c50e8a191416198c6f840d7805605b479e80b704a2018c1d68433081e13dc06b8b871c8e38b41b2912681af018c05b824104a2093c0b684330a8213dc207802b1e7a0eb417080b704a200ac79e8063049e0eb438286ff06ae0bc4505813f0fba0d9413681b501ae38c20b6c02b016e09441188063075a007415e843302e213dc2078a911c5e391c11581d709c605b2219c24f0482307c21985418c222af2219c685170219fa0b8c0630ab200ac05b823104a2007415e840f09ee05c430580f110d105c601583ad02e20b861ad916302ca111a0b8c0b704a23fc42ac80630056007412783ad0e0a1bfc1ab82f1096608ac09f816b17d6224209fc24f048200ac22385411d6205c46098b750fba0aac09f84290d950af62748665057a292455d42bd9d0a393438f40b7816e0d6419f87030dfe0cd43828361025a047c087802b00c60af431382e11e7a10cc1bc8a190baa2a440e8461987fa100453d443380563cf4096811f075a0e7c3c082f11d62298c50583651c5238bc21f902517190d961ff840114c90b860158627075a00741cf846f0f020bc47588a630e660b845488e390e3e10cc71742e185c21ed215ec0b706b20cfc38186ff066a1c141b0812d023e043c031802b075a0d9479e82bd100228741588619147a2af215ec02b1e7a0af43e2461989ee02647438d771c8e30ac6de82bb19b50af60158f3d075a1e0420784f70132282c5c38d771c8e30ac716861919b60af436f81bc86cb00ac00e878110020bc4548805c85e31ebc23a87dc816f15641ac833f0e061bfc19a870506c204b4087802b00c602dc31382f11e7a0d943c08a1906f207442eaca391b8e24c21bcc757122d0d96031802b06c20d6438286ff0e060cfc05b862705e23cf40b28335025a043c1d6840f06ca17541bc817d10e6219455e48738a7222121bcc379146222745c18a2290cb053c2bf83f08bab018c2d34365825a0e7c2378c650fba053c1b2847517d90bc60b28559025a047c01583ad003a0e7c237878118ca298c3ee814f08ea2fb43da8364816f018c1b0816506b20cfc38186ff0e0a04b408f802b075a175479e80b7143a21942cb90c7147a0bc47f9814e90cb13dc7438df8816f018c1b0811f025a0d6438286ff0e060cfc0b285d50056) (q (ReplayFast.packedGroup 6 0x23e7198dc108020562032c01b004a009c0db80650a0211cc155907d0166423a02ec00d0056001402e81b702321ea404783f301ca05c406981610cc6196450840e5935e059c27440d381ca2822047c00d00ba00140b5811900560eb43d481b7011e28240728dfe811f168c01381b7011e034c01583ad034605242008e311b7219643318927160d068e0158171875a37fa0b5c0050b4601743d48119005613a417889af0802059e2988f5882c318841188f7882b32ac44908a2a81cb0394503414982c2347c690408f8492023a08cc00d00d1024637f8c7a80bb046402e83eb07be33cc00285a30056035c013800d0292056425583ad056202440b389b71411059e27b86630cb229f40de8ae309ba38b2048ce311ca619ac04884011a4205820acc02b02e1052602e83eb000a035c006867e823310a402ec00511f60014672805c810302cc1e2405d80ba0034002802b0b4604641ac8251010218340b341198e0a24e205bc6550ffd017600683ef00ba34941b4800507c2168c015808189ee020202ec00507c2168c1f7802b00ba003467980b707de059a05bc055016e282a02ec00d0c22017433f4081875a05c404087711c52111471b40819c7610bc725405d87c205241f680050b4613dc1c780fd02ca31ec25586ff00b9003600285a5000a048c002800d01ae133c01383eb163e168c040811902b21cbc39486ff0e260d6c3668165193105660138fe918a200ac02a8f3d004e3fa41ef801b099e0eb401081371c5636e42148fc10d9a334404a82f31c5a309c6ed84850572242208cc39f04920c8c13f4081801a046421480808293094402d4119800a12ac00680d707d60fa463d86ff0f5d035e1f38122801b00142d2800c814b184406981fc813302cc05a86ca801b001447d8c7b001a06cc381870507e2048a032c611073d00360028c7b0dfe0034395856d001b0014094812307c2132c00680fd09f23ea4036817a801b00ac0028f79046231ec37f8129095623ec09183e10b460fb400d84cb075a003402e844718ae361c7d481db0291017601f816b02b206ec14b8556801b13a479e82f108020032002c0990b3a017419e87e301320094456802b000a06dc10c80bd03450016052805d0fc60cf46af80990b2e00ac02e88ad01ae02643f180a507be0cf483a8025013619040fa84a7000a134c0e08419021e35ac77e82fb017a3b0c1e280651522046209fd125224d0466711811913ce04fc2008793160907d678f81a283830cf48454161956e2ab455940a5805601743f18099004a0cf405281a3210628da052c0d700ba1f8c0158763014a1bec82583f30e2a1c2483a80270202009419e860f0ab205820d1c59705f5058602e9075021e35ac77e813f0e3e14a40e0413f8a52279a06bc09900ba1f8c01288ad067a1d8c0158c1f08da086405e82fa814b41d40138101067a053c84180a518d1026604c805d0fc600946b5833d0056035c04d813f1dfa1c2420c9075021e0cf438d854b0b260bec0fd81a302f2134c032872f02c207d409b82e113cd07d62af87210383197c3328a9c82c31cbc08c81370a52095208cc8c308ad036e86c81a281af01746b58efd081e1f8c83a833d005604fc06b814b004a33742aa904b2106107463440d780ba1f8c013833d115a035c04c811905ce04fc06d84ed050a35b47ce851a82333b24015816103ea193206dc05d0fc6009419e802b0232036a09fc56b01310466841915681af01746b58efd081e026483a87e3004a0cf401580d701fa436406dc0db18d103f608c87f301fa398421b8e5881af05942f784a88133373c015805d1ad63bf406b88ad0ec6026483a810f0fc6009c19e8bd305ce04fc632809b0a7e152c212823b03820954548840f186a14a430c8f0d0eb909564e489df1686278211dc28502f20cbc4f88b68827f01746b58efd081e41d409f816503822a4408c41c180ba41d40a5806d02ca201208cc1190f0d04fe02e87e3004e0cf406b8bd305ce35ac77e802b115a0a1418d82190c22103c09f904a82c31a8c357821881af373c06b41198f12397c21c8e5681fb110c2188e7281af13dc02e87e3004e0cf406b8efd0ec641d46b5840f01fa2a4436b40fd82ca346c25440d797a6017202fca99156a1384532405d80ba31dc3818be300bd027e3b1824904aa018c63b833f0dfe1c1435f84ee80bf017463b86ff18a6017c2ce805d0492035c02e8f2b021e0924867802b075a103c08c809f003a04dc07e80f105be020473440fd98ee0cfc1248763069218bc6c28d73056a0c4c89982b3184e36e401b821704761e9c3ad8f430ec22ebc3d28d9904e22e3204fc02b00ba09248678f2b021e0464207805f0ba631dc19f83ad0ec61f742c980fd02c20ad40788c91044e35e467e8e31013e05740a5803d185a351c0e0842082c336140b086d103a30f9c497416186421adc35c84fb0345018e89a82ce80bf0174795824918ee0cfc37f870500c6165c02f832318a205847d582b304fa02f40b2814b1b4505863b18c1f21de275202fc05d18ee018c01587630fba0cfc12490cf1e56043c1d6811902c2007402f84a50f6d017e19f87030e0a09240e8806901e2017a0e8c0811fd20b3c1698313093a1ec421383f082c300ac02e8249219e3cac3b1806318ee1f742cb8b650e061bfc3828c1f03fa06dc27f816120ba) (ReplayFast.packedGroup 6 0xd9c07280051852020474c80a1143a0334067ca0b001b279c5d38663001903361b38f2b01ca001430586b504aa2b3c214910b019a0cfc1a0865320fa296c0358286819b00141ae8a5314b5028601b83671e5630a400280e51d3208642858567141614d41b083f306ad020679580e5000a00ac4cb90010516406c0f0836303ba02041a082470852191452d827e810300141ae8241049e020204fc663107d02062c68bce80c31ad488887cb1ab20a74066405f84aa1282002c0e51ba6001202ec5111775015e35284eb1a01001601b80051e62282c4f3840101a5013e205862a800b16840278d5506ce00141b3902d006e015c02e823104a2017c0da8a0a80bb0344027405786ce001402784ab009e04a41b3804f06b60d041b0824f0b321c6438287030f5e015c28086bd16a6048c17081f700ba06ea02fc5a3009f0d9c0028367009e3b24127824100be145c1289075067a2eec38c85c700c2070430a40618e32093c120833d0fb20654134405f86ce00141b3804f1d92090483a824f02020cf463b813b19d2240c5dd893310ae40042d3404f86ce00141b3803700561c640278c77067e01842e385950b26020404f80db1a12314402f409f8b8e1c1438c82e50e96056c159842d048d020663b87030e0a3cac815809f0292053a030c367009e31dc19f808100c2342462840619ba602041b3804f0142027c0158061006e017a050c249219d02061b3804f18ee1c0c12482cb04360a741b3804f18ee0cfc79582490502089c190814b02ca2d5c85e404f8e320d9c01580cf03a2013c2e385110e9604cc8188d610fe2155a027c11f024a033c01b81d11ba6013c04080a10cb22aac5668a7f0a3e2b92092c0cf00561b6208fc131019e00dc0e88dd3009e0d9c040811f04620d8208fc16d07fe275a027c71906ce09446148ead0c4e013c3cc8703024a1352067c367205a033a06dc7190b8e071c3f88b70819f06dc06d803700be0994128823b036e0d9c096811f02b21f7406780270a261c641ef85530296089a0acc12d023e216c0878251006e15640ac862a84cb0d9c61441b78b2a00dc11d892d036e020211dc36704761ee406d8037205a017e20784f701e204dc7308e8700be236c2b78a8681b70a2c01580db203505661f9852915622aac0ac8a511569097635282bb015901060208a86810329ec57e8a39119a2b1c040822b83022122040c08115f90856342867f0d7a35ba0fac04514c5076e03b830105a9071e38c85c70a2209740ad874b0aae077443941b781e202820b3c267043a0bf207bc26103b607d406bc6fb214d03362e183aa8143275c3ba8b430bfa2c22030c7e5051616f405f907080af3f5c5858748808f1a04341861108ed00de01581670492039400e80370d6a011c1ac8f2b00ae06dc671405782ce0924023802b003a039401b82c70e2e1ad425090ff178a1bf406b8d850642015c7fa404782ce00ac00e80e5006e1ad40e3860b0e2e092402381b7094209bc16a808d014207fc014404782ce00ac00e80e5006e0b1c38b8249094243fc5e286fd07ce011c13782d4808f1ad40e3860b0e2e01841aa80470a31018635a91110142021403080578b963ed201bc167005600740728249056a1c7415882b916ca167417d83671d920d6479587050dfe1c0c19f84ab025a1f7460f82650d420f54170821b053a030c17882c90efa089c0ae814b02ca03c427f8057094e21441158d8f1aca36bc6898c4b19ae3a0410a8037019a069403e80f71fc90bc61b382f085f700ac00e884501c90bce55f87228573059c12483671ef20ae2178c167049209fc10d899885730ae40b3824906ce0d6419f87031e5600ac00e80e5025a1f741708b7d0b9e051c85e8165044d0ace23a82b285c311cc35d867e8597018c3428681003631f215dcd290e8d0ae60b3824905aa2e8c4cc42b38b961d2c099859082cf059c158c25100560a5e407801c824b101c09241c187d6053a0b3c16701ca00ac0e0429589a20a520b3c1670b36059c2ce802b01ca059c00e81710e3a0a5c04aca1501290a5e01580e502ce00740b881b304fb198406c41b38e421bb43868abf0c36100c4e841678366039438b802b003a1ad430581670c96095642a910c836709540d9827c84db282432d8a048367165c0d9826d0e424494330865722362b8c565855d0a4237b213ec71d04aa27bc04a826d8e1a2a5212ec5c70e321f24537815a84ab00ac00e816704770d9c10cc1310ace0d8412086c683eb1a9485586e320fa009c12c41d18d4a1c6426b81d083b71a940e8c7d30e8d070600e81bd8d4a125c50b851b215506ce391870d140a1c344068a1083471a9480041718d6a40020b5c6110e2e1ad404d864882cf0cf407289030fc504ee43b813b017a0ab48ac4161851229420a4cc65209e19fa08cc59b081d03961b38004812b03c4390409184ee1fda047c40d154d020651c828d1261003629b883e800b00142cf800c80cb2d7421a8d2e80bb0b2c04a803f01010036006833d18f6001202ac0c115cd0036002812300ba0034032805518ee314425b89d480ab00ac002805d01220084006806500aa023c1f980691416034e7ae8a12811f009c158802b00aa0eb42d18ead01223cf4505808f00d2034c2008a130cb238c2048c0910e51019630880650cfe31dc0e889d481a72ac455586951571))))) (q (q (q (ReplayFast.packedGroup 6 0x8b674388ed15d9018e116806286bb013412d435b8d121b421acc4d10dcd0d5e05186e28683169406841338c2604ca18ec18f07190a5614a867e8637089401442fb800a199417d426f84de1d9a17dc2fb01a20c0e18f81f885f70bec06887252202168c2cf890e85f71c94068859f0b4625ba0fcc36b03f10b862d180d0811b303c31c8c3c81130a8c062808d011207f450d8a8122b2318c072846b0d050aee144910c85630a8c02980c503fa023450d8a8100aa0ac20fdc335046207ea140c6a5020e285c05083aa84d30a8c66240578d4a041c24b8a17074e015a11dca8d0e49034633280d104761c74429426787420a0a068c5a101a108ee2ce80d083d700940cc40d18cca0d7c040c159010203444e740d388b20a2434240d1800a09a411d82e104ce02040ac80d305760a0417d80d111221c644fc8a09060607aa17dc28101020564069889109d23c044fc42bb84ce02040ac82fb05760c6c47a42bb857602040ac81ef13f10c6e1de87a10722041c50442fb912223d403d82fb15c207bc2b381b1021e0c6c3d08b02863730cc1f9887f09210bee3858c4113f10b862cd823b847609a6069801c847708ec0ac8081057609a44a342bb82b20204448423b82b2020411d82bb05b7251c6cb89de857722bc15d866711950aee0d18cbf119d08ee448823b02e209f650a872084770ebc552823b132909a642e89de84cf034c0ac8081137d07ee59381d19192014a0d9c5711d6101863f08060810319940d98081000a24fc4e688891b421fec59689c907e60d02068c4d701a106ce33283ff0ff5020604086650b3606cc06981fb01a600740b881d083f7001400e872102e22d3a0d9c15904fa166c0d940818cca034c00e800503f62ff404083af04ce3a64134896c84cf034c00e800505f6068c134408181a600745fe8005075e099c35180811d320c6c4a8426781a6099c00e41fb81a600740fd83231c3a099e0d1912e83f7034c00e81a301a60074237912e836f15841b840d381a6056415d81fb06a9034e0db831d0e2e056415d81fb04ce034c38b836b019a029c17082db0df90c760ac82bb03f60c741aac56113f10c760ac82bb142a0c74136871e85e3285438f42bb836e2e9417881b70576029c330865701ee28421a0c10f02490aee339856105750cfe17282ca867b17ec1ab42bb857607ec88088f28577001417d4267865a0aec18441b783f605640db833d067e099c64e433f96d615840fd81b7067a0c740ac8bd8867b06dc1d78159141906de332833d03f60ebc1aa833f06820ebc0fd833d0ac22bbc0db83ff14ba332a18dc8ff0636226a19fc1fb067a0ebc002833f0ac224ac11b8f6886af08dc30e434185320d021aac56114e50d061d781fb067a0d042b0910112550d06002833f8ac2262a19ec7250cc22dac50f831d83f6099e1b5832d05c23efa0fdd12d02b207ec181866503f7166c0ac8267075e07ec506426782b2099c5a4836b15ea44041d78b2d12320454438426796920dac00283af04ce07ec4ca426795ea0ebc13388ea863708dc03d8c0685fb0bec39086f10e1a2afc70c889285f7238439042f1863e332c5d182ce85c301b41958286800f0dac00341fd8c2207f2165c36b17110b2638b864e85771aac76641e9816207a215cc00521090ace30189c480b316a402c42b181be2ca214ed1250e4903de13090ab0d4a0c9c18e83310dc62ce41d287491fb21bfc4e085cb1dca03da141c2a321ca343a140c2a3226e005c00d859505021c0c6648c048503002c0e4847684df0a8c3dd838b1e92132c5b14269a202242a133c72122022d3a132c0e71f7d09768a08fdc84ab17345be4251807e06ea127c6892141092628585670ef507360ff81cc8483171c59f423b822a2cb20c5c18b0d6a1c5c16385b90edd089e81e802884331a9485641c1872232320acc297038205643168627211242e419680ab0c0e4514022841083f70dac57a41d1875e16bc596415983821c740ac8a9102b207040e8855f13c907460ac880f0382053c0e8855f13d2272467c89e283a3250426f89c2838f04541d941c1852e07047a290b9065a02ac3cc8267216d07060ac81c10b3615844ff41c182b2203c2cd8595158607040e3845f1e9e074448983f31eed07462b089fa838f15844f541c18ac227f20dbc4df14e506d61d08605133e13641e841038546040a0cad137009603120b6c1df018505ae38d8b2482b707ec10580a282b3053c392413d827a2134373414f901e029a09dd0ad17ca0aac060876e82670a84081412d8d6a42b2094cc651fda1a0a092c5671865048e2878ca30aa1047e26284c30e9904063a187450ce9035e15180d712cd039635e86bb0185036e1468dc71d7e19ba069ca0913f21f0c4e740d18d4a1c64083825d17821d1a067c22d10c503361d1882a814302cc18b82f713660b4425186e8812f2b7c46681ef14ad020604b90050dd101a66b480a6806f0f6c6b74005800a0392006ca99080629c2002c0050e2e003419e8367115a1f8c6a1876320ea009c306816b13b204ea006c00509e600dc0728005010204c40508e99019a1c445058069001a2872034c00501ca04b435a80690fb9033601b800501ca028474c8081019a04c450e8f31019d033609680e5000a182c35a825505062b3a050c081025a0394002802b199e32b43ee4081806e) (ReplayFast.packedGroup 6 0x6a4017408d811a3132208c0e5110d0e761ce88fc87eb30540ac413b970204ea1f8c5990b6d0fb631686250c0e31c21bacb95088238e2085c59302150bb646b88b908be22aa085c56b021605041f6801b07e1050683c862682170fd4312859d07da042c2cd841107be2bac6c487530b3e024c17685f7116e0dd4002824d1d8644b42d5881502e605ec65184d90dca00740a0838b07f60a2c79e43fb97d60ec446b88b91156117c71f43f587da181c1f8c603037225d21bac59d07e209dc37584f50f320bb412688150b3a00fc13c8c8f0dca40e4085859f17960fd41fd817519462fa400e8ca311ae22e4455814108be0e2c67a8db51bee0dd444e43fb800a0fd42cd859f0b3a1dfc2d582b30c490fd613b8bf687e3189c3168607008a0fd21f6c3ed0bce1baa1f6c5bb0b7e146a147c183129d042e2f8810b0bda0a3a085c5f302161b8a1f1c6070c550bb62ce82ec87630ec422a843f1c750ec621e8b9685db18141d882ed21de2f94370880f0c4a09dc26c814911750bb62c9905709da0bb21d8c6050b060ec42c99056876318145f2819d0146166c375862507c616fc2b581471d550e761f88a0a86d31ad406687cb0e2e0da21c1c24d00110dc61f980688317062c6b44369825a150c41e4291a1ea0a42035c98d00d50d8e04582d080b301642ed8a84830f2ffc83d40f581ea069c0c343198bda3eca08cc49f023213e2186c3e1166a3ac2164c5711d390a5e37582770c4d0a46758854c84eb134406142719bde28b211ec24d0c5a12941698289101e08f45f186fb0b4a16dc388829720aa284c50e8a51143108f618f823c84a30e54210424f82a2043211ec4a505a908be303862483b707bc1e081db1aa5082e22f892483cb0e443a587490b521a242f083b90db9067e7be8231077629b4646417987420c9c0549027098a0e7482380e10ecd05be59382a31e921eec87281fd0dfe0e2c66684cb162a3acc186409985463d243dd90e511ce132c04c8eb31365056e2d68d03049e1cda095ccbd0cdd047633b843907d9042e002859f0b3a042c040812b0b360474028844a823b16742cf810b010204ac224410b8216047437582750e5d04ae13b86ea823b164c2cf859b0b3a047430b81370256056c4558a691a9229920adc12b0b36167408e8617026e042c118859f0bee05e40b7876d02b60dc20c1c899022a279a0bcc16f1f4a246a0b7cd5d16862ac43518aaa825704742c9859b0b3a260c4b589770256141448d411d8216167c2ce85f703ce04744c9888112d604ac7e1824d11d104ae2ce896b0b3625dc1fe8593130614142cf88810bee056c519894a823b166c2c9859f0b3a17dc08e812b07e63dbc0b7817906d2455c0c1811507fa22aa0c1c20b14ca056c358837111622ae20bccca7021505be54783fd14d104ae08585930b3e166c0958a8f11720454653412b8b36042c2cf859d0bee079c3448ca7041a293c4f381150a0a22ac0ad837108be3a541e083bd0ce20a44247411d826e23345638d491545042e085862d0c4e3d14827897482171674375859b081e03f426791570a3501ae1b18992801f0cb418c832b06d605e413881e5001e13441fd82c90305003e196832b06d608f40bc806b03ca09dc18f8433017e003c085859f01fa04ac2d18eed081e203c089811c82570dac08581790e5e0cb40f2889504ee04ac078862705662342095c32d06d608f40858e2106d607947098437065a0dac11e81e50761042e0858178823b16640cf410b86320c7c1b5843500d609dc0f28895086602fc196832b047a003c2d28165040200fc2d1859f0b0236241e78381023a008c012818f021608bc30a8452823b1aa43c683830d05003e13b820104a204740b2800e823b08040ba80fd023a04ac0b78ec507ca1694313840e88670dac100843309f9079618c832b06d607920bcc17906d60cb411e88ba8873114421f8e36847b130c4e98bb50d3d0796266803b03ca08f21fdc3fb007505e6100836b099a13f40f1853902f110d610084c909fa0dac219c1e5079d09462d2814b04a1061e2b98186886329fc543904d1511081e1038a4c832b08c4081ce8f0e4100263028cb10546016c0818009032910be658828286af08c440742af865a231a155c2ab12e60abc23e847705db02d405f8356855f161c157424584ae091401442af855e25cc380860518b61f1a157c595189d088e11182ae855722dc3028d69097e1dbc2ca90dc83733fb40dc86e284430884002825a84b31a9413090ab0ffa03b425f82590556429c37d8ad701590aae1768a3f0b963f642cc83a91ade020212cc2610ffa12fc85580ed0d4a0964023802705da28fc15583a9020d09be1d0826f0505109e60287030015108634689250e7a15cc25e441d86d631fa05bc68b016d10562858407081a1e72134c5970c0a1a6c1518cc103fa2a0450d82ff180a4564134850f1a950fc611b8005129d0fbe2d185a11ff10e061c08cea87db2e3c21b8b9283db1b840f643eb802e10521f4c0b31b250006590800108761392000c00119c200045f88c5881bb03744d94063844a018a1eacb17201a220c58843b38f322b24610439f89ba17821c7c5a102b10a5614a855486f316b42ee437191ae045455843699556045446a4367922e0454437436583023e521b1c9a30caa266a1b0c6110b650d7e54484031571)) (q (ReplayFast.packedGroup 6 0xfbc01487de811f30cc86a85a30b2a066400c850b17d205ec02287df07be153437f8c690946162c6778dfb1a5a37f46fb8c6d1836175c25a80f480cf02fc0a380638aaa113c2a8402d804e00b40f181d902ea348c0b9402d8b3600642ca8bed1f66142c61984991e6a435401385a3033208442e88f9100aa13340318da319ba1bfc33f8c69003a1edc79e802d04f20fea031c5950032166c2e884cd1f222fb42d18211186643540cc8fb30932009c0318413008a1802031c3e50cfe007401681570c0100b65f482ed1156231426e8e1480530f7c4274027804e168c09c85630ace14cc22440278b46158c2b3812507d63cd4234804b16b600a200cc5a3004e006435a859521fe1b442d08eb08033009c047809b0e32142c2ca802d003212c411281328033159c00c8027011e026c38c850b0b421f7c0318066805b009c047809b005a28ec00c8719000a142c2b385a1024a018c2368346805b184c12440198b42292c013808f000a006400b834717920244140850b17761814078859b019e0c04016822d0949033e00c827316cd02460138187064a02440428b668123009c047809b05b216542d08477058e10b40028187064a166c38c8091094e0b446418563168212a204dc0050869024604880270b42165415082d9011e11dc01482c701362f94113409b8b360014285878504f6041421c4091804e061c16c90f9062a08241e8408f804e023c2d18266811f16842d185670b2a009c151871905ca0a0c02383a9163a048c148842680cf043404740279496009c00e85a3053e0372016c24b0101009e2d180cf0b2a009c19085670e32142c016814703962d5c5df80c2805b159c38c850b0aa2173c12a40278ace033c0138595025e1c6428583ef005a02442a885cf00ce2d5a048c719028e0514014806716ae030c212854c80cf0e9c14d81ea805b1c642858567025e033c01383ef00ce051401480e907be15342d48fcf0b42165405a847b013600b414f859b05aa0b44144837f0a6601b43a4825f01de1a2413584f70122098c50940e98b4204bc03380b3005a166c092814d029603bc27b8e990789026e01383ef028a00a438c885b080e12141688a3b0a8e3412033c12f019e009c1f785670b421c64285855300ce0f7c50d8b25082622d42d940678a16159c38c85510b52154c06780270b4202d4059812f005a0a7c2cd877b05a2019c21482d505120dfc5098ba90e921a2411780918786024407784d316862b7c04b85e0805b033c14f85670b36142c6098b75013603a4016409b8e322d5c6338550805b04bc067802707de159c2d0829f0b3631ac38c80e3175a089c01482d105aa0f1c2338b33013600b21f7c01b195609221e3c7190e921a243a580e30162159c06780270b42165414f859b182611ec635812f0a1607ac1448bad044e00a41e183c707be3b440a9884e878f04940af8482878729ec7008a82853f1c6459f85c70b9e17340e5831516ae0824819412f8ace033c01382730e3204bc14f802505662c9214fc02704e600a442d8407187104be067802704e6089c09742738036012c1244227804a0fac124412f8ace033c01385a10126038421e8029078e159c21e85a10126038430040278ace1c642858019004e25ec3ef8595053d033e38c850b019e00642d08062819f159c067812f0e320014285843d0b42089c092877b027209cc01642278ace168421e8719000a400c02583c30962089a067c7190a16033a097c719000a0b4c168812f024a1684028824d168104be09785670b361c6400282770b42093419184f71682112206ec7190a16033c25085a101ba0c9464283ef024903762d080dd0839023e2b3850b0052023c42d8d44894f13dc19385e5035d07ae54081eb0715115e22b8f3c894b1b7c1e042a1804e0a8206cca1501b21c82150c61305421272251cf1d11b23fdc7fc8a2d05a1110632c8440834b069417644a1863e0b4224ec6810b921a12247c34d1289121e2e38507212d1216303904a88fb0cac4aa418785b21c6458a81870d7a2d5a13ac1d904e911ce2858c330aa6191c2a8446d81f616cc0ff43eb87d64352235c947022a224222bc0d109d1114e053810288a301dc87d40d981b2198413642bd857a447489142b980a20ae2225c8f505f623f2223c4e103ca0eea221cf59088329ec5638afd11622c121f5c5a107d510f62d0856285b302d435d8186842f0b6410b8d1c885f10bc21e4381846242ec16743618b5a1cf218cc60b06c1030605f80c08007038400140eb81d60c6217fc02317b907760ee83808327064c34840a185fe0282080c5c30201019e289806688671a4434940c181822c321f4d0ad05123a220edc23103b508f6126823d02b10ed63cc824d18060efc19187b71fd23152134d11f101d05e6302800b19622cc4134913882df1c44328823d204e02a426283e91b0e3ea421990b51bbe05e41da409982de0262217c3a1085d0db618f82e9049a0db221ec5a504d10da635a8717100e0da2069c2c301a615a221dc23706160b141a981a90f4110e638c9113086b4504481403180620b1a1e0c54507822962210cc971bea2ef46258e4f08423592117c42d0cfa08ba086c5950b46142c01282b30242051408686ff0c7e349a086c025021a1c1c8aa819b0aaa02fc767408f868e04c4047853488670c9c43580a88843) (q (ReplayFast.packedGroup 6 0x158438f405d8b8e0172007c00f03f101760a8871900ba0bec3a386a50f9603620a8c2fb00ba164c0a885950b32029c4489125038e277a0a8c2fb000a01744a3412988fa039202ec15104820cec41983a500ba165c094815880bb1c642cc8bf9090e065c5a3805c82531c64002825d099611e47e987650d6a01740948223212d0546002824106761f242e385070b2e05647e9822300b905361559040827b031c09cc323049a0ed42d18978818f04e409a80c721061c4460183bf0646093414d82d5029a0d6409e414d8986345c23441398e062f8a001c1cf0005031e09a8651012e1c44601832317c6093438086fb0c0e0b3c16a903f0536012c2ab80c7148904d61f88be30e061bec303912b026604d43a583a918c6213437580e1175904d606b86510216420c3c2884d0dd631e400c84ad0b4e0b5412b8a9a813b02740ef897e82671b943a481350e8d04c64a288e1188102ae30282a3189e106a047c107003a042c00a8a13143217fc00e8a011432001447e894f13ce1c6406d89b50226023c44c40158e323a6400a81330f3202ac098832f0dd6039c8a24133880e0f8a00ac5a10e323a6408580ab1cc631c4098832f0dca1bac47b80e70ace005481e4131892e280c5ab80c303c2444c3a340159cc612c43048625002a189a097c627021609dc1328296820f181431287d120da25cc35282190c0a1c640838a1721820bdc1d5840b05522c92027c04f02b1048e0548ae9204d048611282b906ba14d208ec719167e26741d082410226072c2e78017833221b400b40ff81fe3f1a001c0031efd046600187788027000c009410d80061d52082c4e312d103d6270891d101e1a2411883e881df444450940e98802362a06ec9a12065036e19b80da81af1acc18b86e481330e84103407b874201ec3f08098819f09341c740b5928a3bc4247409d898605b200bc19b0332005c0f5409b87e634f2047ce190dee156c663407b874209bc1518d0f1e92021c1c581df01c901d67a28a1280e743ac654885e80ab38640fd8c3a80a325ac440807b11d1000e039805500a2000c03a8829070621844094075800a205c0398051011e000c1db8047168a19847d7837b220220c4030881280e7023c41680731052011c5a2837b0b363a644108843106101ce4168051011e042c41280730722041c45f883080e7023c416810b104a0144001871d07763c04180880b21560082038d0ab06460962037c089056101460478003076e0072001c09b00e220b4001881b011e38f461b823d016a01bc0538069178e3a747548f6506f64334028406f903638f4047823d016a30dc03a806f00e602748788c170732311204ec81b186e38f42628799011e08f4001807500e61ea404e847f102a374205ac08f00ea01bc0a781590c5a124c7b28c4480e3023c4d28071000a205a038c08f0e1a0dec38586ef0006206c03880751082208c418881902d216a42be4003800620b404780b517f60dea05ac08f00aa206c17d80730482144438d80b50e223d14301823104a61e743d48813103a0b0c2cc880a816b023c557885880ab001440b807100e63e7c40c40039036026c2cc808f00ea01bc039823d1c7a1e6402a809d102a305c0018dd0813b023c40d832d178e42ac8974055986e38f4047823d014e053c0348605178e43340a48f6506f6014423880548137023c40d82fb1051025e085816e81230a8c6028b270b0e0e4471a8682811f3734417408d8b462772033cc0505460d141c583a9082101561bd807100de01cc033805517ce302460591890c623042033c37b00a201c4037807317e6305c8c4808c80ab01bc3198637187e19ec34e405180ea01bc73d8c0c808f0b84014c02913ba00b6332809c805339e40db83411391009e352849709ae041c50b804701ae09c2000c0010a660004014815d004e168c00c850b0b3631ac2b3815f0b2a019c068802d19ce120c2b08a6a8053000408785a3003200a40b1814d0ace04c4028859b0b2a019c02a8eb108c5019e5108a0100ce16b44fa4067938e22644eb81ef073d01562cd85a300320074068831900160eb427486c90ac226ac7d1894480a314cc0004029800214cc0148001004e168c285859b0ace04842ca802d00a2025c032848309ee361c0cc805480cb22ac52381ef14e101565a183ff1426380c60e8cf121de0692028c1310b36043c2d180d10102329c2a4402d9d62223c0a585551daa3ecc07e4029800200a469a802d1a6210dc2b38d36805b34d40168d2f088a34e2016c3df035900a60138001005234c42cd8cd101da039c16a8b5d009a3674697844d1a7100a6000859b083200a40b2814b01ce14ea014c4190a660192000c5670b36009c2d180190a1630cc2ca90d5005a019c0cc80010aaa01440314001986643542d185950a16009c2cd802d00ce066479a80190052304c02889750a9a1bfc6348001011e07d40bd400180aa304c05a815700021254262867f003a3cf41fd405180aa304c1f983df08563ac4260841300a2020450980911e7a1eec220844281232fac51488c4805330cc86a850b0b46009c2ca802d00ce066479a80190052055c0a9809107be104c5be83ee8123153437f8c69075a000408c80ed08ae0ec41ba842080030eb4000858b023900a661985950ede142c2d180270b3600b40338f35011e31ac5ba8151206e) (ReplayFast.packedGroup 6 0xb40278cde80bf3edc15b8f0e80af0b84023c047137e01c42cd8087008e01c44fc801911ea248c504805f00ae26b202fc04700e2021c00c837302a2007432f805f1409021e0388a0d117e166c4fc4071800a01c416d889080e3013c1a5859f1515011e17d8071008e157c2cd89de80e30bec1aa804796d6005c17d8a0c805337340388047005227da023c071010e1cc401089ed13ea011c03840d99962031a043c071010e036456289f5008f167c02340d993ea03641d780f0805300a44fa40f193ea03dc038408793e627d407880870462199c08189f4810f27d4043807081ef27dc014c5a3005103be24e813b054a35ba06cc66713e903464418289059e0c04041c65d0db50206344868f01dd01c603880f713e901c60788071111a365c4ed407181a2001403885d3010602044be810b134a2602040c0d90b4202041188071021627cc333810281ef3434038cdcd13d601c44fa40c18b420002038c0d9018201c408380f680e301c400e40f7917e27da06cc0d113d903066e6888d13e601c44dd89eb13ea07bc1874071a0b601c44fa409786ae0d42038c01713ee2abc82d8071012e2b540688ac4812f01c404b80d10182029c5e3865f1581030600b83af13ed01c60388097a0b627d2038c01713ee03044f98097021622344f588f100e2272a060c9f3002e27dc385810b0182029c06c89ea81e300144a140718ac2137465783711ee9015e00e805700e20072071c65d0cce284a06ec5211f45034e0278fd4819b0e540cf40cb83b60d4a061c105128903063028625093e38f203acf7d0462055403a40ad8e220ba40b08a12814b025c328813d00c300240bc8d68809f026401480c1009e018438c8005015a029406889f8814b1c7406180a511a6368415e40c381a2251a060c0611516013c1798ca11ad1013e38c80c10c06026435a812d17ca1b0c1f380c3055205ac129804e8187026402f8711018300a4030800501a22bca059c3430f3d00a62d28061016600140148231151602564b08094805305642cc8061016603040148667158a2b7455081d70ab9021e2d2815880cf0a8c04382d30ece0c841258066810f021c045806780ce063c0c6841081830184014829c816706f404c40ad8d4a04ca054c945191a26aa04ace91129901a61918ed7165501862cf859d000a018404a8099015201a4390817111c101a6002810b129a1814040823100d2196c0c583f311ca2594069887c8153034404c80810462001400b88e312b621ec4b182d706020c2c855894c812b020404c823102e2068c0548095020502a62af8bdb010101862c9871901320184056915d0d4a1d1c2e181010b3a139c0598a2c814b034413e4061847a034400b8005013201844a389df08d609b45964099802e007204ac65f0cce2aa202ec023206500c637d86ff164e1d043ed4023874220cc1d082090402268400f80310dfe1cfc77283db0332008c5d882ac80630e844c38749039609d200fc01f04121f2c0668030803f0dac00f40378d32220201aca39046e255a00fc037003e1e6429e80350509007e00f831f0fce0e8c1e2803781c6061a00fc017205a284c07b8669000a0edc00f8035220a376401b805d050a00fc0218c2504b6088406582131b6e3c5c31a405d8462087c42a884b1e2e24c4591893a806f3764143827f1ae200fc42a8c250daa36da01ac32b030d007e07b902d01e1005e00b823d003e167400f80350b4217a201ac017003e169438c805d006a0e844c3874903263b941a283b2806b005c01a814f000a007c2d283690c0a0fd417e4035802e090c00b801f006a029428a8c70806b005c3028719000a1c1c1a3818706d6082403680fe803f1c6400b805d000a056404a801f0c0a08542c4825d1d621c1c85f82231ed5007e01b859b006e02540538719003e170405480c1041a00d200fc017006e042c3f28037013220e400b81590186094c00f40c3806e16f40538035806a17da00fc037002e400404c83a5003e056441c83d304d6180c640908d0c4902661458037802e00dc04c81590c06029c0028231020604c204cc719002e00140ac8243012a094c01b80c30a1a1c1c1a381ff0446029c3928559174a11ca01bc05d002e056404a80370e32001404c40c3802e029c0ac82310e3a0014081823a8133181410a825d1905025600b81590e320e844c38749012a026408987d7036a081413a4099802e056404a871907421d244c3805d000a064c772899d1dd60d142d38b131ad1025638c83a10e9202a44c3801700ba02642e181cb0326030c4ce820f0369005e04a82fb002e0cfc05380dd0402003c1b5817f224a0bc206ec5a3002d02a63a584d10e9102562cf8017802e1c7404a80f105f609f204ac09501520c9c81380d7098a42ac06e8123216a0e9457f8c7909ea02042328e6c8247025406b863b024503761d08809206603745804095827e02540d783310339025638e82fb002e025209fc01702a604fc38e8776827f0bec00b82f10e3a00142ac813f0e32142c09085a10101054e17d8017142a1c8438e80a7215603c200bc15702a6033402e815d0d6a057c1d081691dee170c00b415f85f6057435a815702a6057c27889ad051a16f41bb415f8e3a112a0aed00102a5055e5a4815383120bec0ab83a100be054a0abc71705f61d2435a8153814e05461aa872481b3)))) (q (q (ReplayFast.packedGroup 6 0xe840119033023e2612047cdcd011d036e0cc850f02123bca047c0e71d32085402780db01da023c1118659214637c206dc4eb00c2036a073c06109d6039c06dc6b11f6641ea047ce991b9a023a063c22902cd02966e680a5037a013a055c005031d02960a180a5000a063c74c82150bfe1c6406d8130814b19a409c82231d32085432c80191f3605ea050c3370285024674c821b214e1bec309816681173a643cc889680c3068c17a804f0216088c4cb8061042a01a632c8df080c3013c0028593200200a434480610b3a3794032c1c7046e0722030c997042a19642c980290b361c642de828b0c2e167c013859d0866107c09b840f0fd9009e01385a1004e018414c80c700010186013822f05320194000865100c1019614c8cd9042a01bc11880a51bc2088a013c22f113e03a411780a107220a64118808b07520e9c38c8027009e031c0348064811703a411780a10722022c0558cd9042a088c2fd82310122083430f40918446336410a870f0bf608c430f8739001a1a2434b87db00521c0c048408b81420a64118800501d208bc1c8804f018e01940458215047605f40c88029045a2bec0d7815d0d2a317a11dc04f071a0cd46e581dd869a04ea045c299072202840748231009e031c0328599045e0a641c880a101d208c402780c700ca07a4014808b02fa077411d8363060208b457d83bb036d08b64ee807102a1022e14c8391014203a4118804f018e0194117822d071a08f40458a7483d30d1418e4065844601943b681e8847b0a6450d8429048e0df211dc49b05fe2f3a074c0050b4a08bc07483bf044503a62cb8029045e028414c80e9009e336410a83910cb217ec30b861b080208ec4ee40e981420e4433480e8845f0c8c11741e983d22772117c2a3009e0a24063822f044503a62cb80290532031c2d08223047625144ee801501d108ee1118ddd03d326e478080fe80cb01941de81b681430c8c0f4859f01421efc37541e98646042c111859d03d20a24151804f045f39d4372422d86461bac17586e4844f014c02740c383de030a112c7110429005600a912881a700540694223802a282a040c015010100d600a8034806f005401b4075802a01d2056c0150159014600a8050844300541474065802a019210fc0150739086600a83c0830700540c14215802a284a109c0150861083e00a83d4841b00541af4209802a0d9a103c0151975081600a8990801b005400641ff802a08b2020c015008104de00a813683fb005436241fb802a1e6a0fac01505bd00ce00a803283d7005479e41e3802a293a0f0c0151445076e00a8a5483af005452c41cf802a29920e5c01513ad072600a8908838f00544b541b7802a291a0dac015150d06be00a8a70835b005441d41a5802a22aa0cec0151189066e00a88da832f00544374195802a25720c9c01512ad063e00a894e831700544bb417f802a271a0bdc01513cd05e600a891682df005449d416d802a24a20b4c0151209059600a893c82c700545764161802a28020afc0151631057600a8a8882b300545214157802a2bc20a9c0151441054600a8ab8829f0054512414d802a24020a4c0151481050e00a89b4827f0054515413d802a20d209dc015134d04c600a88fc825b005450e4123802a228a08ec0151139041e00a88dc820b00544744103802a2202080c015113103fe00a88b2813f005455a4057802a211a027c015143100b62ad809e802f171c0144015802e00b402b814f046200547488a8b009e03fa02bc015032a015a027c015005a04040278bdb00b6040c1f98ad30051040e2cb81588203157c02740ff80ae08c42298014809f013c4f4802d02161c2c4d289e4802b013c00a800512a1005600a8005155e253207bc7070392002c828800b0546163a078d031005103be0fe823e81cb165401440d3943a28644b889d6819f07940cf40c3920e354a053c0230911027600f841c80770dac01d800f095e1c641d283a301ca1e2a04ac599005101c62d685771181010e4ac811c803b164c014401780ae01c413b8043000a00b4067801d0c0a143412685a1228635a47318b130962025400b86050086165404e849d079a0f4c50d8797049d0256067802d003a01c402b8e630962093400286051ad22c4c2d1806d22861684021850d0b3602542ac8595013a050c108814502e90076053801d002a166c02b8231000a0dac2d084f71c42040c06140cf80ae090c016409d8c0a03ba04ac01500ae08c4002809480e316840384087828a152c18d407180e200b402b8087080e0dac89e8c7080e3159c016801d002a166c27b8057010e101c31180710c02052404c8bc5061a0b1c20d85b1082a033c6b740999d9e19042638be4810f166c00a84f70ace1122038c05704a600b202bc02d029e1c9401680570c0a0fd40a783af0abe013c4f44057813200b40a78f45225d011e2cb8028802b00b4085801515163184016880f008e00b408580151516034a00ac02d019e00b402b801d0c0a203c204814d005a015c00e871d00e23bfc00a880f1ad2011c30281490f32398c638891f0a1a042c50d87070962159c0a285951e1215545f6809c80e3203c30284091cc631c43cc80150042042c635812f0ace05145ef40578b4200b40858c371c7a13147d48308808f090c12682530c0a43bc237897302d500b602b80470cca) (ReplayFast.packedGroup 6 0x84096803f0102181406c830b101e08c41298243057e0a240f4868514c635a2040c0671c2d00860178021007f168c0338005012a00bc2cf811301b2088c0bd803f0166020430f82370155020637a8081025102ce0bd80050b4a088c0598204825304ec11b81dc807f167c11180d9007e251202ec59f0b460172093c66303a903e6002819481eb203c11140d980ce04c2069c3ff1a9d02ce033803f026102062fc86ed02b501ae6a8817880bb05ec0b0809500ce00bc089836b04020f3c1c881530b5a340c1b0842308b20d6a01fc2370802229201cc73902bd00be04a80670b3e044c01c845900d61c0c342828900ba034c03380230b3e168c089803908b201ac38186850512017433f80b3070a020435e86bb0e321c148a783350b4a037c0468023034213dc0ff81f701b200fc2f185dd0ae633b45ac8cfb005e0ee429289b881bf156c0bd40d9800a1c640dd810f0e9616a42ee834f151902062cf80230d0a0a2433f86bd0d12023418087eb1d6a16940dd80d3021e35a41f981ff0a4e1b7404f405d80ce167c08984590e0619fc35d8719130e169402e85cf09f901ae040806b01b2169402e40d980ce167c08980810512008c2d2807101a503460b481d70e4e0652059c16302da22840ed4071826204b40388160810300e422c80670102167c089802308360502035c03908b2019c2cf87190226008c153806b06663ad406f85a501a206ec059867f0e6a049c07c40b3851219e405940d180ce167c2d181130552023438c817d196a2de2059c0d30a5635a2035c8f90e32019c2cf8113074204a4403403981a2019c2d1808d0102167c0028719022619a401185750b52261c2bd817d01660e2c1c6821d066a1c0c01c86810d121aec2d287c101b204144a68945032a071c07a806a81b305041f0895281a3020410d80670b4602342cf87190226008c2ba85a9130e034406c80250c2219fc0ab83ed042a101482784f703fe39f473586371b49055e033828901a505061118215025a087c59140d98b3e168c033808d0aea16a438c898702260aa414487470cf2034c0a08b2481a7008c098821f025a3a240bf40d18e320204011878f0e8d02062cf85a30e32019c089910d058e116404a808d0aea16a40408b6d06fe3f72040c067012a167c08982c70e321694040408d8a0a05ea040cbc50f8101c60bf80f50395019e2d2859f00e202041d0839100ce008c06885a3012a088c04681af039e04dc0c2408d88be02340eb81db1372031e20187f8811b117c796808d02c600341dd86d31f31023622f808d0476010404f83bd0bae2cba046c3ff0ff1020603880810b4a029a040c07109b6034411180670bfa396c068822300ce17f4038838b070e05f406386ff01023cec3a587490b521a246f580d8810301c40118301070e1bfc1c580c7031a0344111806706260c845ab874f0d8208542d2822f016e06d2033c07100ce013a038c59f012a054c0388081011a0a8c602838b0e060e4401387db02c61a241b0408d8b4a01c40688223009e0234013823d0bfa1eaa046c12d010316940a980d104460204027868d011a37940d7408d809e25c40e5408182a601c4151838b01020e441b0816080e305840a9808d00e21694069407182a605f40388f490d12317a038c15302fa0e44038408d82fa054c2d2808d035e16b406cc5a31e06073a046c02702a602340278f490d12317c0b0408d88be2dbc57d808c81a332c42d280d9009e034404a823f0b4608b40af815702ba117c3fc83f31e9e3dbc10a422d809e1c4410a81f50bfe22c4600822c847f1c4404a80d101b232c402785a5042a07d48a4823e845b0574387822c847f17fc0ae870f0cde0a242cd822d839e08b4282839110ce1be2116cf1b02b9034611680950e3203444c3422d996203640278095049a03442d2822d047b117c0e5422d8e2208542d2822d1e9e06d2116c711042a207c1449149059e0c0411640d18b46089406c85a91962013c068845f1e9e08ee685809e81a332c402780d90b4a06d434580d0845f2d5c8a4822d8d121a2c48a81d681a3169406c81b50e2209340688214845308c42ec821e844f2c8c10a4219869e0d4c0f6812d02a61bd419a86f1046201cc113420d8802088a0f6c0a1069d06f676981bc83bf04ec08a8106837b166c2cf80050441068e14c8000833332bc0b6419186020c8c18f821882cf085432c82228273071c41381c8826b43bc10a41339eb2085208fcee7044504262b885a681db15c42e840298b2200a2074c4750051039e2c3802881c3161401440db8afe00a206bc5c50051031e0c88028817b144401440ad86da02b204cc099173d01ee011807a815f1a2c2c99149005101ae0e3821500462534111806b1a9e02bc102859b128902e63878214814b008c01040919dce013a047cc030445022e066811c80d3065c0f7816880c3071c19e81c88047029438c80230dd623bc1978b570e8e1d2c1d486b08047023c0118e9900c2086c04881130e32059c0638343011601a41c6858501b5023e0118e99011e1bfc17f82e6811f035c0118e9902661b8410d80b9059d008e4a4802280d30ea405e8ef703be343a011c0230e3223ba011ce9900c213ac01180e7011e04d40748fbf01c20b541188dcd042a013c034822281d33a644c4850903da009c3a640e7a15609840768b388047)) (q (ReplayFast.packedGroup 6 0x40bd8353045234f2015c131008202ac026802b009d01361a9804b846208dc07a4049802e2cfa022c1cf022a0692020c0ab0002060a01cc1df02a100ae01580038dea0cd4378800280570d3c055400380e6054a000c5a10aca000c11180010cc604b42b280030002059c072859b044605840e583ff09ba2b64040848a8003159401c800301820004020810f0aca00ac653818e8083159400082310006088c3d181248073000411885650006088c28580050ace048438d8c8b042900960b784e302d9000601280010aca166c2d081fe804b15940018223000a009401c83ff0b4204e201cc00109a6001401280390aca000c3108222804b15940128003018100e62b280030446168403283ff1f323d640278be10429009600084d31c79000600285a10aca000c000859b09ee068c111813907fe00940878c43031d00962b2800304463e64027812501ca0b247ac813480031684000400b831e0c7c10c400181ca000c00081b30ace39cc74080fd087e0f842098045177100060028e7d0aca072c2b38e810b46002c0128d8d0aca000c11183ff1cc20f7c739843f1772158c01c8ccb000100e62d185671d0239cc21f8bb90ac631242b280030446142c0288237032e00e464a814b05ba04ca005c56700061594111800b1cc20ffc0e5400b8b463a04001859b0aca14cc86a8413192a01140258bb9189210fc7398039033a01040f3800a808305cc2a380588017358c0058d110ae6178201cc1a9034e358c688800b83a6436a001c0410ace049420680030c4e0acc42d40038082049420385670a1600e400184990a9d000e2b280410b42166c02684f703fe0494072840d080e002c3cc85a300ae093479c8c490072335431185670a1639f4001804f17ca106c17c8d6f14361e740b58a3b01320a52001c0f308c2117c0d281b5035e07242fa86df060a01e400185e080730514638400b801609dc02081250b4615940268623080e159c2cd850b00da450c638814502ea018c05f8c13079a0e4402485550a9e154488a83d709721c2410a81f50cba00e2024c041024a0fcc2b285670b36168402681ff0b9a0122031c04101ca04942b385a30b36142c03181d904220b2c076400b808204942d185a1049a1594026840707e6159c2cd81ff0a1631c40a2913d02e60dac0f38c130202018c794800a80af010409285650ace166c2d0804d03fe13dc02b806b0c46450c639406b8ace189c1598c2280af2cec64984551929013602081250a5a10347318023008216842cd80e5009a188c09780570e361ab403580ed03b24122035c59b1cc60394026850b0aa2021c2a64057808216842cd8e63081a03942b2804d0c4604bc05281b900ae05cc0bb855501d607641e486ea80af166c731840d01ca01340a28e6318e101360118f450c4e06e430482b3183225d4762814701d901262b2850b0b52134406b84cd09920b745f2804f15b2084a020c533008218ac1f186090961010602080fb0a66013463740418a5e14cc60c862480331c5c10a400980320024111805d0092081c04f80411b15012602e8049034a073c0e48b4d00aa053a024c05d00d6012402b822680d7065c45e817880af08cc11c823100ba19a402482150cc6353c0f9831107f2003407f8057003a044408687bd05262ddc09f81d10505012616387cb0fc211642d480db00d60f7409f4019836e017409180050012088c00c8169046e034416182bb042900660db805d024600241118019117a26e2004c0ab00920024038400b833206ba004c0490c0a017400c8109015244e4004800b01d20912054c05d0092006408487190c0a02cc05e801717761d1c01483350cf6367c05440318062033a024c59b003a02d4024808d01710126002860500ba1c640e6812303c606dc0f0838300921e440b440b9815602d42cd8719003a02e402e809b019e036608e8115027d033e30280f718ba002204dc605069e0d4c19a823101ee016c04d813e817302ac002860500ba166c38c81cd009202e40da819b040e1e440b740b980ba00142cd86050e32073405c874b0722354409840b980ba012400e859b0c0a16a42f3857508b2106c14488a10392065c0bc82091912369a05ac00504d2063a059d15501c21d2c3af87068153016c16982cf06423fe2035c3dd0af2060407f405d8166167c2d1800500ba008c38c80d90152062c4dc89dd013e02e40f280cf00d502a604a859f004202a400280b300ba008c1ee8d0b08b2013c163821501ba02d40b182310fde03d206ec05d012a001405483dd08b202cc685804f058e085406c836f009e008c0c78f7d01ba08c440782231a9e04b206cc0950b3e168c01080a9000a02cc02e8719004607840c9813d135604fc0a48f0307ba111c854830708b603540df81190f5a07b202ec153012a02a4059802103d6017205cc9dd09c2027a059c5a50395017639d80b90e761bbc02e408188b20202054c0050b3e025406c80b30b5a00844d581db072a251405483bb033e3df415b816c81b316a401085a5000a008c38c874b072203640e3814f036e06d46a8819f039103662d487190e960e44002802301b2168c04a80df1ee205ea06cc59f0042076c4d5894502c635440cf816c8167167c2d180950b4a05740a88abb1ee10206877804e80bb3a6c2ba873d0d12441c027403f8ab60de2010c05d02fe) (q (ReplayFast.packedGroup 6 0x460028015032a008c00f8169003607840088015003e05a44dc85a5003a06da00fc05d000a00540ca82b51372048c5a6800703c1005602e8014803b0fcc201808e802b00a4015802707e60054002818f003e10042ad82230c5a08c443a8007022a007200fc023000e007a00ec023020e047400e833700bd009e013802a802b00144a280151f46001c4d5402b80520014011815101fe062c08d8007027d00a600280230036063c0148151027e046c07f40298046006c002818f005200ac06c80cb023900ae002818f1f46008c002802b031d00a6011801b000a063c0148fa30057033401c40299356009e085820c803f05340b4816d02ca01a4618401d9efa03641a94019808e0022007c59d001100362d280098012003418180230002003c04f8005129a009c5a6819a801f002400680270156003c00f8187064a0f441c883811ef9003e0078223001a013c00bc0b703120852007c00d005602b40064009800a063c013800f003200a4027800902aa0a3410a8b77002e0dda004c029009e002400c80270002174c0118731039205e4019801c8053009c000800f066e00a470c81788053009c000833702f604548718237012e088a00cc023001e00040d082071f46009a007c00d004e0dcc0078019034a0724100836b007600a41e7400f804e0dcc38c800d0046066c0b7800f00761d2c014cb99009d00660068019032e00a4015c33f009d00a601387190cd240441c8804d002e1d2a00cc00d0012138400781f9102241ea006c001001900460f18fa2801b02ac01380090ba61cc4006802303fe00440278019003a037c4dc891100ba03fa00ec51f0ab60ff47248e8b0a522eac3fc84910a46071406485a9022e116422e85b50a061fa4014876b02fa41a403e4019836e073c2ad8019003a197410a871100ea072200ece8d0f6608940e44019844604dc33187f48023009c13480090ba6008c0ff84f7001a088c20781370cc63982006c02302590026011800902c60a2c1c8801d000a2534013859f06ca066a004c01900120c0c00c8009000a063c0138b4900823e8a004c0190012013c006801d0022088c017805d000a071c01580268023009c002859f0022071c015cfa300020112008c04f015e0892006c005004e25147be8231001a00441118f4501c50046006802303f900360028945004e3df4004804f004600447cc80010019004611882231e8a08543458010803300240278027000a010c00c894502da012403a82228033009c02780ab003207247d18001021e007422f808d04123a54101817d037601dc0154019815600740278027051a3e7c808839100323a5c33881ad036e11841c982c10f4208d4659404380a200240218027000a25147d1809501ca0052028c009008605b402681ae80331a2434580190e910136027845f004e0a340aa8de91d2e085437986890f9d010e0138005009e0074026828d0086071c2cf822b0205010e0218026809b06f401380051f460412024c94521fa05b2020c001002900460ff8010801300140c7804100920ad401180010011012604e8040808706f47d14041815605840208269004d0106002822302e2085433180d300c1009e0138031800e050a015c4df0919009e0158027029e008c0278031135605242708041042a294434587b305121b743318301044609346018451059901060118149009e1c4411183ff0cc63e62018c0230292007422f8f4f042a1c444868222804f029c0008067004e007438c8023039605840188d61020204b40bf8911017a005c67f403180ce00740b08005031e060c033817f02022e0c05e80170081009e0138067021100be22f890c804f013c0e5845f20021a247969149004d00ae15a8023000a010c0c7807b000200ac2e98008805700bc002818f0062088c0248663005501260178005031e01ec011819b03ae015404f40438002053c002819300861c6409f8505009226ac2cf80d90136246c1114049827e008c0a78149023e100c3f787f90c7a0852021cee70446010c0a7804d009208540f98001027d01361118043029e00744d5802302920b1c22c8001018e04fa024c02303f5010e111801d004602540158663025900ae002818f044607541188053060206440e581f102c1009e11282228037001401380bd0036000c013801d00020584033810100ce063c06f80430bbe07bc01540439372078c5af404182fa00a2015c5a9017600a40be81ab02f5009e002802702fa006c0278067031e0004110802b0b3a05840a985ad12bd00ae5aa8e950395009e000800300ce009c3ea818f07120cd4110834e8037000c013806705461eec7a48b2707160d1400d802b016203bc19189b280573d2435380a3109a00ac3b3401b8d4e0a8c167806f018a0ca4073809300361f02015c2a3070e0d141c587bb0162021486d80e91435000e0028003000205ea001c067031e040408a834f025a05fc0018055009d001e01080070b3a00ac003810b044602ac1a48001039608840bd821f0806105c1a840078056010471e8c37098a0cb40034041800202ac1a48221020205840bf80c3026100ae09681310082054c00080ab00560404021800102f621e4111404386920884653817f06163d1410a868f010501060158041026204040b088a702fd01061458391026235440bf402b808202ac01580430092) (ReplayFast.packedGroup 5 0x1b9a0004055800b00060cfc007800d000e0534001831f002226ac002813f0012047406c8159002a08c466580770362079c1b583cb072232dc009400b8006003c0068007029a0014027831f015a088c0058159002a424c705400b80060014003800d001e053402780ad002e088a003c00903060064001800706920014367800a8033001c004829f0005003e15a800e802b003409f800918760472008c0031692003e018800d82f600245a681008013003400280090b3e019c00885a50012001436780030b3e0054111831f056a0edc331800f026e103c0ff84f70dbe0dac10082331f32353406a863503820f2a00ac003000a02b404840098b3e002400d817a801300640278015000a1b3c00480750049006e0b080090042006400d86030ab618941f98b2f0129006e00286cf042a07d4177820e803300241ab8f7d002b00140108011827e26ac0ac84e3007e0252004c009001f001409382228013167c1118237000a05e4016816c800b00141b58002800b04b41578003802204b40bf805d000602ac0c18352800700140bd805d0156000c1188009000e08c41a4800f169a369c0a683f300b600d2007c107023a2f5c0cb4009800a02ac02e801b0012022c0834009815605ec08a80031b160fcc02d820c800b017400280ab00060024240873102f6003c0cb830b1aa21e840258f7d0029003e0048003001e02243f0842f046208545918222801f001402e80ab0692060c01b4005800602ac0bd81151b4e3e8c1f983531c3208c402d82230876001402a80a0800b001c0a64003815605ec00180050a0a0062002c00f0009004e10a8711005a088a007c05d022a0402002c0030a4a003c548400380ba000c002819503c6008c7d181e08007017400e8003004602ac027801f004e1a340094027969a0562009c11506a6009c1ca8397027a38646d3811121e604ac37a803d0cda0f643ac80131e963f1466986f1106e2cdc39b40278e721bc470c401f809e041c08e81a504a2011a001c1510022000a00ec011003a0544001c003027e00144dc805d01fe046c0c5401d809e01740a9868d003a008c09e811d000a064c70c80d91876369c08886f70672007c095803d07ee043436e87bd042d008e0088002803f149c1a786f50ea1000e0018006803b01740a9801d02462d3407c401d809e1a341ca885f124a082c39e86f108b216a4840817d01e100560e18353057e0b1408b82e3019201fc1cd87cd0ed10046002818f00223df40088373004607ac00a817f191a0eec15b81308023017400a80070022007409f40158046006c00a8142803b369c08e401582fe008c00d81eb033d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34040 : (runProg 6 (evenMask 217) (s34040,get4 s34040 0) p34040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h46 h54 h58 h61 h64 h69 h76 h84 h91 h94 h100 h107 h110 h116
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s34040 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z796 76),(R (R Z5492 u27 27) u91 91),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u36 Z1726 36),Z6943,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u57 Z2521 57),(R Z7741 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z270,Z4950,Z270,Z270⟩,⟨(R (R u84 Z1019 84) u116 116),Z5746,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1924,Z7153,Z1924,Z1924⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7844 u116 116),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),Z5233,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1182,Z5860,Z1182,Z1182⟩,⟨(R Z2082 u100 100),(R Z7375 u116 116),(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u121 Z2961 121)⟩,⟨⟨Z609,Z5394,Z609,Z609⟩,⟨Z1485,(R Z6841 u28 28),Z1485,Z1485⟩,⟨(R u110 Z2325 110),Z7547,(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4331 u27 27) u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z843 65),(R (R Z5508 u27 27) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1777,(R Z6995 u28 28),Z1777,Z1777⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z7761 u28 28) u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z306 7),Z4986,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1056,Z5776,Z1056,Z1056⟩,⟨Z1963,Z7193,Z1963,Z1963⟩,Z2851⟩,⟨⟨(R u76 Z470 76),Z5291,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u84 Z1220 84),Z6716,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2151,Z7427,Z2151,Z2151⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z652,Z5414,Z652,Z652⟩,⟨Z1583,Z6863,Z1583,Z1583⟩,⟨(R u126 (R u110 Z2391 110) 126),Z7614,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4562,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z892 84),Z5584,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u36 Z1828 36),Z7023,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2656,Z7784,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z332 71),Z5038,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5823,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2010 71),(R Z7270 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2869⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R (R Z5317 u27 27) u91 91),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u121 Z1271 121),(R Z6746 u116 116),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u107 Z2224 107),Z7456,(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3255⟩,⟨⟨(R u7 Z710 7),(R (R Z5438 u27 27) u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6884,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2435,Z7659,Z2435,Z2435⟩,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4707,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z942 u20 20) u27 27),Z5713,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1885,Z7076,Z1885,Z1885⟩,⟨Z2677,(R Z7810 u116 116),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z364 71),Z5198,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1141 7),Z5842,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2044,Z7302,Z2044,Z2044⟩,Z2914⟩,⟨⟨(R u76 Z585 76),Z5366,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1340 u94 94) u122 122),Z6786,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u36 Z2259 36),Z7478,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3352⟩,⟨⟨(R u71 Z748 71),(R (R Z5468 u27 27) u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),Z6900,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7706,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4062 u27 27) u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z801 76),(R (R Z5496 u27 27) u91 91),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1755,Z6959,Z1755,Z1755⟩,⟨(R u121 Z2542 121),(R (R Z7746 u28 28) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z289,(R (R Z4955 u27 27) u91 91),Z289,Z289⟩,⟨Z1023,Z5752,Z1023,Z1023⟩,⟨Z1937,Z7158,Z1937,Z1937⟩,Z2825⟩,⟨⟨(R u65 Z430 65),Z5266,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1196,Z5864,Z1196,Z1196⟩,⟨(R u57 Z2100 57),Z7384,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3018⟩,⟨⟨Z623,Z5401,Z623,Z623⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6845 u28 28),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2332,(R Z7555 u116 116),Z2332,Z2332⟩,Z3425⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4347 u27 27) u91 91),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z851 65),Z5547,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1805 107),Z7003,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7769,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z315 7),Z5008,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1067,Z5780,Z1067,Z1067⟩,⟨Z1977,Z7209,Z1977,Z1977⟩,Z2855⟩,⟨⟨(R u76 Z478 76),Z5296,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1224,Z6726,Z1224,Z1224⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7438,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨Z663,(R (R Z5421 u27 27) u91 91),Z663,Z663⟩,⟨Z1595,(R Z6867 u116 116),Z1595,Z1595⟩,⟨Z2401,Z7620,Z2401,Z2401⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4582,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z901 84),Z5610,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u36 Z1832 36),(R Z7029 u116 116),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R Z2660 u116 116),Z7788,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z336 7),Z5043,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1105,Z5827,Z1105,Z1105⟩,⟨(R u71 Z2018 71),Z7275,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2875⟩,⟨⟨(R u76 Z573 76),(R (R Z5322 u27 27) u91 91),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1288,Z6758,Z1288,Z1288⟩,⟨(R u107 Z2234 107),Z7461,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u7 Z719 7),(R (R Z5454 u27 27) u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1649,Z6888,Z1649,Z1649⟩,⟨Z2441,Z7668,Z2441,Z2441⟩,Z3548⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4927,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z997 84),Z5730,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1897,Z7112,Z1897,Z1897⟩,⟨Z2719,(R Z7817 u116 116),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z368 71),Z5206,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1148 7),Z5848,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2058,Z7337,Z2058,Z2058⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R u76 Z589 76),Z5370,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u84 Z1435 84),Z6799,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u107 Z2274 107),Z7495,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3372⟩,⟨⟨Z761,(R (R Z5472 u27 27) u91 91),Z761,Z761⟩,⟨(R u65 Z1700 65),(R Z6922 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2485,Z7718,Z2485,Z2485⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4114,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z808,(R (R Z5500 u27 27) u91 91),Z808,Z808⟩,⟨(R Z1760 u100 100),Z6970,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2550 121),(R Z7751 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4960 u27 27) u91 91),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1044,Z5767,Z1044,Z1044⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z7162,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,Z2831⟩,⟨⟨Z446,Z5271,Z446,Z446⟩,⟨(R Z1207 u20 20),Z5868,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7390 u116 116),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u121 Z3045 121)⟩,⟨⟨Z635,Z5405,Z635,Z635⟩,⟨Z1553,Z6850,Z1553,Z1553⟩,⟨(R Z2347 u125 125),Z7572,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4367 u27 27) u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z864,Z5570,Z864,Z864⟩,⟨(R u36 Z1820 36),Z7009,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2619,(R Z7774 u116 116),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z320 71),Z5016,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1074 u69 69),Z5784,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1987 7),Z7242,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2859⟩,⟨⟨(R u76 Z482 76),Z5301,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1228,Z6735,Z1228,Z1228⟩,⟨Z2177,(R Z7446 u28 28),Z2177,Z2177⟩,Z3211⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z5427 u27 27) u91 91),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1603,Z6871,Z1603,Z1603⟩,⟨Z2425,Z7636,Z2425,Z2425⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4654,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z905 84),Z5616,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u36 Z1836 36),(R Z7058 u28 28),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2664 u116 116),(R Z7794 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z340 7),Z5047,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5833,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2023 71),(R Z7281 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2884⟩,⟨⟨(R u76 Z577 76),(R (R Z5326 u27 27) u91 91),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6764,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u107 Z2238 107),Z7468,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3317⟩,⟨⟨(R u7 Z725 7),(R (R Z5459 u27 27) u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6892,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2451,(R Z7676 u116 116),Z2451,Z2451⟩,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4936,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1002 84),Z5736,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1905,(R Z7131 u28 28),Z1905,Z1905⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7823,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z387,(R (R Z5214 u27 27) u91 91),Z387,Z387⟩,⟨(R u71 Z1163 71),Z5852,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2071,(R Z7354 u28 28),Z2071,Z2071⟩,(R u57 Z2941 57)⟩,⟨⟨(R u76 Z593 76),Z5376,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z6813,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2295,(R (R Z7529 u28 28) u116 116),Z2295,Z2295⟩,Z3378⟩,⟨⟨(R Z779 u12 12),(R (R Z5484 u27 27) u91 91),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1706,Z6927,Z1706,Z1706⟩,⟨(R u110 Z2493 110),Z7722,(R u110 Z2493 110),(R u110 Z2493 110)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4315 u27 27) u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R (R Z5504 u27 27) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,Z6986,Z1765,Z1765⟩,⟨Z2576,(R Z7756 u28 28),Z2576,Z2576⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4964 u27 27) u91 91),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1049,Z5772,Z1049,Z1049⟩,⟨(R u110 Z1955 110),(R Z7170 u116 116),(R u110 Z1955 110),(R u110 Z1955 110)⟩,Z2847⟩,⟨⟨(R Z461 u12 12),Z5276,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u84 Z1213 84),Z5872,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2128 121),(R Z7409 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R Z647 u69 69),Z5409,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1574 u27 27),Z6856,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z7597,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4535,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z884,Z5575,Z884,Z884⟩,⟨(R u36 Z1824 36),Z7017,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2632,Z7778,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z328 71),Z5034,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1079,Z5788,Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z7259,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2864⟩,⟨⟨Z493,Z5309,Z493,Z493⟩,⟨(R u57 Z1244 57),Z6742,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2220 107),(R (R Z7451 u28 28) u116 116),(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨(R u110 Z696 110),(R (R Z5433 u27 27) u91 91),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1614,(R Z6876 u116 116),Z1614,Z1614⟩,⟨Z2430,Z7652,Z2430,Z2430⟩,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4691,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z910,Z5650,Z910,Z910⟩,⟨Z1871,Z7063,Z1871,Z1871⟩,⟨(R u36 Z2669 36),(R Z7801 u116 116),(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u7 Z344 7),Z5053,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1132 7),Z5838,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u36 Z2036 36),(R Z7297 u28 28),(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R u76 Z581 76),Z5342,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1336 u94 94) u122 122),Z6774,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2242,Z7474,Z2242,Z2242⟩,Z3323⟩,⟨⟨(R u71 Z740 71),(R (R Z5463 u27 27) u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1666 1),Z6896,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,(R (R Z7695 u28 28) u116 116),Z2463,Z2463⟩,Z3647⟩⟩,⟨⟨⟨Z261,Z4945,Z261,Z261⟩,⟨(R u84 Z1010 84),Z5740,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1920 u69 69),Z7145,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2758,(R Z7830 u116 116),Z2758,Z2758⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z5218 u27 27) u91 91),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1171 71),Z5856,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2078 u100 100),Z7364,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u76 Z597 76),Z5381,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6823,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7537 u116 116),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3386⟩,⟨⟨(R u76 Z790 76),(R (R Z5488 u27 27) u91 91),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1718,Z6937,Z1718,Z1718⟩,⟨Z2507,(R Z7736 u28 28),Z2507,Z2507⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z797 76),(R (R Z5493 u27 27) u91 91),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1729,(R Z6944 u116 116),Z1729,Z1729⟩,⟨(R u121 Z2535 121),(R Z7742 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z271,Z4951,Z271,Z271⟩,⟨(R (R u84 Z1020 84) u116 116),Z5748,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1925,Z7154,Z1925,Z1925⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7846 u116 116),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z5237,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1184,Z5861,Z1184,Z1184⟩,⟨Z2083,Z7378,Z2083,Z2083⟩,(R u121 Z2962 121)⟩,⟨⟨Z611,Z5395,Z611,Z611⟩,⟨Z1487,(R Z6842 u28 28),Z1487,Z1487⟩,⟨(R u110 Z2326 110),Z7552,(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4339 u27 27) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),Z5519,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1791 u43 43),(R Z6996 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2596,(R Z7763 u28 28),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z309 7),Z4989,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1058,Z5777,Z1058,Z1058⟩,⟨(R u110 Z1965 110),Z7195,(R u110 Z1965 110),(R u110 Z1965 110)⟩,Z2852⟩,⟨⟨Z472,Z5293,Z472,Z472⟩,⟨(R u84 Z1221 84),Z6723,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7428,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z653,Z5415,Z653,Z653⟩,⟨Z1588,Z6864,Z1588,Z1588⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z7616 u116 116),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4563,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z894 84),Z5586,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u36 Z1829 36),Z7024,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2657,(R Z7785 u116 116),Z2657,Z2657⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5039,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5824,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2012 71),Z7272,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2872⟩,⟨⟨(R u76 Z520 76),(R (R Z5319 u27 27) u91 91),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u121 Z1279 121),Z6749,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2226 107),Z7457,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3256⟩,⟨⟨(R u7 Z713 7),(R (R Z5439 u27 27) u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1637,Z6885,Z1637,Z1637⟩,⟨Z2437,Z7661,Z2437,Z2437⟩,Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4722,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z947 84),Z5714,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1893,Z7077,Z1893,Z1893⟩,⟨(R u36 Z2678 36),Z7812,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨(R u71 Z365 71),Z5202,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1143 7),Z5844,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u36 Z2047 36),(R Z7305 u116 116),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨⟨(R u76 Z586 76),Z5367,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u84 Z1431 84),Z6787,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u107 Z2269 107),(R Z7481 u116 116),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3353⟩,⟨⟨(R u71 Z749 71),(R (R Z5469 u27 27) u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),Z6910,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7712,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4063 u27 27) u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z802 76),(R (R Z5497 u27 27) u91 91),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1757,Z6964,Z1757,Z1757⟩,⟨(R u121 Z2544 121),(R Z7748 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z290,(R (R Z4956 u27 27) u91 91),Z290,Z290⟩,⟨Z1025,Z5761,Z1025,Z1025⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7159,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z2826⟩,⟨⟨(R u65 Z431 65),Z5267,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1197,Z5865,Z1197,Z1197⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7385,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u57 Z3019 57)⟩,⟨⟨Z625,Z5402,Z625,Z625⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z6846 u28 28) u116 116),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2334,Z7556,Z2334,Z2334⟩,Z3427⟩⟩,⟨⟨⟨Z35,(R (R Z4354 u27 27) u91 91),Z35,Z35⟩,⟨(R u65 Z853 65),Z5549,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1808 107),Z7004,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7770,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z316 7),Z5010,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1070 u69 69),Z5781,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1981 7),Z7221,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2856⟩,⟨⟨(R u76 Z479 76),Z5297,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u84 Z1225 84),(R Z6729 u116 116),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2171,(R Z7442 u116 116),Z2171,Z2171⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z5424 u27 27) u91 91),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R Z1600 u91 91),Z6868,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2403,(R Z7621 u116 116),Z2403,Z2403⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4622,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z902 84),Z5611,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u36 Z1833 36),(R Z7032 u116 116),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2661 u116 116),(R Z7789 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z337 7),Z5044,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1114,Z5829,Z1114,Z1114⟩,⟨(R u71 Z2019 71),(R Z7276 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2876⟩,⟨⟨(R u76 Z574 76),(R (R Z5323 u27 27) u91 91),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1296,Z6759,Z1296,Z1296⟩,⟨(R u107 Z2235 107),Z7462,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u7 Z720 7),(R (R Z5456 u27 27) u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1653 u94 94),Z6889,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2443,Z7673,Z2443,Z2443⟩,Z3550⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4931,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z998 84),Z5732,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1900,Z7122,Z1900,Z1900⟩,⟨Z2735,Z7818,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z369 71),Z5207,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1149 7),Z5849,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2059,Z7347,Z2059,Z2059⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨(R u76 Z590 76),Z5371,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z6800,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z7506,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,Z3373⟩,⟨⟨Z768,(R (R Z5481 u27 27) u91 91),Z768,Z768⟩,⟨(R u65 Z1701 65),Z6923,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2487,Z7719,Z2487,Z2487⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4195 u27 27) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,(R (R Z5501 u27 27) u91 91),Z811,Z811⟩,⟨(R Z1761 u100 100),Z6975,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2551 121),(R (R Z7752 u28 28) u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4961 u27 27) u91 91),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1046,Z5768,Z1046,Z1046⟩,⟨Z1951,Z7163,Z1951,Z1951⟩,Z2832⟩,⟨⟨Z450,Z5272,Z450,Z450⟩,⟨(R u84 Z1209 84),Z5869,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7393 u116 116),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u121 Z3046 121)⟩,⟨⟨Z637,Z5406,Z637,Z637⟩,⟨Z1555,Z6851,Z1555,Z1555⟩,⟨(R u126 (R u110 Z2377 110) 126),Z7582,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4403,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z873,Z5572,Z873,Z873⟩,⟨(R u36 Z1821 36),Z7010,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2620,Z7775,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z321 71),Z5019,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1075 u69 69),Z5785,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u7 Z1990 7),(R Z7250 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2860⟩,⟨⟨Z483,Z5304,Z483,Z483⟩,⟨Z1232,(R Z6738 u28 28),Z1232,Z1232⟩,⟨(R u110 Z2180 110),(R Z7447 u28 28),(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3228⟩,⟨⟨(R u110 Z685 110),(R (R Z5428 u27 27) u91 91),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R Z1604 u91 91),(R Z6872 u116 116),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R Z2426 u43 43),Z7637,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3503⟩⟩,⟨⟨⟨Z88,Z4655,Z88,Z88⟩,⟨(R u84 Z906 84),Z5630,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u36 Z1837 36),Z7059,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2665,(R Z7796 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z341 7),Z5048,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5834,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2030,Z7282,Z2030,Z2030⟩,Z2885⟩,⟨⟨(R u76 Z578 76),Z5334,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6769 u28 28),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2239 107),Z7469,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3319⟩,⟨⟨(R u71 Z733 71),(R (R Z5460 u27 27) u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6893,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2454,Z7677,Z2454,Z2454⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4937 u27 27) u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1004 84),Z5737,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1909,(R Z7132 u28 28),Z1909,Z1909⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7825 u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5215 u27 27) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1165 71),Z5853,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2072,(R Z7355 u28 28),Z2072,Z2072⟩,(R u57 Z2945 57)⟩,⟨⟨(R u76 Z594 76),Z5378,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1447,Z6814,Z1447,Z1447⟩,⟨Z2310,Z7531,Z2310,Z2310⟩,Z3382⟩,⟨⟨(R Z780 u12 12),(R (R Z5485 u27 27) u91 91),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1712,(R Z6930 u116 116),Z1712,Z1712⟩,⟨(R u110 Z2495 110),(R Z7725 u116 116),(R u110 Z2495 110),(R u110 Z2495 110)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4319 u27 27) u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z825 1),(R (R Z5505 u27 27) u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u36 Z1766 36),(R Z6992 u28 28),(R u36 Z1766 36),(R u36 Z1766 36)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z7757 u28 28) u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4965 u27 27) u91 91),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1051,Z5773,Z1051,Z1051⟩,⟨Z1957,Z7173,Z1957,Z1957⟩,Z2848⟩,⟨⟨(R Z462 u12 12),Z5287,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u84 Z1215 84),Z6713,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2136,Z7416,Z2136,Z2136⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R Z649 u69 69),Z5410,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1579 u27 27),Z6858,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u126 (R u110 Z2386 110) 126),Z7599,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4545,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z885 u20 20),Z5576,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u36 Z1825 36),Z7018,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2651,(R Z7780 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z329 71),Z5035,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1082,Z5817,Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z7265,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2865⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z5310,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u57 Z1245 57),Z6743,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2221 107),Z7453,(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨(R Z699 u94 94),(R (R Z5435 u27 27) u91 91),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6878,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u107 Z2432 107),Z7654,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4695,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z915,Z5709,Z915,Z915⟩,⟨Z1873,(R Z7072 u28 28),Z1873,Z1873⟩,⟨Z2671,Z7804,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z361 71),Z5054,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1135 7),Z5839,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2038,Z7298,Z2038,Z2038⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u76 Z582 76),Z5346,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z6777 u116 116),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u36 Z2253 36),Z7475,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3325⟩,⟨⟨(R u71 Z742 71),(R (R Z5465 u27 27) u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),Z6897,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2472,Z7697,Z2472,Z2472⟩,Z3649⟩⟩,⟨⟨⟨Z267,Z4946,Z267,Z267⟩,⟨(R u84 Z1013 84),Z5741,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1921 u69 69),Z7146,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2761,Z7833,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5219 u27 27) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1172 71),Z5857,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2079 u100 100),Z7365,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u76 Z598 76),Z5390,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6832,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7538,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3388⟩,⟨⟨(R u76 Z791 76),(R (R Z5489 u27 27) u91 91),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1720,Z6939,Z1720,Z1720⟩,⟨(R u57 Z2509 57),(R Z7737 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3931,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z798,(R (R Z5494 u27 27) u91 91),Z798,Z798⟩,⟨Z1744,Z6953,Z1744,Z1744⟩,⟨(R u121 Z2538 121),(R Z7743 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z285,(R (R Z4952 u27 27) u91 91),Z285,Z285⟩,⟨(R (R u84 Z1021 84) u116 116),Z5749,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1928,Z7155,Z1928,Z1928⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7849 u116 116),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),Z5245,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1186,Z5862,Z1186,Z1186⟩,⟨(R u57 Z2089 57),(R Z7381 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2963 121)⟩,⟨⟨Z620,Z5397,Z620,Z620⟩,⟨Z1490,(R Z6843 u28 28),Z1490,Z1490⟩,⟨(R u110 Z2328 110),Z7553,(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4343 u27 27) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z847 65),Z5540,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1802 107),(R (R Z6999 u28 28) u116 116),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z7764 u28 28) u116 116),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z310 7),Z5006,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1062,Z5778,Z1062,Z1062⟩,⟨(R u110 Z1968 110),Z7196,(R u110 Z1968 110),(R u110 Z1968 110)⟩,Z2853⟩,⟨⟨Z476,Z5294,Z476,Z476⟩,⟨Z1222,Z6724,Z1222,Z1222⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7432 u116 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z654,Z5416,Z654,Z654⟩,⟨Z1589,Z6865,Z1589,Z1589⟩,⟨(R u126 (R u110 Z2394 110) 126),Z7618,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3473⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4571,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z897,Z5598,Z897,Z897⟩,⟨(R u36 Z1830 36),(R Z7025 u116 116),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2658,Z7786,Z2658,Z2658⟩⟩,⟨⟨Z334,Z5040,Z334,Z334⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5825,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2013 71),Z7273,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2873⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R (R Z5320 u27 27) u91 91),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R u121 Z1280 121),Z6756,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2232 107),Z7458,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3257⟩,⟨⟨(R u7 Z714 7),(R (R Z5440 u27 27) u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1638,Z6886,Z1638,Z1638⟩,⟨(R u107 Z2438 107),(R Z7665 u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3546⟩⟩,⟨⟨⟨Z141,Z4921,Z141,Z141⟩,⟨(R u84 Z950 84),Z5715,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1894,Z7089,Z1894,Z1894⟩,⟨(R u36 Z2680 36),(R Z7813 u116 116),(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R u71 Z366 71),Z5203,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1145 7),Z5845,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2048 36),Z7314,(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨(R u76 Z587 76),Z5368,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u76 Z1432 76),Z6788,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u107 Z2271 107),(R Z7484 u116 116),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3355⟩,⟨⟨(R u71 Z751 71),(R (R Z5470 u27 27) u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),Z6911,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u110 Z2481 110),Z7714,(R u110 Z2481 110),(R u110 Z2481 110)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4094,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z803 76),(R (R Z5498 u27 27) u91 91),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1758,Z6965,Z1758,Z1758⟩,⟨(R u121 Z2547 121),(R Z7749 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z292,(R (R Z4958 u27 27) u91 91),Z292,Z292⟩,⟨Z1032,Z5764,Z1032,Z1032⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z7160,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,Z2827⟩,⟨⟨Z436,Z5269,Z436,Z436⟩,⟨(R Z1203 u20 20),Z5866,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2117 121),(R Z7386 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3020 57)⟩,⟨⟨Z628,Z5403,Z628,Z628⟩,⟨(R (R Z1498 u94 94) u125 125),Z6848,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2336,(R Z7559 u116 116),Z2336,Z2336⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4359 u27 27) u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z854 65),Z5562,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1814 u100 100),(R Z7007 u116 116),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7771,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z317 7),Z5011,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1072 u69 69),Z5782,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u7 Z1984 7),(R Z7225 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2857⟩,⟨⟨(R u76 Z480 76),Z5298,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u84 Z1226 84),Z6732,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u110 Z2173 110),(R Z7444 u28 28),(R u110 Z2173 110),(R u110 Z2173 110)⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z5425 u27 27) u91 91),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R Z1601 u91 91),Z6869,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2404,Z7622,Z2404,Z2404⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4631,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z903 84),Z5612,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u36 Z1834 36),(R Z7036 u116 116),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2662 u116 116),Z7791,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z338 7),Z5045,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1123 u94 94),Z5830,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2021 71),Z7278,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2877⟩,⟨⟨(R u76 Z575 76),(R (R Z5324 u27 27) u91 91),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6760,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2236 107),Z7463,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u7 Z722 7),(R (R Z5457 u27 27) u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6890,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u107 Z2444 107),Z7674,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3606⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4933,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z999 84),Z5734,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1902,(R Z7128 u28 28),Z1902,Z1902⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7819,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z5211 u27 27) u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1158 71),Z5850,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2064,Z7348,Z2064,Z2064⟩,(R u57 Z2939 57)⟩,⟨⟨(R u76 Z591 76),Z5372,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u84 Z1438 84),Z6811,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z7516,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,Z3375⟩,⟨⟨Z772,(R (R Z5482 u27 27) u91 91),Z772,Z772⟩,⟨(R u65 Z1703 65),Z6925,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2489,Z7720,Z2489,Z2489⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4254 u27 27) u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),(R (R Z5502 u27 27) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1762 u100 100),Z6976,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2556,(R Z7754 u28 28),Z2556,Z2556⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4962 u27 27) u91 91),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1047,Z5769,Z1047,Z1047⟩,⟨(R u110 Z1952 110),(R Z7165 u116 116),(R u110 Z1952 110),(R u110 Z1952 110)⟩,Z2836⟩,⟨⟨Z459,Z5273,Z459,Z459⟩,⟨Z1210,Z5870,Z1210,Z1210⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7404,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z644,Z5407,Z644,Z644⟩,⟨Z1557,Z6852,Z1557,Z1557⟩,⟨(R u126 (R u110 Z2380 110) 126),(R Z7591 u28 28),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4413,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z881,Z5573,Z881,Z881⟩,⟨(R u36 Z1822 36),Z7012,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2622,Z7776,Z2622,Z2622⟩⟩,⟨⟨(R u71 Z322 71),Z5020,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1076,Z5786,Z1076,Z1076⟩,⟨(R u7 Z1992 7),(R Z7251 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2862⟩,⟨⟨Z486,Z5305,Z486,Z486⟩,⟨Z1235,Z6740,Z1235,Z1235⟩,⟨(R Z2186 u122 122),(R Z7448 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3231⟩,⟨⟨Z689,(R (R Z5429 u27 27) u91 91),Z689,Z689⟩,⟨(R Z1605 u91 91),Z6873,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2427 u43 43),(R Z7646 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4666,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z908,Z5636,Z908,Z908⟩,⟨(R u36 Z1838 36),Z7061,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2667,Z7798,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z342 7),Z5049,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5835,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2032,(R Z7285 u116 116),Z2032,Z2032⟩,Z2888⟩,⟨⟨(R u76 Z579 76),Z5336,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1317,Z6772,Z1317,Z1317⟩,⟨(R u107 Z2240 107),Z7470,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3321⟩,⟨⟨(R u71 Z736 71),(R (R Z5461 u27 27) u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1659,Z6894,Z1659,Z1659⟩,⟨Z2459,(R Z7680 u116 116),Z2459,Z2459⟩,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4941,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1007 84),Z5738,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1914,Z7137,Z1914,Z1914⟩,⟨(R (R Z2745 u61 61) u181 181),Z7827,(R (R Z2745 u61 61) u181 181),(R (R Z2745 u61 61) u181 181)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5216 u27 27) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1167 71),Z5854,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2076,(R Z7356 u28 28),Z2076,Z2076⟩,(R u57 Z2946 57)⟩,⟨⟨(R u76 Z595 76),Z5379,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1461,(R Z6816 u116 116),Z1461,Z1461⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7533,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3384⟩,⟨⟨(R Z783 u12 12),(R (R Z5486 u27 27) u91 91),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u36 Z1713 36),Z6935,(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨Z2498,(R Z7728 u116 116),Z2498,Z2498⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4327 u27 27) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z827 1),(R (R Z5506 u27 27) u91 91),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u36 Z1768 36),(R Z6993 u28 28),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7758 u28 28),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z304 7),Z4977,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1053,Z5774,Z1053,Z1053⟩,⟨(R u110 Z1959 110),Z7179,(R u110 Z1959 110),(R u110 Z1959 110)⟩,Z2849⟩,⟨⟨(R u76 Z467 76),Z5288,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1217,Z6714,Z1217,Z1217⟩,⟨Z2138,Z7417,Z2138,Z2138⟩,Z3071⟩,⟨⟨(R Z650 u69 69),Z5412,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1581,Z6859,Z1581,Z1581⟩,⟨(R u126 (R u110 Z2388 110) 126),Z7606,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4546,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z887 u20 20),Z5578,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u36 Z1826 36),(R Z7020 u116 116),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2652,Z7782,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z330 71),Z5036,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1088,Z5820,Z1088,Z1088⟩,⟨(R u7 Z1997 7),Z7266,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2866⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z5312,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u121 Z1268 121),Z6744,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u107 Z2222 107),Z7454,(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨Z705,(R (R Z5436 u27 27) u91 91),Z705,Z705⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6879 u116 116),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u107 Z2433 107),Z7655,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4699,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z938 u20 20) u27 27),Z5711,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1874,Z7073,Z1874,Z1874⟩,⟨(R u36 Z2672 36),(R Z7806 u116 116),(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u71 Z362 71),Z5056,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1137 7),Z5840,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u36 Z2041 36),Z7300,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u76 Z583 76),Z5350,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1338 u122 122),(R Z6783 u28 28),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2254,Z7476,Z2254,Z2254⟩,Z3326⟩,⟨⟨(R u71 Z745 71),(R (R Z5466 u27 27) u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1680 u161 161),Z6898,(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z7698,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3651⟩⟩,⟨⟨⟨Z268,Z4947,Z268,Z268⟩,⟨(R u84 Z1017 84),Z5744,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1922 u69 69),(R Z7150 u116 116),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2764,(R Z7835 u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5220 u27 27) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1174 71),Z5858,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2080,(R Z7368 u116 116),Z2080,Z2080⟩,(R u121 Z2956 121)⟩,⟨⟨Z599,Z5391,Z599,Z599⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6833,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2321 u61 61) u173 173),Z7540,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z3390⟩,⟨⟨Z794,(R (R Z5490 u27 27) u91 91),Z794,Z794⟩,⟨(R u36 Z1723 36),Z6940,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u57 Z2512 57),(R Z7738 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3947,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z800,(R (R Z5495 u27 27) u91 91),Z800,Z800⟩,⟨Z1746,(R Z6957 u116 116),Z1746,Z1746⟩,⟨(R u121 Z2541 121),(R Z7744 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z287,(R (R Z4953 u27 27) u91 91),Z287,Z287⟩,⟨(R (R u84 Z1022 84) u116 116),Z5750,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1931,(R Z7156 u116 116),Z1931,Z1931⟩,(R Z2771 u125 125)⟩,⟨⟨(R u65 Z428 65),Z5264,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1191,Z5863,Z1191,Z1191⟩,⟨(R u57 Z2091 57),Z7383,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z621,Z5399,Z621,Z621⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6844 u28 28),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u110 Z2330 110),Z7554,(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4345 u27 27) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),Z5544,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1803,Z7001,Z1803,Z1803⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R Z7768 u28 28) u116 116),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z314 7),Z5007,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1064,Z5779,Z1064,Z1064⟩,⟨(R Z1973 u118 118),(R Z7200 u116 116),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2854⟩,⟨⟨(R u76 Z477 76),Z5295,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1223,Z6725,Z1223,Z1223⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7437,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨Z657,Z5417,Z657,Z657⟩,⟨Z1594,Z6866,Z1594,Z1594⟩,⟨(R u110 Z2396 110),Z7619,(R u110 Z2396 110),(R u110 Z2396 110)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4581,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z899,Z5606,Z899,Z899⟩,⟨(R u36 Z1831 36),Z7026,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2659,Z7787,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z335 7),Z5042,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1103,Z5826,Z1103,Z1103⟩,⟨(R u71 Z2016 71),Z7274,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2874⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R (R Z5321 u27 27) u91 91),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R Z1282 u91 91),Z6757,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u107 Z2233 107),(R Z7459 u116 116),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u7 Z716 7),(R (R Z5441 u27 27) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1640,Z6887,Z1640,Z1640⟩,⟨(R u107 Z2439 107),Z7667,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3547⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4926,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z969 u91 91),Z5716,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1895,Z7101,Z1895,Z1895⟩,⟨(R u36 Z2683 36),(R Z7815 u116 116),(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u71 Z367 71),Z5204,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1146 7),Z5847,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2054,Z7326,Z2054,Z2054⟩,(R (R Z2927 u116 116) u118 118)⟩,⟨⟨(R u76 Z588 76),Z5369,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z6791 u116 116),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z7486 u116 116),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,Z3357⟩,⟨⟨Z758,(R (R Z5471 u27 27) u91 91),Z758,Z758⟩,⟨(R u65 Z1698 65),Z6919,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u110 Z2482 110),(R Z7716 u116 116),(R u110 Z2482 110),(R u110 Z2482 110)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4103,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z804,(R (R Z5499 u27 27) u91 91),Z804,Z804⟩,⟨(R Z1759 u100 100),(R Z6969 u116 116),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2548 121),(R Z7750 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z293,(R (R Z4959 u27 27) u91 91),Z293,Z293⟩,⟨Z1038,Z5766,Z1038,Z1038⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7161 u116 116),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z2830⟩,⟨⟨Z440,Z5270,Z440,Z440⟩,⟨(R Z1205 u20 20),Z5867,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2119 121),Z7387,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3029 57)⟩,⟨⟨Z631,Z5404,Z631,Z631⟩,⟨(R Z1499 u125 125),Z6849,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2339,(R Z7562 u116 116),Z2339,Z2339⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4363 u27 27) u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z856 65),Z5564,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1819 36),Z7008,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2613,Z7772,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z319 71),Z5015,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1073 u69 69),Z5783,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u7 Z1986 7),Z7232,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2858⟩,⟨⟨(R u76 Z481 76),Z5299,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u84 Z1227 84),Z6733,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u110 Z2175 110),(R Z7445 u28 28),(R u110 Z2175 110),(R u110 Z2175 110)⟩,(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5426 u27 27) u91 91),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1602 u91 91),Z6870,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R Z2423 u43 43),(R Z7628 u116 116),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4650,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z904 84),Z5615,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u36 Z1835 36),Z7047,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R Z2663 u116 116),(R Z7792 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z339 7),Z5046,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5832,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u71 Z2022 71),Z7280,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2878⟩,⟨⟨(R u76 Z576 76),(R (R Z5325 u27 27) u91 91),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6762 u116 116),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2237 107),(R Z7466 u116 116),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u7 Z723 7),(R (R Z5458 u27 27) u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z6891 u28 28),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u107 Z2446 107),Z7675,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3609⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4935,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1001 84),Z5735,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1903,(R Z7130 u28 28),Z1903,Z1903⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7821 u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z386,(R (R Z5212 u27 27) u91 91),Z386,Z386⟩,⟨(R u71 Z1161 71),Z5851,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2070,(R Z7353 u28 28),Z2070,Z2070⟩,(R u57 Z2940 57)⟩,⟨⟨(R u76 Z592 76),Z5375,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u76 Z1439 76),Z6812,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u76 Z2287 76),(R Z7525 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3376⟩,⟨⟨Z774,(R (R Z5483 u27 27) u91 91),Z774,Z774⟩,⟨(R u65 Z1704 65),Z6926,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u110 Z2491 110),(R Z7721 u116 116),(R u110 Z2491 110),(R u110 Z2491 110)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4255 u27 27) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),(R (R Z5503 u27 27) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1764 u100 100),(R Z6980 u116 116),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2560,(R Z7755 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z4963 u27 27) u91 91),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1048,Z5770,Z1048,Z1048⟩,⟨Z1954,(R Z7168 u116 116),Z1954,Z1954⟩,Z2839⟩,⟨⟨Z460,Z5275,Z460,Z460⟩,⟨Z1212,Z5871,Z1212,Z1212⟩,⟨(R u121 Z2126 121),Z7405,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3055 121)⟩,⟨⟨(R Z646 u69 69),Z5408,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1562,(R Z6854 u116 116),Z1562,Z1562⟩,⟨(R u126 (R u110 Z2382 110) 126),(R (R Z7595 u28 28) u116 116),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4451,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z882,Z5574,Z882,Z882⟩,⟨(R u36 Z1823 36),Z7016,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2623,Z7777,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z327 71),Z5032,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1077,Z5787,Z1077,Z1077⟩,⟨(R u7 Z1993 7),(R (R Z7255 u28 28) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2863⟩,⟨⟨Z491,Z5308,Z491,Z491⟩,⟨(R u57 Z1242 57),Z6741,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2217 107),(R Z7449 u28 28),(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨(R u110 Z693 110),(R (R Z5432 u27 27) u91 91),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1606,Z6874,Z1606,Z1606⟩,⟨(R u107 Z2428 107),(R (R Z7650 u28 28) u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4670,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z909,Z5641,Z909,Z909⟩,⟨(R (R u36 Z1843 36) u164 164),Z7062,(R (R u36 Z1843 36) u164 164),(R (R u36 Z1843 36) u164 164)⟩,⟨Z2668,Z7799,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z343 7),Z5052,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1129,Z5837,Z1129,Z1129⟩,⟨(R u36 Z2035 36),(R Z7288 u116 116),(R u36 Z2035 36),(R u36 Z2035 36)⟩,Z2897⟩,⟨⟨(R u76 Z580 76),Z5338,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1322,Z6773,Z1322,Z1322⟩,⟨(R u107 Z2241 107),(R Z7472 u116 116),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3322⟩,⟨⟨(R u71 Z739 71),(R (R Z5462 u27 27) u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1663 1),Z6895,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2461,(R Z7691 u28 28),Z2461,Z2461⟩,Z3645⟩⟩,⟨⟨⟨Z247,Z4942,Z247,Z247⟩,⟨(R u84 Z1008 84),Z5739,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1919 u69 69),Z7139,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2757,(R Z7828 u116 116),Z2757,Z2757⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5217 u27 27) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1169 71),Z5855,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2077 u100 100),Z7362,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u76 Z596 76),Z5380,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6822,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7534,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3385⟩,⟨⟨(R u76 Z785 76),(R (R Z5487 u27 27) u91 91),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1717,(R Z6936 u28 28),Z1717,Z1717⟩,⟨(R Z2505 u128 128),(R Z7735 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4330 u27 27) u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),(R (R Z5507 u27 27) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1771 36),(R Z6994 u28 28),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7759 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z305 7),Z4984,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1054,Z5775,Z1054,Z1054⟩,⟨(R u110 Z1961 110),Z7182,(R u110 Z1961 110),(R u110 Z1961 110)⟩,Z2850⟩,⟨⟨(R u76 Z469 76),Z5290,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u84 Z1219 84),Z6715,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2140,(R Z7421 u116 116),Z2140,Z2140⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R Z651 u69 69),Z5413,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1582,(R Z6861 u116 116),Z1582,Z1582⟩,⟨(R u126 (R u110 Z2390 110) 126),Z7613,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4561,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z891 84),Z5580,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u36 Z1827 36),Z7021,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2655,Z7783,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z331 71),Z5037,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5822,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2007 71),Z7267,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2868⟩,⟨⟨(R (R (R Z518 u12 12) u27 27) u43 43),(R (R Z5316 u27 27) u91 91),(R (R (R Z518 u12 12) u27 27) u43 43),(R (R (R Z518 u12 12) u27 27) u43 43)⟩,⟨(R u121 Z1270 121),Z6745,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u107 Z2223 107),Z7455,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3254⟩,⟨⟨(R u7 Z707 7),(R (R Z5437 u27 27) u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z6881 u116 116),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u107 Z2434 107),(R Z7658 u116 116),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3522⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4703,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z940 u20 20),Z5712,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1879,Z7075,Z1879,Z1879⟩,⟨(R u36 Z2674 36),Z7808,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5193 u27 27) u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),Z5841,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u36 Z2042 36),Z7301,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨(R u76 Z584 76),Z5363,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6785,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u36 Z2256 36),(R Z7477 u116 116),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3351⟩,⟨⟨(R u71 Z746 71),(R (R Z5467 u27 27) u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),(R Z6899 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7699,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3661⟩⟩,⟨⟨⟨Z269,Z4948,Z269,Z269⟩,⟨(R (R u84 Z1018 84) u116 116),Z5745,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1923 u69 69),Z7152,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7838 u116 116),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5221 u27 27) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1175 71),Z5859,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2081 u100 100),Z7370,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u121 Z2957 121)⟩,⟨⟨Z602,Z5393,Z602,Z602⟩,⟨Z1484,(R Z6840 u28 28),Z1484,Z1484⟩,⟨(R u110 Z2323 110),Z7546,(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3412⟩,⟨⟨(R u76 Z795 76),(R (R Z5491 u27 27) u91 91),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u36 Z1724 36),Z6941,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u57 Z2518 57),(R Z7740 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34040 ok34040)
