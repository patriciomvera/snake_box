import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s22960 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 134699302060040) (lf 155653) (lf 155653)) (node (lf 103915728511141) (lf 828753600296828940) (lf 103915728511141) (lf 103915728511141)) (lf 1777753) (lf 3359035)) (node (node (lf 1695919) (lf 1130507970409906202) (lf 1695919) (lf 1695919)) (node (lf 9076653868811560468630) (lf 855775195645329446) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101272273) (lf 3441023)) (node (node (lf 12416360585) (lf 1130517867491098672) (lf 12416360585) (lf 12416360585)) (node (lf 125908377182403) (lf 972886378143219782) (lf 125908377182403) (lf 125908377182403)) (lf 16040911023) (lf 8486403093894271664182)) (node (node (lf 1335331) (lf 828747002958528520) (lf 1335331) (lf 1335331)) (lf 1486237360290619458) (lf 1941693) (lf 1835104))) (node (node (node (lf 2483101701) (lf 1103489670241091596) (lf 2483101701) (lf 2483101701)) (node (lf 3154468903) (lf 828752501456273430) (lf 3154468903) (lf 3154468903)) (lf 16711885001) (lf 3260743)) (node (node (lf 1450129) (lf 138001058660388) (lf 1450129) (lf 1450129)) (node (lf 532543) (lf 891809490222497840) (lf 532543) (lf 532543)) (lf 1099008066820260036) (lf 126454307012636)) (node (node (lf 981871590655615122) (lf 138003608961118) (lf 981871590655615122) (lf 981871590655615122)) (lf 12027736546106338197510) (lf 2056437) (lf 8486511180285328752694)) (node (node (lf 6778298403) (lf 7305703361494888349704) (lf 6778298403) (lf 6778298403)) (lf 7449862223) (lf 3350935) (lf 126458065109076))) (node (node (node (lf 13221798021) (lf 1130496974890811412) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 828759099465662500) (lf 1450033) (lf 1450033)) (lf 6241869853) (lf 3162463)) (node (node (lf 1220629) (lf 1130496976098770982) (lf 1220629) (lf 1220629)) (node (lf 21475369022) (lf 909835988728627270) (lf 21475369022) (lf 21475369022)) (lf 131407143297191) (lf 8412580083304722071596)) (node (node (lf 1302559) (lf 1130525565414785092) (lf 1302559) (lf 1302559)) (lf 44535120453641) (lf 2007269) (lf 125357211287616)) (node (node (lf 127005875364007) (lf 855758702970912776) (lf 127005875364007) (lf 127005875364007)) (lf 12396644407632502259728) (lf 3260687) (lf 9150612001129799385178))) (node (node (node (lf 1206988891270283277) (lf 1130512368188047382) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 34638307581975) (lf 828759099599880230) (lf 34638307581975) (lf 34638307581975)) (lf 1008928926708908190) (lf 3375481)) (node (node (lf 10671546515) (lf 1130500274902138922) (lf 10671546515) (lf 10671546515)) (node (lf 13624713411) (lf 130854232637544) (lf 13624713411) (lf 13624713411)) (lf 7449976907) (lf 123156845821996)) (node (node (lf 14966841503) (lf 1103503968455868496) (lf 14966841503) (lf 14966841503)) (lf 119310502125765) (lf 206716307161192) (lf 125357748158536)) (node (node (lf 1333122667527847972) (lf 5682263784414951669772) (lf 1333122667527847972) (lf 1333122667527847972)) (lf 981901281160872082) (lf 3227943) (lf 1130500272620437512)))) (node (node (node (node (lf 548899) (lf 1103463281961631756) (lf 548899) (lf 548899)) (node (lf 103915460010125) (lf 936849886958714892) (lf 103915460010125) (lf 103915460010125)) (lf 66526963769417) (lf 3408193)) (node (node (lf 3288473613) (lf 1103496268250480666) (lf 3288473613) (lf 3288473613)) (node (lf 16711688377) (lf 891803992664358950) (lf 16711688377) (lf 16711688377)) (lf 827491) (lf 100066027552796)) (node (node (lf 1777801) (lf 138000521297968) (lf 1777801) (lf 1777801)) (node (lf 125908377182341) (lf 972891875701358672) (lf 125908377182341) (lf 125908377182341)) (lf 16040730801) (lf 123157516910646)) (node (node (lf 10699552938607316860963) (lf 6493992579054663139336) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 14631395522) (lf 7986733119) (lf 123159932829786))) (node (node (node (lf 4630618117) (lf 1103496267310956556) (lf 4630618117) (lf 4630618117)) (node (lf 7449468967) (lf 936849887629803542) (lf 7449468967) (lf 7449468967)) (lf 51133398212635) (lf 3195211)) (node (node (lf 1543675923) (lf 1103490771363348516) (lf 1543675923) (lf 1543675923)) (node (lf 516143) (lf 891817192172601406) (lf 516143) (lf 516143)) (lf 1099008066820014244) (lf 126454307012636)) (node (node (lf 1286173) (lf 1130511271360757822) (lf 1286173) (lf 1286173)) (lf 113263121064130) (lf 2056439) (lf 9150485886046581620800)) (node (node (lf 6778363941) (lf 882806691161735176) (lf 6778363941) (lf 6778363941)) (lf 16040730831) (lf 3178761) (lf 8486511196778003169364))) (node (node (node (lf 319495) (lf 1130512368053829652) (lf 319495) (lf 319495)) (node (lf 12953460911) (lf 882806693040783396) (lf 12953460911) (lf 12953460911)) (lf 15101305051) (lf 3490145)) (node (node (lf 14295408787) (lf 1130507971215212582) (lf 14295408787) (lf 14295408787)) (node (lf 106115691389105) (lf 108864000032838) (lf 106115691389105) (lf 106115691389105)) (lf 1108012517094375590) (lf 109962706092076)) (node (node (lf 4228112407) (lf 1130517868967493702) (lf 4228112407) (lf 4228112407)) (lf 48933703852101) (lf 8121147495) (lf 9150593972437638709312)) (node (node (lf 126456052433063) (lf 7969876220142187741192) (lf 126456052433063) (lf 126456052433063)) (lf 14027399313) (lf 3195157) (lf 1130480481410842632))) (node (node (node (lf 85771571798148) (lf 1103500666028621846) (lf 85771571798148) (lf 85771571798148)) (node (lf 105015777091751) (lf 792724800862027814) (lf 105015777091751) (lf 105015777091751)) (lf 122610177917086) (lf 3506553)) (node (node (lf 100066162565266) (lf 1130512369530224682) (lf 100066162565266) (lf 100066162565266)) (node (lf 14161600707) (lf 936853183077679166) (lf 14161600707) (lf 14161600707)) (lf 6644391979) (lf 8412724198492798189612)) (node (node (lf 1581215) (lf 1130534362313244752) (lf 1581215) (lf 1581215)) (lf 119310502125705) (lf 136905708437688) (lf 8412724213885960978504)) (node (node (lf 95669055742114) (lf 6493920523659648335884) (lf 95669055742114) (lf 95669055742114)) (lf 12544200349672429731908) (lf 3457321) (lf 1103489669972656136)))) (node (node (node (node (lf 1597573) (lf 1130493675819008012) (lf 1597573) (lf 1597573)) (node (lf 8707655931444491223180) (lf 1071933684510949388) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 12691900407449987481672) (lf 3178821)) (node (node (lf 5436219409) (lf 137999044902938) (lf 5436219409) (lf 5436219409)) (node (lf 21072691226) (lf 1071947978162110502) (lf 21072691226) (lf 21072691226)) (lf 15369789603) (lf 109961632350236)) (node (node (lf 1269787) (lf 134703329247300) (lf 1269787) (lf 1269787)) (lf 8412670170696942895236) (lf 130857723101360) (lf 8043735279319965663286)) (node (node (lf 15235063971) (lf 6494001586253917896712) (lf 15235063971) (lf 15235063971)) (lf 5436465223) (lf 210014640521278) (lf 126458870415456))) (node (node (node (lf 10000343173) (lf 1130525561656688652) (lf 10000343173) (lf 10000343173)) (node (lf 12819243183) (lf 882806692369694746) (lf 12819243183) (lf 12819243183)) (lf 122610245001371) (lf 3244369)) (node (node (lf 10403094675) (lf 1103496268921569316) (lf 10403094675) (lf 10403094675)) (node (lf 864796144030826654) (lf 999903583229689918) (lf 864796144030826654) (lf 864796144030826654)) (lf 57731273252903) (lf 9150611967044938924060)) (node (node (lf 10537361549) (lf 1103500668712976446) (lf 10537361549) (lf 10537361549)) (lf 126457663250626) (lf 2056419) (lf 123158187999296)) (node (node (lf 125355869642914) (lf 972878683709308936) (lf 125355869642914) (lf 125355869642914)) (lf 14966972615) (lf 3326217) (lf 126458467762266))) (node (node (node (lf 4899086345) (lf 1130488178931875862) (lf 4899086345) (lf 4899086345)) (node (lf 864788446912544912) (lf 999900283352629284) (lf 864788446912544912) (lf 864788446912544912)) (lf 15101304989) (lf 3408231)) (node (node (lf 117108525670533) (lf 1130514568285077542) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953559217) (lf 111063023288394) (lf 12953559217) (lf 12953559217)) (lf 57731273498697) (lf 1409068)) (node (node (lf 1302679) (lf 1103512763877933126) (lf 1302679) (lf 1302679)) (lf 48933166948361) (lf 7986798647) (lf 126457259802696)) (node (node (lf 7046750245) (lf 891787499989942280) (lf 7046750245) (lf 7046750245)) (lf 6107603027) (lf 3227927) (lf 1130485978969063432))) (node (node (node (lf 647185) (lf 1130534358420930582) (lf 647185) (lf 647185)) (node (lf 100617327796375) (lf 909828290939273254) (lf 100617327796375) (lf 100617327796375)) (lf 12986944728738600517712) (lf 3375485)) (node (node (lf 1237129) (lf 1130525563669954602) (lf 1237129) (lf 1237129)) (node (lf 1613893) (lf 7674737355146901635140) (lf 1613893) (lf 1613893)) (lf 7315693613) (lf 7379562420672666271798)) (node (node (lf 1843357) (lf 138004682096744) (lf 1843357) (lf 1843357)) (lf 119311039013001) (lf 893021) (lf 9150620998433449492552)) (node (node (lf 1417261) (lf 7305577262904345001996) (lf 1417261) (lf 1417261)) (lf 121510599237829) (lf 3424565) (lf 1103492968507588616)))) (node (node (node (node (lf 106663500726404) (lf 1130500272888872972) (lf 106663500726404) (lf 106663500726404)) (node (lf 1433647) (lf 747678908983590932) (lf 1433647) (lf 1433647)) (lf 16711885013) (lf 3342661)) (node (node (lf 14026940557) (lf 1103475378200330276) (lf 14026940557) (lf 14026940557)) (node (lf 12684992669) (lf 936849889374634032) (lf 12684992669) (lf 12684992669)) (lf 57731139018789) (lf 116558702215196)) (node (node (lf 120407194837147) (lf 134704134553680) (lf 120407194837147) (lf 120407194837147)) (lf 12027628456416746422278) (lf 974931) (lf 123157516910646)) (node (node (lf 12013887651) (lf 7969741112153366380552) (lf 12013887651) (lf 12013887651)) (lf 6375989323) (lf 3252619) (lf 136354877866086))) (node (node (node (lf 11074117765) (lf 1103472078591655956) (lf 11074117765) (lf 11074117765)) (node (lf 16040452267) (lf 6494001601647080685604) (lf 16040452267) (lf 16040452267)) (lf 9224371956382669815962) (lf 3539285)) (node (node (lf 14161207443) (lf 134701181108260) (lf 14161207443) (lf 14161207443)) (node (lf 864796144030826654) (lf 909834889216999492) (lf 864796144030826654) (lf 864796144030826654)) (lf 108203214755541699262988326) (lf 7379562415175108132908)) (node (node (lf 10537312397) (lf 1130534361105285182) (lf 10537312397) (lf 10537312397)) (lf 57729259987013) (lf 1859763) (lf 116561118134336)) (node (node (lf 6912663591) (lf 7305766411889671651336) (lf 6912663591) (lf 6912663591)) (lf 1712209) (lf 3326221) (lf 136354475212896))) (node (node (node (lf 109960827576452) (lf 1130500273559961622) (lf 109960827576452) (lf 109960827576452)) (node (lf 2523156) (lf 882795693897973796) (lf 2523156) (lf 2523156)) (lf 6510338139) (lf 3482023)) (node (node (lf 1252017190627065862) (lf 134701315325990) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 4765294659) (lf 999917876880851032) (lf 4765294659) (lf 4765294659)) (lf 66527500738633) (lf 136350985551916)) (node (node (lf 12819095707) (lf 1130525565817438282) (lf 12819095707) (lf 12819095707)) (lf 57729796874249) (lf 136356019617974) (lf 8486457146985404858440)) (node (node (lf 3288637449) (lf 972852293282758664) (lf 3288637449) (lf 3288637449)) (lf 14295916739) (lf 3162395) (lf 1103473177297993736))) (node (node (node (lf 1433745) (lf 1130496975293464602) (lf 1433745) (lf 1433745)) (node (lf 9076653869361651925158) (lf 101166210678822) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101321433) (lf 3539325)) (node (node (lf 14563860617) (lf 138001058758704) (lf 14563860617) (lf 14563860617)) (node (lf 11953940559313576148996) (lf 936856481612562500) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1957999) (lf 8265006136212335362102)) (node (node (lf 1581201) (lf 630578721601978376) (lf 1581201) (lf 1581201)) (lf 972891882211819656) (lf 2007277) (lf 125358553464916)) (node (node (lf 97318390292645) (lf 8191020978444014092300) (lf 97318390292645) (lf 97318390292645)) (lf 9003002018649834406036) (lf 3359031) (lf 1103500665089097736))))) (node (node (node (node (node (lf 548869) (lf 137997836943368) (lf 548869) (lf 548869)) (node (lf 97318390243469) (lf 747674510937079820) (lf 97318390243469) (lf 97318390243469)) (lf 53332287332425) (lf 3391803)) (node (node (lf 113261375897744) (lf 1130511268944838682) (lf 113261375897744) (lf 113261375897744)) (node (lf 12953526455) (lf 8781505954281794551846) (lf 12953526455) (lf 12953526455)) (lf 1013431976714764496) (lf 3539327)) (node (node (lf 14563844233) (lf 1103500667773452336) (lf 14563844233) (lf 14563844233)) (node (lf 125908377215173) (lf 999907975907491910) (lf 125908377215173) (lf 125908377215173)) (lf 131407076245678) (lf 116560447045686)) (node (node (lf 2617548835) (lf 7969687068957837836296) (lf 2617548835) (lf 2617548835)) (lf 119860593516738) (lf 1810621) (lf 1867876))) (node (node (node (lf 4630585349) (lf 1130512367516958732) (lf 4630585349) (lf 4630585349)) (node (lf 4228243499) (lf 828753600967917590) (lf 4228243499) (lf 4228243499)) (lf 1117015867454554312) (lf 3342663)) (node (node (lf 1712273) (lf 1103486373316771876) (lf 1712273) (lf 1712273)) (node (lf 4362592311) (lf 8191327243009885143088) (lf 4362592311) (lf 4362592311)) (lf 1099008066820260004) (lf 136349911810076)) (node (node (lf 119857371906203) (lf 16443179112) (lf 119857371906203) (lf 119857371906203)) (lf 127007083520195) (lf 2007267) (lf 8486529194683838267446)) (node (node (lf 368677) (lf 7969786148149640167432) (lf 368677) (lf 368677)) (lf 14027448523) (lf 3449251) (lf 136353669906516))) (node (node (node (lf 7231862348606289805445) (lf 134702523645972) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4362477613) (lf 7969786163542802956324) (lf 4362477613) (lf 4362477613)) (lf 6510321749) (lf 3211615)) (node (node (lf 5704491029) (lf 1130500274633703462) (lf 5704491029) (lf 5704491029)) (node (lf 175926223028272) (lf 936857586492899398) (lf 175926223028272) (lf 175926223028272)) (lf 1108016365720846534) (lf 8486367059599694495788)) (node (node (lf 2080595991) (lf 134703328591940) (lf 2080595991) (lf 2080595991)) (lf 57730333745223) (lf 2007253) (lf 136352327729216)) (node (node (lf 100067236438178) (lf 8781505937789120135176) (lf 100067236438178) (lf 100067236438178)) (lf 14027448521) (lf 3293455) (lf 8486529217773582450784))) (node (node (node (lf 95118293082253) (lf 1130514567211335702) (lf 95118293082253) (lf 95118293082253)) (node (lf 1396180759832092710) (lf 7010555472807673069606) (lf 1396180759832092710) (lf 1396180759832092710)) (lf 123160269373598) (lf 3408249)) (node (node (lf 12282159251) (lf 134702523826218) (lf 12282159251) (lf 12282159251)) (node (lf 14161584323) (lf 7674737351848366751806) (lf 14161584323) (lf 14161584323)) (lf 7315480619) (lf 125355869110316)) (node (node (lf 1302685) (lf 1130525566220091472) (lf 1302685) (lf 1302685)) (lf 110514274869385) (lf 206716307161176) (lf 136352864600136)) (node (node (lf 1333122666856742920) (lf 6051198665889813790732) (lf 1333122666856742920) (lf 1333122666856742920)) (lf 1744981) (lf 3260711) (lf 134702523547656)))) (node (node (node (node (lf 9518817198302440767492) (lf 1130484879725854732) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 130303739076749) (lf 972878683977744396) (lf 130303739076749) (lf 130303739076749)) (lf 1549291054346960968) (lf 3440961)) (node (node (lf 5435957261) (lf 1130517866014703642) (lf 5435957261) (lf 5435957261)) (node (lf 136352328261814) (lf 972868785957175334) (lf 136352328261814) (lf 136352328261814)) (lf 843875) (lf 8412535038512355262492)) (node (node (lf 1777849) (lf 1130534360165761072) (lf 1777849) (lf 1777849)) (node (lf 1026937276696404162) (lf 1071978764487688286) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 15906513073) (lf 125356540198966)) (node (node (lf 11208532131) (lf 828752500516749320) (lf 11208532131) (lf 11208532131)) (lf 119860593516738) (lf 7449862207) (lf 125358956118106))) (node (node (node (lf 4630683653) (lf 1130517865075179532) (lf 4630683653) (lf 4630683653)) (node (lf 7449600047) (lf 101165136936982) (lf 7449600047) (lf 7449600047)) (lf 52232909905995) (lf 3244363)) (node (node (lf 1812111379) (lf 1130512369127571492) (lf 1812111379) (lf 1812111379)) (node (lf 4228309039) (lf 909831590682116158) (lf 4228309039) (lf 4228309039)) (lf 1892455) (lf 136349911810076)) (node (node (lf 15944730714125) (lf 1130512370872401982) (lf 15944730714125) (lf 15944730714125)) (lf 1035941177416278210) (lf 2023651) (lf 116561118134336)) (node (node (lf 125905692565667) (lf 891813890416492552) (lf 125905692565667) (lf 125905692565667)) (lf 13893198023) (lf 3211529) (lf 8486529211176512684116))) (node (node (node (lf 581639) (lf 1130514567077117972) (lf 581639) (lf 581639)) (node (lf 12953460909) (lf 891813892295540772) (lf 12953460909) (lf 12953460909)) (lf 14832853205) (lf 3514795)) (node (node (lf 117108525670547) (lf 1103489671985922086) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953575609) (lf 1071965575314260038) (lf 12953575609) (lf 12953575609)) (lf 1108016365720617126) (lf 8486403088396713525292)) (node (node (lf 6375596055) (lf 1103500669249847366) (lf 6375596055) (lf 6375596055)) (lf 57729796874309) (lf 8121147447) (lf 1638472)) (node (node (lf 1035927981531652258) (lf 882780300735184904) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 15101206673) (lf 3227925) (lf 1103463281693196296))) (node (node (node (lf 94567664820356) (lf 1130525562327777302) (lf 94567664820356) (lf 94567664820356)) (node (lf 105015777091735) (lf 855785095410728998) (lf 105015777091735) (lf 105015777091735)) (lf 1843297) (lf 3539321)) (node (node (lf 1237141) (lf 1130514568553513002) (lf 1237141) (lf 1237141)) (node (lf 15235342531) (lf 972881980096708670) (lf 15235342531) (lf 15235342531)) (lf 1941613) (lf 9150593961442522431532)) (node (node (lf 1843359) (lf 134704670769240) (lf 1843359) (lf 1843359)) (lf 119311039013061) (lf 1121531563521802424) (lf 8486511190180933402696)) (node (node (lf 11678351531) (lf 828743704692031500) (lf 11678351531) (lf 11678351531)) (lf 12544200349672429731860) (lf 3309873) (lf 1130511267736879112)))) (node (node (node (node (lf 1335443) (lf 1130494775330652172) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486540) (lf 738671709728833556) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 15101272277) (lf 3195205)) (node (node (lf 9731940489) (lf 1130534358689366042) (lf 9731940489) (lf 9731940489)) (node (lf 21072527386) (lf 855785095679164458) (lf 21072527386) (lf 21072527386)) (lf 15504007363) (lf 8265042150715703230492)) (node (node (lf 6107144219) (lf 134703463465030) (lf 6107144219) (lf 6107144219)) (lf 1026937276495052932) (lf 15973613744) (lf 8412670160794827784246)) (node (node (lf 11476983971) (lf 828753600028393480) (lf 11476983971) (lf 11476983971)) (lf 6376005711) (lf 3187075) (lf 136354475212896))) (node (node (node (lf 11074084997) (lf 1103512759985618956) (lf 11074084997) (lf 11074084997)) (node (lf 16040468655) (lf 891813891624452122) (lf 16040468655) (lf 16040468655)) (lf 9224371956933029675210) (lf 3342673)) (node (node (lf 12013707411) (lf 1103500666968145956) (lf 12013707411) (lf 12013707411)) (node (lf 105565935550638) (lf 104465953521726) (lf 105565935550638) (lf 105565935550638)) (lf 61029808136231) (lf 7379517379178834346028)) (node (node (lf 12684861595) (lf 1130525565012131902) (lf 12684861595) (lf 12684861595)) (lf 1646665) (lf 2056403) (lf 125357211287616)) (node (node (lf 125355399856260) (lf 999900281473581064) (lf 125355399856260) (lf 125355399856260)) (lf 16040714439) (lf 3178765) (lf 136354072559706))) (node (node (node (lf 9740205138888510980100) (lf 1103472078725873686) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282388643) (lf 101166076461092) (lf 12282388643) (lf 12282388643)) (lf 14832803997) (lf 3424615)) (node (node (lf 954848892909928580) (lf 1130517866820010022) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953526449) (lf 972891881070067792) (lf 12953526449) (lf 12953526449)) (lf 7047274597) (lf 119858310889516)) (node (node (lf 1564831) (lf 1130534361642156102) (lf 1564831) (lf 1564831)) (lf 57729259970569) (lf 16712130791) (lf 136352864600136)) (node (node (lf 3288653833) (lf 7969930263337716285448) (lf 3288653833) (lf 3288653833)) (lf 5704933443) (lf 3277079) (lf 1130488177992351752))) (node (node (node (lf 647199) (lf 1103472078994309146) (lf 647199) (lf 647199)) (node (lf 105015642742935) (lf 936849888703545382) (lf 105015642742935) (lf 105015642742935)) (lf 1585320401457348696) (lf 3391869)) (node (node (lf 1515671) (lf 138000118644778) (lf 1515671) (lf 1515671)) (node (lf 55531042054213) (lf 7969885260326791331908) (lf 55531042054213) (lf 55531042054213)) (lf 1941733) (lf 105565330604086)) (node (node (lf 12953297041) (lf 5460866824533992112136) (lf 12953297041) (lf 12953297041)) (lf 972891882211819716) (lf 25502253148) (lf 1736788)) (node (node (lf 26941055131685) (lf 7453151215494289850380) (lf 26941055131685) (lf 26941055131685)) (lf 119311307415701) (lf 3473717) (lf 1130514566271811592)))) (node (node (node (node (lf 1089541) (lf 134702523580428) (lf 1089541) (lf 1089541)) (node (lf 3288719403) (lf 792714905257377812) (lf 3288719403) (lf 3288719403)) (lf 136904298930377) (lf 3162439)) (node (node (lf 1187977) (lf 1130496975964553252) (lf 1187977) (lf 1187977)) (node (lf 105565801250972) (lf 101166881767472) (lf 105565801250972) (lf 105565801250972)) (lf 13134568226422340206628) (lf 1277980)) (node (node (lf 120407060603027) (lf 138002669437008) (lf 120407060603027) (lf 120407060603027)) (lf 98531217785703672605851654) (lf 811091) (lf 125356540198966)) (node (node (lf 15235113123) (lf 747672311913824264) (lf 15235113123) (lf 15235113123)) (lf 7449731147) (lf 3260675) (lf 119860995244116))) (node (node (node (lf 13221601413) (lf 1103473178103300116) (lf 13221601413) (lf 13221601413)) (node (lf 12819226791) (lf 828753601907441700) (lf 12819226791) (lf 12819226791)) (lf 1810525) (lf 3178841)) (node (node (lf 12013756563) (lf 137999715991588) (lf 12013756563) (lf 12013756563)) (node (lf 105015575691422) (lf 936856486981271620) (lf 105015575691422) (lf 105015575691422)) (lf 131407143526567) (lf 105564659515436)) (node (node (lf 12684861581) (lf 1103490773510832196) (lf 12684861581) (lf 12684861581)) (lf 40136939708425) (lf 1728691) (lf 8265096213702441074752)) (node (node (lf 88859811120685952352403462) (lf 7674701293364533772296) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12396644407632502259728) (lf 3162383) (lf 126459138850916))) (node (node (node (lf 9887652997286160605188) (lf 134702523662358) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 20669825044) (lf 891802893152731172) (lf 20669825044) (lf 20669825044)) (lf 12913153249393756454942) (lf 3359091)) (node (node (lf 1252030384766599174) (lf 137999850209318) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 5033730115) (lf 118759604682840) (lf 5033730115) (lf 5033730115)) (lf 8121032805) (lf 116559775957036)) (node (node (lf 14966579355) (lf 138002266128458) (lf 14966579355) (lf 14966579355)) (lf 57730333745161) (lf 2039929) (lf 9150539933640156676168)) (node (node (lf 7046832165) (lf 8781623031379431981064) (lf 7046832165) (lf 7046832165)) (lf 14295916691) (lf 3195163) (lf 1130494775062216712))) (node (node (node (lf 1695889) (lf 1130500273828397082) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651925142) (lf 1071957877524906022) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15101321425) (lf 3359103)) (node (node (lf 1220745) (lf 1130507971886301232) (lf 1220745) (lf 1220745)) (node (lf 97926681115941660810297348) (lf 972885278631592004) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 909415) (lf 8412580088802280210486)) (node (node (lf 1843345) (lf 6124985639985762959368) (lf 1843345) (lf 1843345)) (lf 972891882211803272) (lf 2007261) (lf 126458065109076)) (node (node (lf 103915728511147) (lf 666609717644263436) (lf 103915728511147) (lf 103915728511147)) (lf 9002984002601856041108) (lf 3408183) (lf 1130522262853320712))))) (node (node (node (node (node (lf 286739) (lf 1103512759717183496) (lf 286739) (lf 286739)) (node (lf 103915728511117) (lf 792710507210866700) (lf 103915728511117) (lf 103915728511117)) (lf 66526963769429) (lf 3350935)) (node (node (lf 1187857) (lf 1130512368456482842) (lf 1187857) (lf 1187857)) (node (lf 136902151184567) (lf 882796793409601574) (lf 136902151184567) (lf 136902151184567)) (lf 1859683) (lf 94568469331996)) (node (node (lf 14564139157) (lf 1130525564072607792) (lf 14564139157) (lf 14564139157)) (node (lf 117111478853765) (lf 8781650087062056714310) (lf 117111478853765) (lf 117111478853765)) (lf 16040960209) (lf 1490998)) (node (node (lf 2885984291) (lf 693629116385280008) (lf 2885984291) (lf 2885984291)) (lf 13826089154) (lf 1126034063100707004) (lf 1884262))) (node (node (node (lf 1409392645) (lf 1103492968776024076) (lf 1409392645) (lf 1409392645)) (node (lf 7449468971) (lf 882806692101259286) (lf 7449468971) (lf 7449468971)) (lf 1794139) (lf 3490121)) (node (node (lf 14027202705) (lf 1130507971080994852) (lf 14027202705) (lf 14027202705)) (node (lf 4228309039) (lf 8781623053369664536624) (lf 4228309039) (lf 4228309039)) (lf 1099004218327990436) (lf 119857237147676)) (node (node (lf 119857237680274) (lf 16845832296) (lf 119857237680274) (lf 119857237680274)) (lf 127007486189767) (lf 2007251) (lf 7822320312737077985344)) (node (node (lf 6778363941) (lf 792708308187611144) (lf 6778363941) (lf 6778363941)) (lf 14027448519) (lf 3547567) (lf 8486484175180238897236))) (node (node (node (lf 73735) (lf 1103486372243030036) (lf 73735) (lf 73735)) (node (lf 11215908654132681342992) (lf 792723701350400036) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 6510321693) (lf 3408225)) (node (node (lf 10182981046450943836164) (lf 134702523793446) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 21475369008) (lf 972886383511928902) (lf 21475369008) (lf 21475369008)) (lf 1108016365720846502) (lf 9150449846254446313516)) (node (node (lf 4228112411) (lf 1130514570432561222) (lf 4228112411) (lf 4228112411)) (lf 48933166964745) (lf 2023543) (lf 8486484164185122619456)) (node (node (lf 126455515504802) (lf 7305793433487435923464) (lf 126455515504802) (lf 126455515504802)) (lf 15101206735) (lf 3326223) (lf 9150621013826612281444))) (node (node (node (lf 95118293049477) (lf 1103496267982045206) (lf 95118293049477) (lf 95118293049477)) (node (lf 1396180759362191382) (lf 7305703377987562766374) (lf 1396180759362191382) (lf 1396180759362191382)) (lf 1008928926708908190) (lf 3424633)) (node (node (lf 12282224791) (lf 138001058709546) (lf 12282224791) (lf 12282224791)) (node (lf 15235326147) (lf 891817186803892286) (lf 15235326147) (lf 15235326147)) (lf 7449894987) (lf 136350985551916)) (node (node (lf 12953313437) (lf 134704133898320) (lf 12953313437) (lf 12953313437)) (lf 119311039013063) (lf 206716307046488) (lf 8265123239698251857992)) (node (node (lf 1400875) (lf 6124985642184786214924) (lf 1400875) (lf 1400875)) (lf 46734814781461) (lf 3309863) (lf 138001058430984)))) (node (node (node (node (lf 1204357) (lf 1130488178260787212) (lf 1204357) (lf 1204357)) (node (lf 6936768500368374268044) (lf 101164465848332) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1549304248486494280) (lf 3522881)) (node (node (lf 3288473609) (lf 1103500666297057306) (lf 3288473609) (lf 3288473609)) (node (lf 4228210715) (lf 999890383721447462) (lf 4228210715) (lf 4228210715)) (lf 15504023779) (lf 9150449837458353291292)) (node (node (lf 14564139145) (lf 134702926594110) (lf 14564139145) (lf 14564139145)) (lf 954873085387358340) (lf 15973843152) (lf 126456051843126)) (node (node (lf 11476967587) (lf 7969732104954111623176) (lf 11476967587) (lf 11476967587)) (lf 1695823) (lf 210014640652382) (lf 136354072559706))) (node (node (node (lf 4630814725) (lf 1103500665357533196) (lf 4630814725) (lf 4630814725)) (node (lf 11879702699) (lf 828753601236353050) (lf 11879702699) (lf 11879702699)) (lf 52232909840411) (lf 3178833)) (node (node (lf 1812127763) (lf 1103492970386636836) (lf 1812127763) (lf 1812127763)) (node (lf 106115691372719) (lf 936853188446388286) (lf 106115691372719) (lf 106115691372719)) (lf 61029942616135) (lf 9150566931048665137180)) (node (node (lf 1279038238836817932) (lf 1130514569895690302) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 126457260597442) (lf 2023635) (lf 1572928)) (node (node (lf 125905692565637) (lf 909828288926007304) (lf 125905692565637) (lf 125905692565637)) (lf 14966972619) (lf 3227913) (lf 9150611997831264501844))) (node (node (node (lf 1122313) (lf 1103496267847827476) (lf 1122313) (lf 1122313)) (node (lf 11879686289) (lf 936849888569327652) (lf 11879686289) (lf 11879686289)) (lf 14832853149) (lf 3424613)) (node (node (lf 14295474325) (lf 1103490771497566246) (lf 14295474325) (lf 14295474325)) (node (lf 12953575601) (lf 936859785516154954) (lf 12953575601) (lf 12953575601)) (lf 9076870067985174806694) (lf 9150485875051465343020)) (node (node (lf 6375858207) (lf 1130525565549002822) (lf 6375858207) (lf 6375858207)) (lf 44535120437257) (lf 974951) (lf 123158724870216)) (node (node (lf 3288653861) (lf 7674737322161552801800) (lf 3288653861) (lf 3288653861)) (lf 1008921229322158224) (lf 3162391) (lf 1130484879457419272))) (node (node (node (lf 94568470151309) (lf 134700241584150) (lf 94568470151309) (lf 94568470151309)) (node (lf 101717107859607) (lf 882806693175001126) (lf 101717107859607) (lf 101717107859607)) (lf 53332690051161) (lf 3187075)) (node (node (lf 10134659209) (lf 1130517867088445482) (lf 10134659209) (lf 10134659209)) (node (lf 15235375299) (lf 999903577860980798) (lf 15235375299) (lf 15235375299)) (lf 893029) (lf 9150611975841031946284)) (node (node (lf 1286289) (lf 138003608305758) (lf 1286289) (lf 1286289)) (lf 114912455598217) (lf 136905573990584) (lf 8486529204579442917448)) (node (node (lf 11544125602) (lf 7010429357724455305228) (lf 11544125602) (lf 11544125602)) (lf 12544200348022960848916) (lf 3375413) (lf 1103490769484300296)))) (node (node (node (node (lf 1597587) (lf 1103475376589717516) (lf 1597587) (lf 1597587)) (node (lf 8707709974640019669132) (lf 6494001592850987663380) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 136903762026697) (lf 3227973)) (node (node (lf 1187981) (lf 1103473179177041956) (lf 1187981) (lf 1187981)) (node (lf 12953559213) (lf 999900283755282474) (lf 12953559213) (lf 12953559213)) (lf 15504007331) (lf 8412616103305648078876)) (node (node (lf 10404368998033204142098) (lf 138001998348358) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1026937276696404100) (lf 15839396016) (lf 8486457137089800208438)) (node (node (lf 12013854883) (lf 7010510420318724866056) (lf 12013854883) (lf 12013854883)) (lf 7449747535) (lf 3195139) (lf 126459138850916))) (node (node (node (lf 13221568645) (lf 1130534357749841932) (lf 13221568645) (lf 13221568645)) (node (lf 11745452199) (lf 101165405372442) (lf 11745452199) (lf 11745452199)) (lf 9224371956933029675162) (lf 3391829)) (node (node (lf 14161191059) (lf 1103503965503078436) (lf 14161191059) (lf 14161191059)) (node (lf 105565935550622) (lf 1071961177267748926) (lf 105565935550622) (lf 105565935550622)) (lf 108203214782563847118798918) (lf 100067101294636)) (node (node (lf 14832345243) (lf 134702925938750) (lf 14832345243) (lf 14832345243)) (lf 44535120453701) (lf 2056371) (lf 126456722931776)) (node (node (lf 125355869642884) (lf 101164197412872) (lf 125355869642884) (lf 125355869642884)) (lf 16040845519) (lf 3195149) (lf 125359358771296))) (node (node (node (lf 13490004101) (lf 1130494776001740822) (lf 13490004101) (lf 13490004101)) (node (lf 12282388627) (lf 1071957877390688292) (lf 12282388627) (lf 12282388627)) (lf 1008927827197329564) (lf 3539303)) (node (node (lf 1237015) (lf 1103500667102363686) (lf 1237015) (lf 1237015)) (node (lf 869299194305118384) (lf 114361558171728) (lf 869299194305118384) (lf 869299194305118384)) (lf 8121032807) (lf 123156845821996)) (node (node (lf 1826975) (lf 1130517869235929162) (lf 1826975) (lf 1826975)) (lf 57730333810761) (lf 16712130743) (lf 116561655005256)) (node (node (lf 7046832167) (lf 936823496263729160) (lf 7046832167) (lf 7046832167)) (lf 5704933395) (lf 3293463) (lf 1103472077786349576))) (node (node (node (lf 9961593105864873607174) (lf 1130493676758532122) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 135801968320663) (lf 972878685722574886) (lf 135801968320663) (lf 135801968320663)) (lf 1585320401323098192) (lf 3416479)) (node (node (lf 1777815) (lf 1130534359763107882) (lf 1777815) (lf 1777815)) (node (lf 55531042021381) (lf 891820485338775620) (lf 55531042021381) (lf 55531042021381)) (lf 1941677) (lf 7822284278442500816950)) (node (node (lf 15100780689) (lf 6124949611188743929864) (lf 15100780689) (lf 15100780689)) (lf 936859236700815496) (lf 2056429) (lf 119860995244116)) (node (node (lf 26941055131661) (lf 7674512144379207122956) (lf 26941055131661) (lf 26941055131661)) (lf 121510330671253) (lf 3506485) (lf 1103496267042521096)))) (node (node (node (node (lf 872488965) (lf 138001058463756) (lf 872488965) (lf 872488965)) (node (lf 4228259887) (lf 855785094202769428) (lf 4228259887) (lf 4228259887)) (lf 15101272265) (lf 3211591)) (node (node (lf 11879456905) (lf 1130500274499485732) (lf 11879456905) (lf 11879456905)) (node (lf 1564735) (lf 7969849220534656024624) (lf 1564735) (lf 1564735)) (lf 13134550210374361710628) (lf 123155772080156)) (node (node (lf 120407194820755) (lf 134704671424600) (lf 120407194820755) (lf 120407194820755)) (lf 12027736542807803314182) (lf 203417570787410) (lf 136351656640566)) (node (node (lf 1351717) (lf 828759097586614280) (lf 1351717) (lf 1351717)) (lf 6375989319) (lf 3285391) (lf 123159530176596))) (node (node (node (lf 11074183301) (lf 1130494775867523092) (lf 11074183301) (lf 11074183301)) (node (lf 16040452263) (lf 7969741127546529169444) (lf 16040452263) (lf 16040452263)) (lf 6510321755) (lf 3277145)) (node (node (lf 14161240211) (lf 1103512761596231716) (lf 14161240211) (lf 14161240211)) (node (lf 1581121) (lf 999906881764573252) (lf 1581121) (lf 1581121)) (lf 127008828350631) (lf 8043645201829859950636)) (node (node (lf 14832345229) (lf 1103496271069052996) (lf 14832345229) (lf 14832345229)) (lf 48933703852103) (lf 9224480056518695862450) (lf 9150539929242110165056)) (node (node (lf 100617059360931) (lf 7969849198544423469064) (lf 100617059360931) (lf 100617059360931)) (lf 1513254010252492816) (lf 3211535) (lf 136354743648356))) (node (node (node (lf 1206980094371930116) (lf 138001058545686) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 20669825044) (lf 972867686445547556) (lf 20669825044) (lf 20669825044)) (lf 123710025195727) (lf 3391859)) (node (node (lf 1252030385236402182) (lf 1103512761730449446) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 5033746499) (lf 122058139566174) (lf 5033746499) (lf 5033746499)) (lf 7047258185) (lf 8043735273822407524396)) (node (node (lf 12819095703) (lf 1130534361910591562) (lf 12819095703) (lf 12819095703)) (lf 99135754527527676485877768) (lf 66528440295513) (lf 119860189937736)) (node (node (lf 7046733833) (lf 1071931485487693832) (lf 7046733833) (lf 7046733833)) (lf 14698569923) (lf 3440925) (lf 1103475376321282056))) (node (node (node (lf 1433759) (lf 134702523695130) (lf 1433759) (lf 1433759)) (node (lf 9076626847213796245654) (lf 7305766428382346068006) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15101305049) (lf 3383707)) (node (node (lf 1515669) (lf 1130512369932877872) (lf 1515669) (lf 1515669)) (node (lf 117111478853827) (lf 7969930297422576746566) (lf 117111478853827) (lf 117111478853827)) (lf 7449927759) (lf 8486367065097252634678)) (node (node (lf 1843393) (lf 6493920521460625080328) (lf 1843393) (lf 1843393)) (lf 1663051) (lf 2007229) (lf 136353669906516)) (node (node (lf 97318390292621) (lf 8781316788803793485836) (lf 97318390292621) (lf 97318390292621)) (lf 9003002017000365523092) (lf 3424567) (lf 1103503963624030216))))) (node (node (node (node (node (lf 548883) (lf 1130534357481406472) (lf 548883) (lf 548883)) (node (lf 130304007577741) (lf 855785093665898508) (lf 130304007577741) (lf 130304007577741)) (lf 66526426865737) (lf 3375425)) (node (node (lf 1140957193) (lf 1130514567479771162) (lf 1140957193) (lf 1140957193)) (node (lf 16711622839) (lf 8191246172719034187814) (lf 16711622839) (lf 16711622839)) (lf 6913040483) (lf 7084369465202851627036)) (node (node (lf 1515657) (lf 134701986414640) (lf 1515657) (lf 1515657)) (node (lf 125907571875973) (lf 8191327257303536304202) (lf 125907571875973) (lf 125907571875973)) (lf 16040960177) (lf 119858981978166)) (node (node (lf 2886000675) (lf 6125057697579801018376) (lf 2886000675) (lf 2886000675)) (lf 14631420107) (lf 7986864191) (lf 2031736))) (node (node (node (lf 2483134469) (lf 1130514566540247052) (lf 2483134469) (lf 2483134469)) (node (lf 4228243495) (lf 909828289865531414) (lf 4228243495) (lf 4228243495)) (lf 52233044189259) (lf 3162443)) (node (node (lf 1204243) (lf 1103489671851704356) (lf 1204243) (lf 1204243)) (node (lf 516151) (lf 882809992917844030) (lf 516151) (lf 516151)) (lf 9003074083391570215076) (lf 123155772080156)) (node (node (lf 119857371898002) (lf 138004682702958) (lf 119857371898002) (lf 119857371898002)) (lf 127007486173379) (lf 2007219) (lf 8265042170506912530496)) (node (node (lf 827429) (lf 855785093397463048) (lf 827429) (lf 827429)) (lf 14966989007) (lf 3383707) (lf 9150566961834990714964))) (node (node (node (lf 188423) (lf 1130507970007253012) (lf 188423) (lf 188423)) (node (lf 11879702701) (lf 855785095276511268) (lf 11879702701) (lf 11879702701)) (lf 6241820701) (lf 3440993)) (node (node (lf 10537312403) (lf 138001058676774) (lf 10537312403) (lf 10537312403)) (node (lf 12953575613) (lf 999907981276201030) (lf 12953575613) (lf 12953575613)) (lf 1071983720075411622) (lf 109962706092076)) (node (node (lf 6375596059) (lf 1103496271203270726) (lf 6375596059) (lf 6375596059)) (lf 57729259986953) (lf 991351) (lf 8486511185782886891584)) (node (node (lf 126456052375714) (lf 7674728314962298044424) (lf 126456052375714) (lf 126456052375714)) (lf 15101206729) (lf 3178773) (lf 1103458883646619656))) (node (node (node (lf 774704907479523460) (lf 1130517865746268182) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 101717107957927) (lf 7969786164642314584102) (lf 101717107957927) (lf 101717107957927)) (lf 123160269275294) (lf 3449251)) (node (node (lf 100615985488019) (lf 1130507971483648042) (lf 100615985488019) (lf 100615985488019)) (node (lf 13624729795) (lf 8781541996272953114686) (lf 13624729795) (lf 13624729795)) (lf 7449698347) (lf 8486484153190006341676)) (node (node (lf 15100797085) (lf 138002668781648) (lf 15100797085) (lf 15100797085)) (lf 114912455614601) (lf 136905708437720) (lf 8486484168583169130568)) (node (node (lf 368683) (lf 6272559594774731063308) (lf 368683) (lf 368683)) (lf 48933972254741) (lf 3408169) (lf 1130507969201946632)))) (node (node (node (node (lf 1335429) (lf 1103472078054785036) (lf 1335429) (lf 1335429)) (node (lf 8707709976289488486564) (lf 891789699013197836) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1549304248956297288) (lf 3547567)) (node (node (lf 5435957257) (lf 1130525562596212762) (lf 5435957257) (lf 5435957257)) (node (lf 21072691242) (lf 8781650069469870669862) (lf 21072691242) (lf 21072691242)) (lf 15369789635) (lf 109961632350236)) (node (node (lf 972878684649324680) (lf 138001461477438) (lf 972878684649324680) (lf 972878684649324680)) (lf 1026930679425286276) (lf 15973843120) (lf 116560447045686)) (node (node (lf 12013838499) (lf 738665112659066888) (lf 12013838499) (lf 12013838499)) (lf 5436465227) (lf 210014640652350) (lf 125359358771296))) (node (node (node (lf 9463472261) (lf 1103503963892465676) (lf 9463472261) (lf 9463472261)) (node (lf 11879702695) (lf 855785094605422618) (lf 11879702695) (lf 11879702695)) (lf 50033349713947) (lf 3211601)) (node (node (lf 10134659219) (lf 1130514568150859812) (lf 10134659219) (lf 10134659219)) (node (lf 106115691372703) (lf 972881985465417790) (lf 106115691372703) (lf 106115691372703)) (lf 61029942616103) (lf 8486529180390187106332)) (node (node (lf 10537361557) (lf 1130517868430622782) (lf 10537361557) (lf 10537361557)) (lf 126457663258823) (lf 2023603) (lf 119859653066816)) (node (node (lf 94569074278532) (lf 936849886690279432) (lf 94569074278532) (lf 94569074278532)) (lf 16040714443) (lf 3260681) (lf 125358956118106))) (node (node (node (lf 4899020805) (lf 134700107366420) (lf 4899020805) (lf 4899020805)) (node (lf 12953460881) (lf 972878685588357156) (lf 12953460881) (lf 12953460881)) (lf 15101305045) (lf 3457381)) (node (node (lf 14295408773) (lf 1130512369261789222) (lf 14295408773) (lf 14295408773)) (node (lf 12953559225) (lf 999910180299456586) (lf 12953559225) (lf 12953559225)) (lf 66527500755045) (lf 116559775957036)) (node (node (lf 1302683) (lf 134703462809670) (lf 1302683) (lf 1302683)) (lf 57730333745221) (lf 974903) (lf 125357748158536)) (node (node (lf 2617548809) (lf 7969885227341442498568) (lf 2617548809) (lf 2617548809)) (lf 1728595) (lf 3211543) (lf 1103464381204840456))) (node (node (node (lf 253969) (lf 137998776467478) (lf 253969) (lf 253969)) (node (lf 135802102669479) (lf 891813892429758502) (lf 135802102669479) (lf 135802102669479)) (lf 53332690018385) (lf 3219847)) (node (node (lf 12416376981) (lf 1103500667370799146) (lf 12416376981) (lf 12416376981)) (node (lf 8338874188302428700867) (lf 1071961172301643838) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 892973) (lf 9150620983040286703660)) (node (node (lf 1581213) (lf 1130534363252768862) (lf 1581213) (lf 1581213)) (lf 119310502109321) (lf 2056411) (lf 9150611991234194735176)) (node (node (lf 11678343330) (lf 7231790286609372577804) (lf 11678343330) (lf 11678343330)) (lf 12544200349672429617172) (lf 3391797) (lf 1130512367248523272)))) (node (node (node (node (lf 1597603) (lf 1130496974353940492) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488437388) (lf 828753600833699860) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14564368585) (lf 3260741)) (node (node (lf 11879456909) (lf 1130494776941264932) (lf 11879456909) (lf 11879456909)) (node (lf 12953559197) (lf 855785096081817648) (lf 12953559197) (lf 12953559197)) (lf 1876069) (lf 9150485866255372320796)) (node (node (lf 87421711769747) (lf 138002266783818) (lf 87421711769747) (lf 87421711769747)) (lf 1630279) (lf 974947) (lf 119858981978166)) (node (node (lf 15235080355) (lf 7305658325498614562824) (lf 15235080355) (lf 15235080355)) (lf 5302214727) (lf 3227907) (lf 136354743648356))) (node (node (node (lf 10000375941) (lf 1103466581033435156) (lf 10000375941) (lf 10000375941)) (node (lf 12819226795) (lf 972862188887408666) (lf 12819226795) (lf 12819226795)) (lf 9224362949183415074970) (lf 3490133)) (node (node (lf 10403111059) (lf 1130525563267301412) (lf 10403111059) (lf 10403111059)) (node (lf 105565935485086) (lf 891820490707484740) (lf 105565935485086) (lf 105565935485086)) (lf 108203214782563847118798886) (lf 8412535047308448284716)) (node (node (lf 86322065875085) (lf 138001460822078) (lf 86322065875085) (lf 86322065875085)) (lf 48933166964805) (lf 1859795) (lf 136352327729216)) (node (node (lf 1368103) (lf 1071957875511640072) (lf 1368103) (lf 1368103)) (lf 8781650092566125297862) (lf 3244301) (lf 126458870415456))) (node (node (node (lf 13490069641) (lf 1130496975025029142) (lf 13490069641) (lf 13490069641)) (node (lf 2523172) (lf 855774096133701668) (lf 2523172) (lf 2523172)) (lf 1826911) (lf 3285391)) (node (node (lf 10256632915856606773254) (lf 1130525563401519142) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1597507) (lf 1071971072872398928) (lf 1597507) (lf 1597507)) (lf 7047274569) (lf 125355869110316)) (node (node (lf 10671579287) (lf 1103500669518282826) (lf 10671579287) (lf 10671579287)) (lf 48933703852041) (lf 16577781943) (lf 8412670170690432434248)) (node (node (lf 7046750217) (lf 8191327221019652587528) (lf 7046750217) (lf 7046750217)) (lf 14698586323) (lf 3326231) (lf 1130493675550572552))) (node (node (node (lf 1302673) (lf 1130494776270176282) (lf 1302673) (lf 1302673)) (node (lf 7010591510958326464662) (lf 999900283486847014) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 123710025179345) (lf 3441021)) (node (node (lf 12416376969) (lf 134702523875376) (lf 12416376969) (lf 12416376969)) (node (lf 11953868501719538221060) (lf 7969930296323065118788) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 15906676909) (lf 8043645207327418089526)) (node (node (lf 15101075613) (lf 6493884492663606050824) (lf 15101075613) (lf 15101075613)) (lf 972888033719779464) (lf 2056381) (lf 123159530176596)) (node (node (lf 26941055082509) (lf 7969660049559096819724) (lf 26941055082509) (lf 26941055082509)) (lf 9003002018649834406084) (lf 3522869) (lf 1130517864806744072)))) (node (node (node (node (lf 1409359877) (lf 1130507969470382092) (lf 1409359877) (lf 1409359877)) (node (lf 7449485359) (lf 101165002719252) (lf 7449485359) (lf 7449485359)) (lf 16711950553) (lf 3227975)) (node (node (lf 14026940553) (lf 134702523777060) (lf 14026940553) (lf 14026940553)) (node (lf 4362592311) (lf 855780693203468336) (lf 4362592311) (lf 4362592311)) (lf 130307497435301) (lf 125354795368476)) (node (node (lf 86871888846994) (lf 134705074077790) (lf 86871888846994) (lf 86871888846994)) (lf 12027736546106405347334) (lf 2023669) (lf 8486484158687564480566)) (node (node (lf 303139) (lf 7010555456314998652936) (lf 303139) (lf 303139)) (lf 7449731143) (lf 3318163) (lf 125358553464916))) (node (node (node (lf 13221666949) (lf 1103475377126588436) (lf 13221666949) (lf 13221666949)) (node (lf 16040583343) (lf 747687705076613156) (lf 16040583343) (lf 16040583343)) (lf 6241869909) (lf 3342681)) (node (node (lf 7748434236364146507923) (lf 1130534359360454692) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 175926223028272) (lf 107764488405060) (lf 175926223028272) (lf 175926223028272)) (lf 135805726941351) (lf 8265006130714777223212)) (node (node (lf 8117414155484147122316) (lf 1103500669115629636) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 57729796874311) (lf 2040053) (lf 123158187999296)) (node (node (lf 127005875298467) (lf 8191210127429340741640) (lf 127005875298467) (lf 127005875298467)) (lf 1513262256791076880) (lf 3244303) (lf 136354877866086))) (node (node (node (lf 1206988890464952324) (lf 1130507970141470742) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 1499191) (lf 828755801064947750) (lf 1499191) (lf 1499191)) (lf 123160269373646) (lf 3252619)) (node (node (lf 10256632915856606773254) (lf 1130534359494672422) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 13356277955) (lf 1071978769453793374) (lf 13356277955) (lf 13356277955)) (lf 8121032777) (lf 119858310889516)) (node (node (lf 14966579351) (lf 1103500669920936016) (lf 14966579351) (lf 14966579351)) (lf 114912455614661) (lf 1693419988264484952) (lf 123158724870216)) (node (node (lf 7046832137) (lf 5534689831825006821388) (lf 7046832137) (lf 7046832137)) (lf 14698569875) (lf 3359011) (lf 1130496974085505032))) (node (node (node (lf 1695903) (lf 138001058578458) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651826838) (lf 8191210143922015158310) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15101305041) (lf 3408255)) (node (node (lf 1777813) (lf 1130514568956166192) (lf 1777813) (lf 1777813)) (node (lf 125907571876035) (lf 936857581124190278) (lf 125907571876035) (lf 125907571876035)) (lf 16040911055) (lf 9150449851752004452406)) (node (node (lf 1008911880251736208) (lf 666607518621007880) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 6107521091) (lf 1941725) (lf 1785946)) (node (node (lf 95119232770189) (lf 6494001588452941152268) (lf 95119232770189) (lf 95119232770189)) (lf 9003002018649834291348) (lf 3522871) (lf 1130525561388253192))))))
set_option maxRecDepth 524288 in
private def p22960 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30be3198c2d8c0a16e2615c3a518530b7c1944c27812e080c1284be1812e080c5f04c25973221ea332c6650c15308e0c9823503dd308643b81d310f5307e235845e983b08bc0e14c1b8ac230662b986630cea19ca2f4c6590bd1305e03a8b7d96fa014a60ac22f16e9304e16482b29823151c2b04c0f82a62e645c78ba5002600345cf81ae843f087c46146658cce1992606c88116fe217a605c85d18132dfc43f46358cea18d2603c1ef11cd3016496839b12712ee60ac82ba970b07b40f5801300fa2daa5c1c14f0162049a5bfc15716fd24962b78924908f15bc00e801f103e211c492c0b1026e049233dc67d0cf62d9a2e4c5c90cde16aa15ec87909ce221a048c2410122167c5c188c703aa2492048cb830a6a14a411f81530576024413e88c703a603c43f24091847e054c15d8b83170a09cc6028503038a0e341d483b500262e3c5dc82bb04e60adc15e885d008e239448d821b01220912602c5c309fe026c0414c038aea2c7c28a4c018752020a5dec04711e22ef40a580de97f30e741cc8bf884d7057413582ba912f076444b4b83970608fc5c845e3871616761d1851089fb167402485c10bc601d427e81ba9707090440841f3970607cc40b4bff8ade23ac59f88e897f7197c2f04bf781ae215a5fac08d01121f225f8c1cd03a61f5a5c1c1f703ea226a2d6c65f0b5916662b787f3167e1fba10fcb830b3e2fd42ba856f10aa2fdc2cf885517e2011c5c58bfb043e01d42df85990ba20b2c159825f01ad2ff627388d097f715bc1cd839f17f3234459f88ce97ef052c5dd88d68bd7011c2f54bf5811a041c3ed4bf1814e02b45f84bf3812201d2300c67d0c012fc65c7887697df01fc15d4bed84ae2fae5b28560902315d428741f383e620425f4c5350a52054c5c8827d05752f9e46884b312892f9633785b4962714742b98b130cb52f8e2d38b6697c300e40334bdf81e21f7a5eec3b117892f6e2dd866d0b652f661d18bc897af0e6c1cf89448b43188c03a85a10b892f562cc8bd38b7e01d25e8c075063616fc5e7c65f0c3d2f36024804b119d2f2e0c081ee979315bc1c34bc785ba0c825e2c56f08d12f0e00981ee978315bc1cd839f175b23fc59f88fc903b2cfc4a6459f8b3e2e7c5c28bad103a23925dec0a7015a2e3c43c481d977a2e2c2cf8bad0476054c15b82bb04e6207442e8bc10286011c04481f5057a08945e18083071a09125e1c575014614425e0c87f177f05bc5ca4bbd975a23e25d8c3a301052eb611d8b908b3f08ec5d6818b1762054c2cf45eb8bd601d25dbc65f0ba12ebe2e8865f0b7d17ae2ce85c08b87170c3f2459f847602545d6818b00722e2c15b82bb01060af41398ba5175e07c40e28bbd11f20e34298852909860e94192805910ba011c2cf45c383be24922cfc21f176e091603a85c3048a167c2f54bbd90ba050c43f4bbb963e14425dccbb9111e052c4284bb98286051c4354bb7812202343fb4baf831600e40d74bad82a62eb22e6c66d0b992eb611d82bb04d22eb40178bae976b01d45becb7d0b512ece11d8bb184d2070a5d6c5770aea08ec5d6820f056e02540b78066975f228447c81d90fc92eb60c981ee975712ac1904ba9859209a4159459d8b3a174c06b4ba78286035a5d2c13117292e8e5cc8b9e974319bc2ed4b9f8aee15d41098217046e2e760c681ee97370eb4234461b8cda186a5ccc15304622e5e16682b697172e2c4934b958ade048a5c5cb8b17212e4e03b82509723054c16582b6971f05645b54b8b8462242c11d8b8b11bd2e362e986570bc52e2e08381d3100d2e262e6866d0b512e1e33785c88bcb167c2f24b7f8ade2dfa5c2c23703d506d658f896e836306c400781b4970709ac16582b2970311a44b74b7f816e049a5bec66d0b752dee2b7839d07322de64a98b3f12b92dde03b807905752dd60c581c296e72c3c2af4b7185be0cb25b7c01116db005c0d74b21806a2c822d3c67b0b4e19c6338857296d715bc09342b5876211a2159c2b500fa0aca2ffc23f0a0601fc15b45a58b4a17fa5aacb550c01065e0ca81970a79159e29f84150acd2da62a1858496cf151c2c84b658cc617be33a85ee8b4719942d1860b057d164e2c9862d07792d8e051817e96c3058415b808108cd2d7e0c8801896bb153c2c84b5b8c0e17e633e85f896b310845a745f18be20b042d1860a96af19ec5aac67d0bd919de2b986770be12d4e0dc826296a302841284b4f8a7e159a2eec5dd169b199c2f84b4b849e09240414b49852e1612238c4710c8f19943338646968f1504250857f07ed2d162a782a304c52d0e006801506192d061d88b28967f0eac173838a967b1df459dc4db0ef127364e689d3067e273a4e6cb3913aa0d0c4e644618762057c2304b3986aa0cf44e84b378c422cd632b85d28c9b15cc32686778cce19da0c8c18f032214f2599c3ab06512cc61d6838a965f159c2a98330965b143428a823316570ed40414b2982aa1182320c01501a515b633686408837106c2b64b278a7e15b2592c07d02fd2c8e04e805888c711fc2c2438385c20e0a22fc46300fe117a590c09f06da016258fc155163b11ec1d3846496370e941b3832a87070e8c1c14b19874a0d9c1944b178ae60afc33986750c112c5614c8584962719f43384b118b1e2c3e3308b0d8cfa19ea1edc54b0ac50f661ec83db0031) (q (ReplayFast.packedGroup 6 0x328a656c1df126d20660468087103132ae47f8ca983a62342653c5750a29329663888ea9943077c4794c9f8aee15d40f581ef010606346504c97872601141a0831e98e3308c6384b91992e2e4411f8ca512652e4665289331722248264bc56f192e327c216892d047e2e4448b4ca5851a23c46118239194707bc46b818d039e22da650c099042d327e146842d0ade325c64ec8eb184608e46384c9b875214c42948c23047232662648502992f0ebc1c34c7183de23440c680df839e22ba06ac14f01be023404780d510f6222c5ec850918e132466118c90989b249447e8509129103560aa815301be023c06a8c23189a32441468939125e2f641d04c7f926624bc2168c7e992b23c4476842d17b223aa626c15301be023c04680d51846324c64a850918993256146892e9927238428488ec81bf03540a7807f00fa15bc06f8c93110a2cfc4928c709927037c06a8c2300fe01f40a98155191a24942b78c8d167e3244649828d0741324e14689389923239c647c8f10b1623d2646c8e9051a24aa645c115015a0a3442f4c898006014a2e2c5c500e9321e435842d10c5320e32f8596925321bc4944b798ade2de2637c56f125624cc59f842d12590aae5ff842d11e1037e63780df01aa308c0a982aa9253239c11289388557239c49c82ab0743139c49642ab81aa308c1558141008a31bc06f893911ce089403a807f00fa15bc1c583a105c224a2637c0d51846037c6378c8711e931be06f8c6f051a31c606a8c23029e319e15e8892978301dc034486f8446319a1d0c5bf0cbe187c16b8017008a0cec631831a8643097c0e142ab81be0e7c1ce815512dd037e190807f0ade142406f839707220e1c4aa40df864201fc03e85090a0612ac06a8c23028201142b783a101be23cc4b38223068201d42df865f0c3e0e1c18d82dd12b5037e1d0807f00fa140c255814f01aa308c0228347063e050430f86210cbe195c2df85d300ea088c43c815110ae02b415580de87430c8406a814f074222045d4887e87430c8403f807d0a12140c2558141178224dc4b3815d06820e844374bc180fe01f428184ab028201141a3815302a2217c0568bc0983f307c1e04c61975224821d0c0ad074131662d68630874301145e0432181aa053c0a0807f00fa0114190887b074223ec0ae81610b3e21644828503124a02b4255890911fa0d1c1ce8bc181b22cdc18f43a181aa0c8403f807d0ade0e845e0890b124a23f41cb838711fd0e8606a8c230642238403f807d0ade0e8447e8b3f11fe249462bc4e712150e8606a8c23064223841118141008a01d42df865f0c3e01fc2b78909068e0e8418d82d705ba315a1d0c07f00fa12ac2568c70864303540a0807f00fa01142b783a10a0612ac2608c59043a055463080750b7e197c30f8c8303be2f1c4ad832105ae0e2a641c14f01aa308c442828d11d131a65e4894498c301fc2b78c61129a0e646344c6180fe15bc1ce839718c131660aa83a101aa01fc03e8503098212ac6118141008a054c63e8937125624cc1a3839d1757168418f4687851a23c21d0c0d51846167c63e814f008a2eac62c8045029e03542cf8c2318fa2eac0a08c8709ce0e8403a85bf0cbe187c1d0858b09f6055403f80450ade256459f838b129a0b5c1708686874315bc1d08c82990f0554642c58b11e1320e1cf81551039319659f89589757308c0aa88811272239c499815110be02b4273814118ca01d42df865f0c3e2eac12f85ea97af2f5c4a9839712b932062dd807498ff2f644964c7d98da087447340d582a20352632c56f07320e744968941967e24aa450c8a1045208ac46448a191be089c49c481d903a2562343cc65128109162c588e681ab035442a81d710dd035629a852901aa09146408c7f053a0a040a781d71122073c0e9826102aa31f403e828d113a228416986f70226116434381670df1228647281ed114132061508c7f848a035403e81d717d224da32ec6750cba147263ec1d712d931ee23583c098f30554447424581aa01f45f488c9054209125fcc28d118109160aa88d717f201f406a8be9119214d42948281029e21dc0a0807f008a15bc63c88c103de07ac00b81f10716234421686f70496230c046821d04891bde2b782a70ded31e603e80d517d223240a7828d10ed31de16f83f3061931d60e98c7383ae2422603c07d0302061c60348bf91ea07b445f4c718a06242a637c07f179131b6111821b11f524962608502907b007400f8813124a20f2635c04500460d4c0294bf98ade2fe2634c3871289319e11588f4975701fc03e856f125a2cfc1c5892b002e0b5c5d581ca98cb0cec18d4c63895607125bdc3a116f531861c3895898bf07b44794c5d83ae24da5cec8fb04c2216244ec89d173a238262dc2330a05316662c889283db06340f64c59851a23d262bc38b11fd185632f861498ab06341094c538c0a188a628c1fd03d52f6e5ed8074989f08cc2864c4d91c2312e14688fa989319941624c47812e09420f6c1f903d9311611e850e9767062c5d94c43808a021c02d8053188316b42db4c3f815a035a61cc0a1187130f60ac8c3b84620ada61cc14f16d6004c5bf85350a522e64140822f0106071461ac4ff0a6214a42ba8c34986f090c1624c3589860e942864c3385420afa618c22d03dd148629885210aea128a301c6750c05) (ReplayFast.packedGroup 6 0x12cc14682a70b1623c45e581ba975305140018045075e0ea41d9895511a6252416e822700ea16fc32f861f00120c6c1a38966801312c44b34003800600241c68bc480130024464800301aa15bc5d48468983f18b41e04ba984d60ec41da83ad125624e449684b305ba335c65a48ab8c3a188e33786288013000c06a8009071a0e441ca838f18fe2de2004c00301aa15bc004846881bf08b40414009828a000c02283b1076a228403a85bb0cda18b40048c1f119d00261da83b1075a22ac1468145008a01d42df865f0c3e2ea45ea84b303da32d406f40038c4600240018bf998ba2322004c56f07260e3c40e40038012188c00188a117f2336a637c0a101052fe62b78b3f028a011403a8bf918de0a342de866f0c5209ac66e8ba898df0ccc16b832897f331bc14685bd0cde18a413580d511760e045ff48bb845a317a001c0d50ade31841198b3f18be000c5fc814504d6011411380750b7a19bc314881f06b20e044ad481f808a164a001c145008a000c40f88db06b2230445d822300e9317e0f58b7d849a020a45dc04516f9207e0eb81cf11760a3462f40098c4609ac022856f01020e3400489331256051c59f83b3125a228449c80750b7616f4336866f0b6618a41c08003103e208e27388e6903f2ef40f58bab103d00261c6862304d601142b781451046228403a85bd0cde18a466d8b3f19c2002466ec58b07022562004c623008a09ac411838d028a228403a8cdb19be337419985bf0cbe178416b8009065a12ac15381ba99c30a345d44cdf91ae162c46f4cdd8b7619b4316838d077931be2dd866d0b5231ba66dc94d0b16254a411c145071a02041d783b3128a233c11380750b7616f4336866f0b6618a41c08003051a23a45de81eb10462eae0f8805e91570a3447481cf03da22aa311c045062e0e441a0862318c2228466d8933028e2eaa66dc3170c4631844508341072201140a28bab80ea16fc32f861f175533664608bbd10252eae18b8319063e0b5c16e8cc717ce2572311c3410722011431189331192051c66c8939114212cc5d54cd9872209ac1d7892d05ba335c65a84b1126d335e30e8c9d8cde18a41c04c2d903e2ef4473462387220c5c1dc8045028a188c45083b7185a01d264ac015071130b62df865f0c3e0d041c880451929188e1d7814501020d041c8804519aa01d41118227193a230416e8bbd03d60c6440981f10c4630b465f4cd5808a16fc32f861f0632334e16e828d1939330e03a8baf01b109ae135856f01aa330c2344cd185ae0b746638954999b09cc15d4ccb812e32aa664c56f163e2e644974cc78ade0e2a661c26b076a0e9c65d4cb3874e0ec44a44cab845e020a651c56f163e32664158bbd11d9325e47a8bbd10693186298852918c132261a683ba924b08f44924c7f8a6214a4119850317ba1322638c50903ae259a637c045191131861198c9898a30e9c1da8968983f15bc60f4bc581aa2f1260fc341183d2f561158145008a01d42df865f0c3e03542b788eb11822f5415a88e897ab03542b784b3196a2c744764ba991ea308c46f81cf117d2e465c8894511d20e3c64d894897230c5c1cb839111d6326c4aa491b843a089c46149158aea08e464f851484d72e441358915051a24cc48d8ba8922b09ac4788c2311ae24541168ca2977b08b46284ba991ae31842cf491b922a03541188cb3056d24560e9890484d72e441358915051a246c0478bd518fd246e1358b9118e224541468939044a2dec0a380450ade01d42df865f0c3e246c2cf8c6f1956333c497491b97222dec0a3826b18e224541468939044a011403a85bf0cbe187c06a822f198a246c2b78b3f1956332248dc92f1752246a48acc71177a31c46638915011a023c63f8b99198524561358b91198e24e4112856f18e22cfc5bd8147008a01d42df865f0bc224546668c971996333e1d18386992f2dec0a38939044a011403a85bf0cbe187c66784b3192d333e464821f843e231a666c8cf03a623f248acb9116f6051c1358cc71272089402280750b7e197c2f0861f0ade31c459f80d5198a33342b78b3f01aa32ac49582b705922452666c9491997089406a804511a624bc0c384b30576097c0dd4cc9973224aa663c28d04d533161d18cbd814a020a655c045068232562b7831905ae0e22135cb91197a09ac61188e717ab2e642cf426b997a09ac5ea8237045a23240e988fa97ab09ac638856f195524e65c5893884d732f46388b9116f6051c02288f51182239c1148cc5192a2f541354cc598e22ef62b78cc484d7174406a82bb04be2ef442b826b11c932f6638856f197a3316040838699872f644804c9581aa02140468087011e325404183a3120231444154cbd972231c42c58cbc997f007402f4cbd8ade23d4655c1ef002e0e22638c42d18e232f4496823b046232aa65ec42d197e32f2660c28101e609e265fcb9118e210b44ae82370b1624b265ec28d11d532be051808298e32e44216895d18e223ac1128b7b028e01146578075011a23fc5cc828d125932be5c8842d028e035402285bf0cbe174465f892d05760adc12f8cbd195e234265fc58b12b931c62168c70997b074c48b82c911fd32ee2ba850c99730ebc5e44cb5871e011416e8cb4996f011465ac341063532ce164892099630e3c2c94caf84e630fc643459380ea164c2dd4ca39846))) (q (ReplayFast.packedGroup 6 0x88c1d0482b80060ed42d083af071a14241bf80d50ade20ac4688887044e2272415c003076a16841c6823301aa15bc4158127002607bc47c8223044e230247cc2dd068214241bf80450c3f01d42df865f0c3e0c62415c003076a16841c6850906fe21dc113821f09622242004c50906fe08cc06a8009125e31bc0018881108e01141c683af076624b447c892a8bb721dc0eb8890801314241bf8009046624da1bfc00301aa021c047882b174a222a004c003076a16841d9838d0bb6088c28480d5008a15bc03a85bf0cbe174400488490742222c5bf812706fe219a424c00301aa01142b7888516fe049c4308013014e035c12f8c1c86ff029c06c40098bb6088c00183b50b420e3402280750b7a19bc2ca83b3075e14241bf88fb11a600244aa437f80060354022856f110a233c4a28127030e0dfc05380b10016007c42448fb80060ed42d0838d074122765bf812710c6029c40ec2610bd5176e284823301aa227440e8c2311da176c47d8909814232aa47dc00310f215bc06a81270162210400f8045075e0ecc652886b11f30dfc457c34100a60c6440fc61b0b511bde00180d50ade220437b88e6903b2274119800301aa2074630831718be2ffc47688c111e60e3c113835917ba168440f481d913a08cc00183af076a0ecc40e886b194a16841138008913b021c0478c9880130e3402280750b7e197c30f83a100122f1a435c00301aa15bc44286f711d1207600180d50ade21dc46086f79786049a2d0c149029a21ac5bf888e87430d0440f426b91d607b4457421f808a168465a400381aa000c042808d011e087c13589010742167c63988c2874308fc600426b9732087e001808d04d6312c001826b043e207449c808f01aa2274117808d010e0e8437b489d97f22076146826a8ecf03cc140426b8006023413588e118462272135c003010e023c10f8ca3185a3244001808719b2023c651821f192e035463f826b00060234043808f043e1bdc2988529074a133466d84b30ece162c1a3896c8ecf15bc1e18766843f000c047808d01aa20741d485091896087a44ec8c300060234639481d8006023c043808d0def2404497828d193118a615086f68b8715bc40e41b58ade06d210fc90111c208e464f40038006227431485c30b3e087a2e1c629113a0354026823f057623e413485c291f3227447c88db83be236a47cc1d3113918a644e862911f20a3465648f998463282343cbfd11bd18a63148003102118a644e88fb0c5223e4494889d00061a1c12248f991f2227447dc1d3051a232247cc317113a23e464d824491f3227431481d311a522763148003120223ec47c859f1186242c0e7889d09ce2f6447f489d91c208dc44e48f991f618a40018901075208fc48488f9189a075c46148f981aa08fc1d48503057614c42948317099209a447c48fb80062044314800312020ea447d80d5122a0a344704b1d8ade2eb210fc1d3043d1a1e06a89148c53000c1dc8ca6848b074c460400381aa09040018c23045e09141c685db163a31343438939073632f4314468796f603543438bdd17a92c762ed838d045e0c5c1cb8629198a14245eb4629979225522edc38d07220e541c78b79124a31a2122c5db048a05145cc8cc90e8909165cc86290bb6000c1178c230482035461f8c4d18ca2c74146824498cb32f44974245848a23d261fcba9051a24bc1d2892a97a324a44b483a512a52ea647683a511d124a61d483b3129118a65cc85db000608bc61180d5125218a412080450a06142464984ab125e33444b38223068e2f42494c5db000608bc611826b01aa01145d48629925218a4473892f12720e8666283a08c53011403a828d0b7a19bc31485db000608bc611826b01aa23b4662882311d52ea61d783a912aa24bc47682dd044601d464e85bc963b308c06a856f08d21a1a2edc5db00062506117893781aa31ba2edcb990bb6226e1dc8cba90470b741c045db8006308c1da83b30e8a176c6464745828a051c49945db808a1d1403a85db1046088c48748238006308c2ed88e48e8b176c1d7834119aa243a2edc3af00f6000c1178c23008a176c03a84ff038a062c3a28223126e0774452474591e6077444d45db80060d041178c2304d6035402285bb0b7a16fc3a2866d0cde197c255862d0bb617440e4825f04da0f0423582d302fe04a461f8c8b10ad1d162df865f0c3e32d465b8cd31259000e5cc826b01aa15bc0018745125e0294411838d0a12301463289409047000c3a2892f01aa15bc4118b1d1265208e0018745125e029413580d50ade051c5d48509127231944958b3f125a020c116882298cb24e4464856f0a6214a418b84b3099a020c11688e7048e079c3734ba980061d1449788c9008a0e8c1d283a9125a24ac450893905ba12cc03a85bf0cbe187c18d8347126d1d1600180d50ade1d141c6846917512f562b7838d070e2f5a5d4c56f17522dec4b7839f0736319466d4ba9871a15bc6308b3f0a12258c1cc89548e8b2ea40018bc504d615bc298852901020e9c1d883b5075a314465988d312aa133425984e705422f543a28bcb849607aa5d4c00317522f2c6384c7f8b16258c47880a501bd31c606a8ce1051a162c45d88f09797142463888d29753000c5d488a11796336c1d28c5d92c6162c4b44bcb99be051402280750b7e197c2f0808119c2) (q (ReplayFast.packedGroup 6 0x49c00a8009071224b2004c003036a3034440856f01aa049c053801300120dfc37b88c91846239c2e184e7127208f415e821f0296300c499421f808a087c03a42bd871a0e5c492892a843f01142df865f0ba20c8406b41b58012000c06a856f036a087c61185c319720af42b78b3f000603542ba84fd110a049c00a85e289fb15bc06a84fd192a049a27ec003008a21ec449808d073e01d42dd866d0b5213f466382e11106008c19d805289fb15d42ce42bd9736168210fc0090ade06d459f837d043e2c740e988ce843f00240da821f0ade03542158127002a0e2c27e83a3075a317210fc00301aa0ebc663801516d630820dac21f036a308c4158b7f1092087c0da8c23105615bc06a81270162029c00a801300120dfc5bf886f057a01142e9894510c6212c00f85db00ea0e345bd846912b1176e02285bb0b7e19b432f85a90ba2014c06b833304be176a2e9c21f036a308c415856f01aa049c05880a7002a004c004837f16fe0e8443782bd008a174c03a838d07320e6c5c045d3984601142dd85bf0cda197c2d485d10ba6139c474884117ee007c12f80530666176e0e180810651174e0ef8970836b0af4004800301aa15bc2158b7f036a05242d082b510c106d600482bd036a32a458e41b5843e2284004842b16fe0dfc2b780d5024e004c053861f0ba6176c1cc839b071e06d44b445db970a07c42b780d5024e029c5ca812906fe2dfc02280750b7616fc336865f0b6617442ed81d3107a016c40981ff112d176e0228859106a230a2e9c5d3178a176a15ec21f00120af4611882b16fe0dfc424886f105615bc06a8127014e2dfc18b8bd7008a205c03a85bf0cbe1744343804501b11a1e3438870902f01146618862874323fc62b88e0857b087c004800308560af42d083a109fa227215ec21f114200242158b7f06fe15bc06a8127014e0c5c5eb804500ea16fc32f85d1057a087c00488a108562dfc2b780d5024e029c1bf831717ae074c5ce85eb10b1187e04081ef10cd087e00480d5043e187c00486f711b6230a37bc00918e910ae0018c20884f10ac2138b128c3f329c11e8cae8743000c06a856f08d216821bfc0d5174a206215ec0d910a9091612288e0843f002400180d5008a15bc040838d07520ed41d9837f0b420af45bf81270026029c0f785c3043e23f443080750b7e197c2e881d301ae0c84467421f801202042b780d5057a049c00981ef0b8602c400183b50b420ea41d081c50956087a2e1cc6d18fa238210fc21f12ce077c48043a180120ea41d088d303a624021d0c38d0012246c00183b50b420ea41bf83a0857b000c1da85a107520dfc1d9838d008a21ec443888b110a08741a082dd0c3d002600180d5008a15bc00482bd1102303449c8127108e00542e1822509ce24b459f838b12560e341d183ad06fe24bc49983410296305a2e1c2bd0dee08b447342bd81aa0af448482bd000603542b788af0b862cfc1c58885002a049a2e1c8af0012228415e80d50ade237c6378469045a000c2d085db0ba6162c2e145d38ade035409380a716fe01141cd84e71182215c13080d70ba6195c2e08075010e2e9440b45db800616842b780d5024e029c5bf804512de21ac5bd85d30cae17042ed807491bf035445d882a915f0af406a856f08d2002415e800301aa15bc46f838b002a2dac45748df80120c5c45082bd01aa2f5c4768c6f045a323c46f84e711f3162c4ac48df8ade035409380a716fe000c2d0887111be09842f585db810e176a476c003115f224c44dc58b111d20ae0018c66857b03542b780811056226c61182bd17a22ea427388af128a0e944aa42bd8102002461182bd0ade03540938013038a14c4294831709850af600180d51116224c66282bc913720ac44e889a915f2cfc6628948913b020400180d50ade0e9c62883ad1116255409384e7002607bc476489b801220ac04080d51136331462e489b8006168400488a1010203542b7889b16fe049c00980a703de219c0438c8f0bb6139c5d288269137000c4498877057a07b40e7887490cf0e34022886700ea16fc32f85d110d6139c468883510c521ae0228871106a237a433c38d008a230442b826100ea2ebc5fb421f8682023c1c68045043e212c00f8c169057002444d44fd810215bc06a8127002607bc0538b7f10560eb427e8849829221c4431868789ce215a27ec86f011e0e3402284fd055201d42df865f0ba21a1c02284b310e220d613080d689fb023c1c68081008a087c4ae88d1194a13f4431482b862e15bc06a8127002a0ee41c483b68bb72e9441a44fd830e098427e42a991ea12cc460400981aa08cc284837f001224bc63780031102211c022838d075e0ecc496892b05ba22ba004c2a912820aa4004800301aa14d42948b4b0c520a045bf85da855314241bf800301aa15bc1c683b50b422124415888b16fe049c43380a705522272424c003076a16841d9838d0a120dfc11980d5008a15bc435888504462dfc093807510c2029c2df865f0ba2035c4248261119d20ae00183b50b420ebc1c6850906fe08cc06a856f10563294443822316fe049c43180a7113b0a9c2f5482b9056308c00183b50b420e34284837f04660354022856f113a2dfc0938013014e07142558cb5043e1884111865710ae174c06c489d9056308c00183b50b420e34284837f10f2) (ReplayFast.packedGroup 6 0x524012842f00b616d433785bd036a01d43fb8399163e1ffa217c00303e207d45c287de81ab0354004856f029e049c0098c39183910ae00a831287430054006836d062103560048b7f0a6a14a4140800301aa053c5ca8b7f074205bc0c0442980061f921d0c2d3020e000c3ed87d104c203da15ec8e509ce249a0c0c85d01ee098446340f785421bca004c1810012243c07b8009851a0022155c15101050026004800318461f7c08388e48553062c0d9426b81c602fa10dc3b312490026004818190fe000c08387d2801300240c040f78006041c3f340e98472140a048c03300b1002600480910aea15bc5dd80e9000609aa074c0f70122000c074821b0ffd03a629a8529085a03a43b3862881ef02442bb82d50012041c15e4009800603dc004826a81ef15d404882a9047207bc0c680170a6214a403f850307420aac21440098aea15dc04882a9047207ac0f7818d042e025404183b501ee10ac083800901d110ae11c81ef031a10a60018bf10fb50e8600b80030a6214a42ba87e10557145458c84c88553024414688e111820754479426b8fe6041c48b421b820e248207bc0030fc203dc48241f38b8201d20dac38f17e503de216810701d315dc29a852904f20b543144091812203a444080f71126162c63c40f790ee224407b81ed03a221d207bc8870a12222c1c7807d00fe140c255887700061f4c0a080f7011606d440640f790f2061c113804900061f4c03a85bf10fe197c2f080f70376098442840e981d206020dac163005e2f020c0c00301a903a607488d1051a256c0e8826a81d3024403e85350a52060414080e903da07ac125862902aa10b445b88d703a225b2074c09102aa14d42948181050203a418b842b051a15bc46082ab04c21c1a074c09100fe2f346308bd701d224b446489391256301c16e84b302a2217c05684e711ce30b40f688a5004e138a074c529012201fc6308531099a01f429a81b511a225745f3815101d106d604881550a6a14a40c08281012201fc63081f3055205a4314418182a20242074c28110c6098414682a111d62f2c37e409184360244440889301d22f7444d40e98122086c4498877110214d42988529099a221425980e9050210bc42840e98122000c0da4091843602441168575085202440f280e9185a07b445280271192012410d8c05127224b411681ef030224ac16e84b30742217c05684e380161654337861d178d0e8600183a10fcd03a610d8091045a15d407484298a1a109e05283a501050e86048822d084e07ba074c1450436024411685350a6214a426680e905020e8427e842911a2218c4ae8be7085f09843864429845a07ac0f881ef0a5214c42668bcd0302079421482a709f61c32214c87112d2325c45f8953015a138a1d0c21b074223e44ae43a18436051429480e90a6a0a0415381f38ade1c5c216842f085207cc4b740e98a52086c5eb8bcd012208b40f7801303d607c45de81ed0a6a139427e80e9074113f605284e9874e020a272c21b012208b40f78427057b000c403858b0ffd086e048822d03de000c29a8529043622043e98877084e0a0442882610e09086e04888bb07660ed42b7821b125a24cc216877e84370af42848091045a07ac0f881ef177a07b40f28bcd17220e84213821b11a2218c4aa8827044e0984056808b0bd5086e10d85290a6a0a045e68bbd0a1208b40f7818103d607c40f6842b015a1394216824b0c5113964b1894d116e20c4271c2dd004e022c02f800b190616da215c56f190e0a9c3834427802614d429480e981ee09e407443a180061f6c3fb87d70f92089c013808b17b6017a15ec3a111020af42d043a18e8a0af65ee821a855310b4643826111ad0246001809101ab1f9c083890e81230354048828d18cd024606a8c670a6a14a404882810ade239c47588c110ae23d413082a9056a3212154c8f50ade14c429488e9099a0aa438f842f085207ce2c384e509c22c4a06ac5350a52024414080030466035444088870fa621e404e824510ee214413084e909c615bc10d888f0e2e162421340d5812207cc15e83b3046603541bfc09d01050af629a8529050215bc630821b051a24b44648933085a1c5c0dc84ff0f6107ce11985350a520a0400187df11ce23ac4608857013a09840f982458766020a0f9c56f043623c421687168123000c04881b581e21f4a048c09101e20356001828d0fcd02460018bde801310b44904003801206d406a8c23048a16745d28b9f0006024460781f2800706d4004859d0b3e0354122823b172a0adc15d817301060ed4139800310b2052c482424580120e840dac00901aa15bc0da82bd16fe049c00a838b01022fa210dc3b518c1000e00480030436167465c859e8437000c06a856f057a049c00a838b010210aa001c009000609145cc837e800700240da80d504760adc61184fd177e002400188790436309227ec009036a035411d82b7008a15bc27e8b95024e029c0b98083071a01d400480d504760aec12f80450b7e197c2e880d70012035411d82bb04d2000c605459d9732002227ec009036a0e8606a823b057609a4001887e848b02340048003184906d60da8009057a10ac11b823f07422e2c12284e7195110ae5bf8be900110af621581b58012000c06a85350a5208c415b82bb0592302413e4009800603542b781b51102)))) (q (q (ReplayFast.packedGroup 6 0x1234251495992b2266a30fc61f0cd1132e2f7825c898f132c29584c6950f0cec55d48918a822242513c5470b1928761508b6691d3050c4744a1b834e095a4d2c9711355268e22184729313094428a497d89e612824b8c341069a2ada142c555050a15a24b7c4f70b09214616c885092db07340e789a292d3186412b49678bbe0bda4b1c963151a2a1c2568a8e92c7258c58184af1609258e25884b31615257615f895b8c1a1a0a4acc1cd134925562c284530619254e0ea8988929b286c4be81d7142925260e981cf1481251608585689283123426448558afa215249cc2d9066e0c6249bc45307ed24ce008801707b20fea315c38f07020bdc30a862a925f08ec666492d85c20e2a495c431167d24a611081ba924f024c02c48ff875e0bb41c2466786ee199c1bd45198a3223fa492c153046d248624684a0910f128c2508041110d246e17f8307003110ae006842a922f0a8c1604915932629b419d8a6e9217297c53884e714f515ae20c856a9213154c2b446198c3217ca482c67704ad240633185ef04ad0fae1e883ea91ff0fac12c88fd8bee18e242ac855042916962b185a50cd523ee00e8053188232fa47cca2f140e04ac50e48f5846a064c0e248f398d62e2406b48f1845e23b2338c4ef03ce19c4300828e833306640cd853c91db062c0e248eb81420b4c12848e9815a22fa473c1df14f123960ac811e91c3028446fc1530105236e05088d782aa020a469c3b3065d23465068025143d19ee33d8660919f028c04a89f4919310b41c042b184620ac2461c23104a1230662c83bc8ceb00ac33a4237846e020a2e4c35107ce014c2e480c480d713d403548bf808e330a45dc041003122de2ab853c86370e7c256831a915f025c03548a5969a182a450c2a707b62c3c2c8489d883e2c9a44dc5550ad1225e1eb83f6912713cc28a489189e61612447c53f062b0a6427a858486170c2c00883149117010418a488785c20c32442cb4f0a56128a441c44b07ae0fe2440c3d707f921fe050848302aa2cb2171c5370946128402082e3061921ee1818b4690f31894334856290ef151c2b14875846e0ada438c491091e0062437c3d7086519961238b7c82eb1994160416782ea059c041486b819a0fe2433c24b0a2107a60c681e890c730642b14861846e2ee21cdc39b0c4d217e04a808290bb00340d74859807601a2274c155014613a242bc0470c7e2cdc06b48558a8206ca428c02306760c6c40f80529097052413080d6825f02c40a7812f023d2126045802900bd211e08f8123017a10ca420c03b00d5141e2838584907b0e9c23348358b021432418c4530b090bae17582e90a7920ae1688584904f0e941954207840e01aa40cc0f1144d205e11880a1059a0942409c15d0105203600e834d0ff5201e1ab8053078316c430983c090070b2415847ff846609423fdc7d300a5142e28585848fef08945e947f384a21fbe04083cc8fd700dc03447e7812e00e43f344fd8462058427e47e7840601aa3efc1610fbd1f9616c83188fc3010418647df847e2caa3edc2df0faf0ec419447d38b562f9402e47d184ae1f365aa828e8f9300fc63b4745874a0ca238fc2570bde182415f471781b2002e59a800a84170e941e64209841608242c246f785be0c32343c017061d19f629f85848cf3160428a467587ce0312339c2df066119be01c80688cdb0ecc16f832a8ccf0e94198465f805e01a2108c3c70a29083610885810419019e01c8095041204ec033465b813201aa32cc2df0621195e2b9860d0581194e09d813d0b090b9617282e30a79193e0a386268c970e541de42bd81460f3213fc03702720af213bc2770a5e09fa320c03f0c8119260478c888c7f0e645e3463d8a7e2cba31bc03d035d18ce1ab8b38883714fc20d4053808a014a18ec04b06390c6e025831a8633012c18c431f80960c7a0ddc0490375036602380d881b7011c06d40dd808e037206bc04701ad18b633386528bfb199c2fe459b8cea166a2cbc65f0b2d172e32f85ca8c4f19b4640460f8cda189a306c60f0c1917de30785f68c53192c32446258c9618da30fc64b0c49186632c864e8a3b19f428e41898cfa0622302c6050c7d184e30286328bc7181430c45e18cae18f22cac66f0b29177e33786128ae719e42b9459b8ce615ca28ec65b0a3906262ef81888017166c00545978b2e002a2cac5950015176e11b81ee8bb302b40238ba68947150425143f98a860fe221ac56f086910de2b78436886715bc21944a18a821282254c541095112962a084a4894f150425343ff8a860ffa1fdc54307f50fde2a183f687fb150c1fe45698a7e15a22b5c53f0ad510e62b784388b330df403a4003800616622e9c553169d17461738b328b8700cc59145c18006201a2dfc0030ffd16f600187fa8b77000c3fb45b580061fca2d0c0030fdd167e00187ea8b3b000c3f0458980061f7a2c3c0030fb5139600187d089c7000c3f3442f8006200a1dfc295041d0af604a8068843b18b41df41b582aa11a20c0c15508cd035633685d880eb2e64004c075122e002403a890e801300245bf8075029e14d4294827b01aa308c2b781270026070c11e82bc81ab002429a852916fe01d413d80d50aee0b540c0407581aa002400181070fe61f9c0a78b95025e04a45d28b7f000615bc3f087d117ea1f243e6821d008e) (q (ReplayFast.packedGroup 6 0x140a39ec73d13391ca63948203162231b464d4ceb84aa0062674c3a707992c46394820300c60a6427985411621339e281851296232c44587cb0f0a292a7e54f89c103a62a02672c23d03892c46669850f0bff17fc0044b0f879a0ea428749b18a8e2c424aac547161d1bfe15386fe8f371e6c3ce474994ea293c0e789b08e8f13ec3a3472980761ca2288c3cd0a210a4e39b8c110cc6180c149473d83b207344c94729853213cc2a084a30a62123c4aa4727936a2a6c0e98a788e4b14ec13c44038e4a1ca439e84030e911c963928407080a1c9a4ceca611292267237ac2a70de9338e2fe8680816702cc05a853c99c3114c08583f899bf05b402c4be782da2f9a66ec153056d335666a8a6103ae267266dc0ff027d336622684328f9b095c15087cc96af2d5c5f44cd787be10d266ac1d503be264a669c4510b093346296886a999b107c2e9406197ca0182664c95b0b1d25a617987528ef3110c3bc449b92d2126a5b9c49316e519ee2a3867a8db7101436d46df88b21b7a5abcb5704ad1b0e27d86c2998b06e425b4cc3894232fe02081ae96232c442b14cbd80fe0f3265dcb870c3932e62108c80996f246c2504cb3894612845b6c04116da0c32656c3ad070932a6178897c994f08f40e14c3998722efa252c48d094931762798a8c887f10fc62e4ca589e612a235ac4ef0d69328e27786ce9943003c00b830c916f150424688b6987313bc36947b989de1b523acc4d50eb11af622c86bc8eb3137c3ac473b8a96098a392c7250e751d8e12182be8e4b102439247558f721d8c3aa87a28f731e7461c87b8993f0ca42634c9d88a603340b68841027d326e1708384993313bc36c4c9788a6033420b83fe992b13cc33e495d92ba163a649c4c9098a32461d98328991f2fa4151895c832306440d74c8d8346095a645c2ed094132261708388990f24046084c85819a0ffa641c41919030a24593421d829a087263fc22f0a1d31f63c6843d0f2531e62ab84950a79133629b852d099931de2bf850c98eb29cc0e989ae98e71cc421e872e899b06fc2664af186aa0d3c1a18af0983313cc60c4c4b8102312a638c41707f131b61d183af0a2531ae3c784450d3d2e562ab8b9496ff13cc5bf4c6989e6143262ecc5d0ee9319e276877890cf13cc1c3838907460ebc4338b7e8b47168c2b04c658a1a31865c5851298bf14040b3471f85461c7a62ec43d0eed1ece1e887b298b710143c04c5789ea14323c4cbd5070d10fe21f84430f11314628f85230985313e2108b26989b003c60e4c4b80f60e8c12885128a3b154428e4c43989e1452620cc5b0a2930fe0ce84a291370a1c44d4c39880e1d7a1edc90107b530665bf8c18985b13e42864c258bee15ca610ca8d098e144c34a8c149833302c1c24c0d89da30325bfc01700222dfa605c08100f6302a60bc0a504a1303e1e3850c981b13bc36b4c0b84a22f525bfc2ed05c22dfa5eec40501862f7234ec69d0d3211143bb469d8886111c34e4c098482143a603c3a309052f7628c8bdc980b073415f4c0389da1e3a5ffc4ed0d3d2f561d18bd497fb0e8c1c24bf9880a1e3a5fbc2e707560e125fac373006a0de2244c48909da1936326849a8c6718cc2b14bf380fe0ae2323c4730c8e157a089c11305252fc60ac82b697d3153c151858e97cf058c041419b833606342514bdf96ae163a0abc157016e04825eec5f30ac52f6e246855309852a962f682568f3711643cd4aa395462a942c58a9c8eab10243aa46338996198a2f4c5e90c6523f647e83ec97b300440d94bd78a3e16125eac3af0a2119ee33d856297a3053c0414bcd8b36198c6084bcb880610143b745dd8bba09725e4c0c307de23f647e825c978f0d942634bc58162034a3b1c403080a1d8a5e0c14f02fd2efe2a38862973f30642b248a18a9e228242ac57910a918ae16d862a90af052c42b4b3381422e7a591c0ab166507de01381f696272c4c591406b813201aa5dec08b00b9238611888e0901b022c406463f809618fa5c8c01d18852e061c78b9088cb056c232492f82b62e020aec15d125d2eee1518b5c840f02641034bb98ade049400a812300fe0e2c0ac8008924f00bc4934baf876a08e40414bad87ae2ea606683fc974f08bc0e44ba5802600340d94b9f85a605fa5cec18b038d2c2e29c84c8863b0b6418e4929830e24a24e6c44f07f11a562ab848d098517a62f489cc8c6717a44ea863313b1197e3ab80c30d2917a658585e88127024c32f4b9b87ae10d25cac53d05ca2dce24a80188b1b151c5b9858c97230b6c1c04465875a10c42324b8b89ea094218ac45106292e2611781c4970b10fc1e883e8961f16345878562970310c40904b7f835e129a5bec5430a7e108a5bdc63507d12de62968b4e95bf16f42c24acf8852161254acadf159e139c54a4b6b829603625b3c1d315112d5659c8382969b0d4c49d4b4785422c1259cc88306192cce012812b018907de0fb805e965f13cc49045f78bee09724e2c343069e2712595c2cf0b092c8e5918af306b62bd2591c35106a62c0258ecb1312960d4449d4b1386760d1c1a28afa96170d141a3834116112c1633d8c109607274419b89ca95772fac12c421d8c4e087255bc5990b690fae21f83ea951f073c52645f38cc617bc12c45e98bd20d5c1ac8b008bd32bf41ad8afe83c717cc2f481e2951b) (ReplayFast.packedGroup 6 0x46c0318299027e1a040d581ed035a114c35f413f83da046c14c806309e61504180813f0d87334c2b78ba30d7b0e24004413f8d7a05bc08d829903da13cc0318453060218b418483d90032032c09f80b719c21b0c0408247057a084c07485128d872fc40e282768d7b05bc0f6828b19be10a4229854109e62c5408d462d892206ac25145119846100c262419b833607ba201c50103dd02f62798a8d0b860a642a08acf09e62a340d581ad05320a2c3ac80191622058c05e8665186a22da0f6c403091a13cc4438b2f02362a340d6830d05be0b8c5a181ab053205bc03185410a2205c40f682130b862b3c35e875516fd1446201848d09e62cbc08d8a8d035a0c3416f81ab033a0a640b7806308a2144412385c30c5a305434a84ff17cd18b6264855719ea18b235ec28b0aae2e5413384c88807100c3c3462d85160acc37f862c880705c420141ed83da07bc03c808104721af2322c3870011100e031811b0532100c32281ab09e6150421187550d86084c2e18ade8d8707b428846bd879a144a322c4f3042a085c32284a28c5b18b455946bb8922330a316ca6b0bff075c4d344038236018c14c862d0d0206ac0ce816f08a213cc20187550a2209042ff4511842607bc03c808104721442201c40312011a062798215042e129c322c247092207ba316c62d08a213cc67c82410eaa17fa316c16f08a2046c14c806309e6100c43b86630bde18b400b8127033a095a316c29909e60c3400781ad024f085410b824703dd046e0938b2f0c5a0c042798a8d0082123408d8cfb035e062c2008cd1192518b65d4812688e70a845ef825682eb30441508174824f05c4093847302361004066888288e71d5408d412782de046c2008cfb024e32142394127824e13cc0b78cf919da1af2093c16f023633ec2398401193a049c29b886a824f13cc251885d024e01f403f8b93168d11ce201843f0ed618b4239411b8c8a123459784f3151a2db41808041035e062c2a0811b0d761a041e28c5f193d1a0641a84ff0d011aee6698529186a317c262464582de19140b784b710ee19ac30685c10d75191632284728d0313cc338cc4302cd191639b85b585420a4e0d185b4823705bc279811b151a067448087370f9a1b6208dc29302de33ec08d864508e61cdc5d6862c8c8b046c149816f19f62eb4322411b852605bc67d811b08e61cdc31683d7054230dc30486030ce210dc08882908ce3326c1d78c4a8c5b326463e8c370b36182208dc29306120c040b78cfb09e618b432283d7086e046c00c849110ee198c2f78c3f04ad191632286810ce11af641a87f319f11a0643b866b0c1a30da338c7290d860a844d886bd08b21b52322cc730d7613bc5df462d82de13cc6058c9a896f31b443b44738d9a1b1437782a10a9a122c27d858f0cfe1a0434185ef0c5a183412b8c05096d0a4e27982e3171e05bc1498ba90ce2336422b8c990f26166c322890508e61baa338cc990f26166c30486710e6e30dc36647938efa110c3c94b8f82de30625bfc577001216f45c78cda85272ea414984f319f12d1e65e8ce68e532d1c39449a389e62f545bf475981fa04fa3a3c44308e9196e221872a8527090414985ff989221da149c16f1752311c5bf8cfb09e621dc334862905c617fc66c843708ae04444aa82930e8e268c3ac45ff90ee198c2f785ff191a196a66bc11b19ad33f611681ea96ff2dfc1c24c478102311a5d4c4f319f91dae3b58b0597522c1267dc45308a233ec2798cf919fb2cbc5b68a8c99f711440b784f30fe6310c5a84cdf806a337a65ec077197933e6587899d0a1d19c62ff82a10ce133de4ce8b0e8ed71d64202840709aa1daa5c9c07d17251fce05287f299db26743ff4cc389e6128a623c07b04a12ef60148bbc831f14e40c78cc290bb004c42e4c3985c20062582c7b9179919c633887b9173e1e4a338cb050ce12ea62028ca317992c1658284591871229605480d88ec7092c10b46718ce21b62375c1a30dd5018e0318927027a0a5c27985410b0a15bc214886705960022373ccc700111afe1ec8ba88be317c412b46bd89f61b9a104c23b0389018e031820909e633dc01c81af092212822c6c23f0a050a4e2c681e705251ae6140828a8cb72d1c35c45ff8806311c2ff81a30b1917fe0d186bd0d7d170615082c08b6b1d8c0ffc8a504ad018e1048b2f124e13cc2a0829919da018c2288cd30a6215bc253838903fe17fc2da858909ce1702031c063041213cc32d84a8939f0ce44e74cf78412329221ac44d07be046c21a8cad086d10d6226843502360062676c4f3091e08242504119823210d2623cc870e6d1ca626a86ca8cb7080c587420989e615043948a8d0cb6114462382030412143c61a8c5e8f9b079c3e6465b89e633dc32d8cec99ef1ca42798a8d00c606ac1018cef09fe0f3428a4cf58eaa2406480887699e7155c678cb110a7933be28983cd01020e94263869503851bfe15086fe988f196c28a8c43188d33b642080970a29252600f80528e7b1cf44c58949147533ae03c8077056d31b633188af8bde3232394c03b0e5222bc6364b4789be2d1a4d5c33f06b226aa636c7290cb6224a450c6df11411b363668b4789ae1bba361c6c312a92c461298cea8bff17fc2c2465b8076196a361cb470d8516362c686c3168e13ec377458d8b1a1b624cec07900f6))) (q (ReplayFast.packedGroup 6 0x13d428484c31322250c49d8343068e24fc3f4810d124e03e44bf827c93230ccc4bc497f91ea23c410a48058a7e0a2c4c58913122224641a38b210fc51fc63f8818d12f60ccc2a08543061624f23f8c7f112fe063419988050406196445381dd0fd120164bf818d0666201461587e8900b0e94199832910aa07e43f8818d066615042a1830b03ba229a3f8c18d066615042a1830b128506360c6835106a625ac085818d06a6248a0c6c97b0666148c28f85270afa092c27a87f112ca20044c58509031a249c4bf84c3042a253c47a833712d6043407c827c8fe314fc12583390fe20a2c489897f0fc51fc61a7833912f60ccc291851f0a4e15f427a87f1128e1fb44a58509021a063449380f9098609f447a82148fe325ec199824712fe1fd428483a50fe20ca400b81ef10a91fc640281fd0fba2fdc27387f0931714fc6854855802e004442a497f92f60ccc1268059002200d44bf8745127925fe199897b049a0164008897f069e33444af810d123125fe3a2896492f725ec1a58349069a25ac400810d1245196601d865892f70ccc2a085430616250c1ac83550fd224fc086891092f315042a1830a92ef001c18c497592b2294c53c81cf136925664ac81d703a2262a4acca3b03ba264a4a6c94d12b225dc0ea897492b3075c0ef89fe929b281464e89788e4f335439349458502063e0c781b0920f2534483897f03a62862483c94503aa25ea2b8c9590ae225640ed81dd03a226422b8c9070ae12db628a8b0b813a2bf601a805894730d2c57e4a15801e005c188498786be12824adc95b1775254e11185ea928b075c0ef8a14926b14bc29c84c2920f075c0ef81dd14711ed604388fa8f3f25145a7479d8a5e2c2a3a1c107164d18fe5c5850c8ae3254c4c340ad828602b45b6863e83c7078c12d449b8ae2136c24d4097842a025c03446b9854233242e04407888a166a169cc770905036e3da892301b60b4c1208543080e1e7c0ff8738880f036c16982410a8214fc20384050f7a1d0c0d381ff83fe0b12203c40701b6028408389351a1210043ce816319fe1ae206dc1071a1e34243da853f100221b4483801f0152023406d4935880e2f2a165c0a10d71036e02985a90b9a340c06d893504be0b2c14546b98a3e149c29f88e105a632ac35c4d0f880e14fc2a18d0e9a2732ac2624d118152036a687c3330ea92f2e29f85430ea91a464b385aa880f10040b88bcb1a1e101c0618cfb0d21343e2a187729a1b152c5f64d0b8516248a684c7b501e6248a683c1a703461ba20c6c541006606cc0c681b10afa15e449385c30425341630d863a8f3f15042a181a70f3d207e40f8ba29a0705244524d01811e1bba34bc53f0a861d6c0618696979714fc2a187698f46030c35547578ed22f2c3ab46598a82150c32c4cff8af20f0c28683b306f133ee2bd857910fd2cee366850c8f6b2cec3da853f0f0d1ed6200857b0a8215e4203840509b61ed43b0887f878e21fc1084b3b8a7e150c59d87a299f30f2428a4cf58a021baa678c5010a1d2cee2a0854316752e3e0158b8e8f3b150c35380c30f3933162ab8280972b069c6434a698aa23312522c517174e143a418c543053220c2343c00f0d0d126e0d3849a947f13dc25146cd876a1b324c7cb111729256651f8959131d28fe51f81d3039e291251fca3f03b229a2677c5430ade112c2c246e78dce0b840044ce7807e0fda147c2a7051d338e22983fc99c32aa42588a6a8e4b14b439246fd854e1bf266fc23903dd336e1d2832e953729045298a9b039a29e2520ca4103b607445304a419482075451d495b92b6245a66bc0a3090533463a28c9f8022016235bc1a703461ada0c8c033032132760e98a02946f00840294197839207141378196930b007402d40d9815a03624c1c983068a0d0c4c2498393060d1c51b4c99844e189a642c35f185531f600e805298e70e8c64d4c71823e003400a830e8b73178c2dc4c6d806606cc0d78c5f89ee12820c9c193046a070a3e2c7c30f5610143e24c4b87560b9c1984c4985c232b21dfc4f5077d301e1328ba1008e002a28bc23d0391117622e8c070865126e5f685170935310662e8c3f833a240260cc38f0779302e0208c93037e06ba5d0c26304ca052406c464388b604545d08642980b10b45164bf1896612bc5644be9829e028c5d84bdf829e047a5cbc153172d07b608a81ed00a52f560a588a4975b0e7449c4ba3872e0b7418c47fb86a21fea05bc0b7125d172600f85c8858f0b1c2c24b9b8296035a5c7c2d9066e0f9c17b4b7f88962e6a5b6c621166a03625a3c38508712c56606886295bf114c0668c70959f105c53a4ab3860625f24e7c44707dd225e5f48ce3168916962d2826490d713d4125850e817b155c05e853905011fce27987cd860624823b5c239033207ba0fbc4c119c9022604481f68eb3113466b462d89ee18b2394c44b112d1bbe1a6802300a51bae0518c008db3104c4e646cd8466236a362cc410a191b0e58989c9139e276235fc0e304f91a062808512880714b429780be8603123c18084a083db2e842d5413f87a20fb208dc3a3079902f62ab84c880c707b409f8b2f0602046c14c806309e6150436180bc8357100c109416d8aae0f6467840bd827e02f427f850117cd02f60f6813f165e114c08d806302de13cc54681ab02da0c0405e8cee827f) (q (ReplayFast.packedGroup 6 0x2ccc5e08153111a0a34498415f85ae15042a18065062624fc16c82db12962fdc4ab4151805a07f4123824b11c60544098816310fa0adc101415183da008412682470496057c07a82ab02a224741c687dd02fd057e2a1800b005a06340fe88e303da013412682470496043c0c1848102fe054c0af8237801e01a20c1c84310b6013408789190fea060c0bf8bc102a621f4101c28d1219060e23c82030b52060a101c91f02961734452418d82721a5a0c1c5410a8628dc377833306162442016c02d1036042c07e880901b620b2016c02d011e0634274402d831a13d42be81ed033a08541268247049607c401680ff01fa03ac1018153030604a45c88829105a1f1404142038a3e149c13d81930ec1060e0a9823702fe0f143da8828805b07b401681dd109d00b60c684f50afa07b40ce82150016093412581f104060c44125853f05161424291851f0afa091c27a810b01e6117421384c312fe0b2c016818285970f0c165445d82a6308c3f8431183ba248a101c829172204a4095888911ca053c0908bc1123215ec28f85270a7e1494145810b01e60a0422e8caa83db0634188808f03da091c32c820310421bbc2d88613077a0e341c988db105d080e0f688050405196618881f1011e23ea188c18d062113a60f888fa862307b410181f910aa0c4441484e917fa2092274c509106607e42738814862307c43da420383da07c44078087031a23ea0fbc39308de1eea0f6c20309d207b40fb8333069a196445341f783da13a44248203049a091c27a81f7026204e44398839003e02ac1dc80450a1a0ecc366805310be0aac47088b50b52050442988a30726173431382a501ad07de0f684e91092080c0fe8899008a002c2a182470d2e20e400f8311001e197c1d986cd03ee217c45a889500a605041c982211769197e44c88bd17ee139c4564311849a01a20f6c4e907722124101804d0016150c12688a90682213445c81ed06ea0c4432f88390d2f00dc069465f8a82150c34b84db0cbd0c46101824703fa22640988873051a201a0f6c34104060c444568859025204c409c86cd10e620e445a80ab003e10b40a381ec909b13a41dc8c56862300ec2a08543062113a6101824709d121261018247011e13a64588509117a13a445a858b100f2e5c451480583f221542a085430ee30104189476d807e034a188c2e1062500b62a0853f0f8e1dc426d876c801700b407e802d0016092c1268541174a227c01083110cca0e3406380ff02fe24743eec46b078a1eec48c431180fe00b40578541174a227c0058013048e23840afc51f0a4e09ec0e18760805b149c2928991005a03d42a08ba5001600b433287dd0fea0e3400a800d02be22c441c801f100a0e342a0853f0a860c44453834d10921bba0afc00b005a19943ee87f5071a14fc2a1802102be201c0c68053109316c43098c7b0845201e0058021071a201619988c100a5057e00580a7005a19943ee87f5049a13d443288050b5217345b5815f12c12016005818d146d1fd6047810b12311f7629f854307860f14211402d805a002c2a08ba5116607744b547d98292073c498826911a900b6005824d048e092c01687c50106149c29289908f8b14fc2a183c3078a1d52016c4010a822e942bd81f1005a11ac24188db071a036c41c884d00421eee04788068ec3073c462402d8a7e150c3aa83330a4e149401680bf01e6038606d8842805b2f0409481311722036c404400b849a00343b08059049615045d2853f048e13d4005850d005a13fc04180e10f8a1f643dd828b113e074446247d98a1a038427f80130a3e149c60e88e1020e09ea3e2c14109560ccc0538965131621b412f80d70bae314c3dd84c1129e0e4418f47bb8a3e149c2928cc504fa0564215c101017d00b612582470ec2004c28f8527038a00b44c580e304fa0404086884f0307036c4b5402d8306091c00981c5049609343b0800b0a3e149c27a842b0f7600b4071810d04f900b6125824709ea09340068761001610ac01647bb8a7e0a2c48984b1118910ae28680150741060e12384f5049609343b0800b0a1a00540c183a187660cc20c1c7610a822e941d08183021a227a1d0c24d0ec2060c00680590a820dbc086891109321eea0c1c247049609340068761001600b602c85410a8610ac1b9400b801a01642a08ba50026148c28f85430a120d9c1d083c707860dc42618083038a0504070800b1286229c0e888ca8017147c29184c30a822e94053800b11721f1c3c2400b8a46147c261802d0f8a262c436894f11b2097c02380d705b2060c00547c589321f143e3c7c7095e12c44a847c791ba12b446647c58a8214fc2a187c503a223523b0c24b049a091c3e387f5031a20045028541174a1f5400680150a861f6418887e909321d823ecc0e30a3e149c1e188e117ce09ec07e88048f8f150c2a0842b0772092c50280e30f9e011c12f8541174a1f54053801309ea07c43f4802d1002143436687fd0296035c2e78be510921f1c0fe87dd030a165416c81d10fda07dc3ec4a058a7e0a2c3f149ff820a1f8a0afc5270a4a2cb40af815b017d20162938525100a26460a8814f017d25ee61783bc900b05fc20e8cfa8fe3147c29380e505010636126833312f606343f8880512ca24f44a3834715fa1fd2402c24b12f606343f888050666148c28f85270afa) (ReplayFast.packedGroup 6 0x25ca042c09f046901364ef804d01ae01bc0428621166a037412f857c81af25cc3ee89e9045e1fd2042c269010a20144fa87dd13d2203c4fe8427010627c41d180b905ba27ca05cc3470635029e052880e800b005413a89f1030e2784002838d073a0e5c0f989f8800b00144fe81bb13ca05744fc81ed0d9a20544b94005814e05744fc80d713d20b2c4ef81bb13ca072c05c827513e212cc00289ed03da236c1668973075a311c0e789f313c607e441040d783760c444f240a78376279413a89f10596277c05c80a7040627f4259800513da08c440140a7810206ec4f2815d13f209d44f882cb13be029c03788050fba27d44f484fd046608b406b89fd13ce17542598806840706ec4f282cb13be02e4053823f13da052440e41f383e627ca0ddc203047606ec4f6420384060b2c4ef815d13f2072c05c80a70026087c0a489ed002613a2111c3ad03e710c41c541cb84d202144028083074e27d20aec01302ba27940e5823b064205744f281cb04760b2c4ef814b0172029c2f580130445072e0ae89e5002627b40e581f30fba27a4117822398c6088a0f9c9ed014e0b2c4ef81cb02961daa0e5c15d13ca097c00981bb0385057618889e904ea27c40ae89fd096607cc16589df04d2072c111825f0df107ce16589df014e08b411889e713da098437a8b9a82bb0c444f482cb13be052c05c80a70466057445f41cb8596277c05c814b014e22fa0c3c1cb030e27f416589df04ea27c405c8269046605740f98083014a27d41c888e883e7061c4fe82cb13be050c13a89f1008e02e41c683af075217144f989f518a60b7416b831883970b2c4ef81f313ca072c13089ed04be0a3413482ba839727a414687dd04e609d44f8826903950a360c389fd047e08e414689ec830f07cc4f282cb13be17940c389e90fba07b4201897304c220944f641878bca09d44f881f313ca12cc16589df045a061c4f345e584ea27c40f989e509660b2c4ef82690bca1f643ee822313d21be613086f913d91f660f989e50fb2200e18889e88fb30b2c4ef81f313ca100c4f5826113da17941348802880709d420189f08bcb09d44f8839f03e6279425982cb13be050c05c80a704be17ac111c27513e20b2c4ef80a704d20214402808313ea0e9c1d189f910ae27ca0f9c01303e6088c3ee8b8913d1088e0f985e50026088c13945e584ea27c4134839f072227f44fa823d0dd513a627481c288070e7c139c2cb13be050c3ec41f3822209d44f882cb04d2100c11e81f303970e341c881ca83e70b2c13a8111080608f40ae84bb13be050c02380b9014e0054006801304d2202c40481f3166a09cc5cd89f9076a11a41ef8cf30385100e2018935098614dc05f42758bca279416589df04ea09844f681ed12e6209412f826913d60c4440189e8904b08c440ac1d313d117960f6897304ea097c0098c1d0bc913f616589df04d213f405289ed195609844f2427584ea0ec44fc82cb13be0e340a583a513ea20143ecc0a70ed702e42f5427583da25cc13a85e58df627a213ac2cb13be029c13a8233045e08c411689fd13ca27b44f389fb095e24a42f285d510951bd65c6892884eb09a4637427380260c82111c25f038d072e467808282bb09a4042880501060ea44fa40b9904a086400981c3104a02e44fe822b0fb102e64128219014e004c37a83a907660ed41d789f513e227e44f9815d0396097c16b80b913be2e6c59b8ba28173004c412821902ba072c4058809017209d413989ed0ed620520aec6f509560ebc4f983b513f20ecc4f888250432029c009826903de279c11189ed0576057412f86fd90ae277a37ac8250432004c134808303de279c11189ed0dfa1bd2412c9e50442279c10c8bc29043139c4f3481b8aae06fc26244cd84a6133463c48158446279a407c2331801201e2f28928900b023c1014269840627ec13487f583ae27923f8c57f0a291f7604682028fb313a44f6426983da27ec4b9807d03ba077c4f189eb13d22dd413489ed029e23ac4f081f9051b0a344f347c5966e03723b0c3650ba1176605089e887c3028415542e584e214f417280b907b20f8211ac367193e2c6a0ddc23513ce08f44fe808100fa139c2c589f313f211a4218828d13c100160a4804704c22f4c2f58bfb000a06ea0c3c219045e08c44f289ed030e09840dd8b8d0bb11bf637e809b12e51bf60ee89fa8df7077c4fd46f9900627aa37ac9eb1766278a377c22317a5197e17288ba85af0d0419e82d712e5196662680588afb075c0ee89e516ea278a274c26913d511761b18afc862307544fd42d793ee04344f542cb81e627aa101c97303db041c4f5418d85420a9c37d418385421bf20afc6ff02a30a8437a8405054e1be208cc44d0231002e005815102be03f408587cb01b61fe20afc00b0fc6054608380e181c2042448e40e181f60382016c2d90635002e125853f02a20a2c12f802d03fa07b4005851f0a4e093412380fd021603cc0af816b02e2060c5cb828119560e341e280db10d21f64498895f0152023c4a988ee830720fc0c68bdf106d057e0a8853f049603f4145802d03fa07b4126815f107e060c0988837031b0a344228269039e20ea0c1cb331782054c41b828d1089057e0a8853f049603cc085828b04be00b40fe81ed0042011412680db11de21a40c280a90fb2035c2e7859502be))))) (q (q (q (ReplayFast.packedGroup 6 0x180208cc43f0f362f8a036c74f07921afc2ab806d098e1e74280875f050101b63a783c907721afc3d5854706ce2fdc036853b0a4e094c297819909f2140428285090106087c2d3811908661a742c1882d1629169e2b186690c5210fc4318c670e8e300a10fc86d18ce169c2198583105a087a2d3c43f0b4e1e6c513421f836215c2036c74f0aae2fdc1af836506ce0f2435f87ab0a8e09e414080e301ca03bc0418501098a14dc5b9886f043e19940d88c0d008601b466c843f10c521be2ad8b3d10db136c5fc47ab878e10740bd82d302d61eaa150c741054226c22c0c5810a1d087e10f81df154521a62bc851490bf086c662474189b61d0226ccc6b09b21a3a24ac49510bd2196233815b086d217e29b8493019e0fe242dc07b078a319242bc4df052120b6107882d042521560b5808290a7002c5c9474f89b6137c3a747f199ce0fe23abc55b09be136c3ab47dd81420f2c3f88cd687fb1f741fe47ab8a02020a35fc4ff064a131a175c3a505d5095612a86be8ebf039404146af8f562014357475d8bf21cea300c57f0a1d0a463ae84590ebd04461538b0d0c022d7422b829102222dfa427c45912b51bc615082a70de11d360bd80828d1f1a3c222874c909b01e4592482999be084a3b7c4f1035220a228ec1a7090e1474552475b8eb625a43b7484b88322d3a424c44b11010e2e212838a906313dc418484595de2a0c2588ae6908701bc029483f889e120a41dc1d9133120de22983fe8f8b14ac296841510f51b86248818b09451b6e36d86e08c5f00c402c42a98af2143206ec03303160aa402c807900f623b406e8c290c5d127e19c8a3883572bec580833516110376019818b0552016403c88ed01ba170c04f81b30c5e127c0d789270eda06aa172c27107be0b9206ec0330552016403c88ed031620dc06e431f82961f1418f42a983160aa4672803303662e240d784f70a1d017e1c783bb185e017a41cc4f5042120ce06783fa85f70f9c01582fa905f308c10943df8ade14f41eec3df07ba0062154c2a9031618be01981b3091a31b2030c0610c5d0aa6590818b05522e246728512855320cc1548057105e155c0198363106e0bfc588810704f61ce40c3483783161a540d9482f9642062c019882f0366038c48d40b5816a22dc0d948339642062c417cc15038608f428942a980660aa22b5c15509050a1e14385550ad520b601c81b29053111c0618c24904b0f7c05f47839492074453640dd81ba01621cbc39711562e8a0d6c4f7035a18b448d452f8a5e14e4262478185321a8a3b6c58118ba080428a47458b06160420e887e84c7098c160453581360242288c54909aa15820d6c4a110e206b425444ed8c5a32da24ccb430ed910f65158a2109322892209c5810cca143a0ccc5390a5e14d429d81990a210bb6176843682bb209420b841908260ca403d832d19221d143c08787080210f43a5815d0f0613642768b9e82bb14e42978b2f18ba018c279830900d2131441a8513162200140ae4825882e0ca42e883b1101e1dfa067c0c9019e0062411c0e3131d175622585d4863f0e7418f482189b62e5221ac013086920760e988e6872f0e5c411480386ca200a2ecc4170bb1196604e8658902b021c63e43bf84960efa3b1c4f50ec5203e225886e8afb028c2be409981322162405c575186a15bc1c3880980ea143a403c4f5024d10d600684348ec70a543b14805888e2f72174c2df05d20ff2401c3a5099d025604a88588feb0d7c10547dd807a2d7a06cc14301b11f660fa89848ed700ec170830e83d308e40f4402d867200b239cc3c309e613fc1928c2081a3269456140cb81a2032c5b9423b8476072237ec31b042d1bee1e7853719520fa237cc55116a51bd60e288f10922128a339c24f0cbf13cc67c461989ea092c18d87628bd7154c5ed8941151a08f45ba45e586f619cc1bc45d9819e0c141fd45d58e5231cc43745c5890e29a22dcc54112dd15f61d48186845b0a5411644fd8186273a05dc0bb17bd083666f820c89d32cec28a44cf89020af224ec2b3155d098e5ad82628807152c60d43b580520bdc2dc805c864306ec262431b836206cc27a8c54863314e412a8253123625f2188c4cf0a922fb2176c11f024a056c21942eb85d60ca216bc447179101c630e85ab063201c402942cb8156172215dc3991191072e14a81ca851b0ebc4964275834e09b412e427385da0e22137c4f504961452136c619093909a627a851484c30eb446b42358b020b52116c24b05a9087e4eb89db0b1626f2101c30307f614dc4be40c58b9603120f9c677191907b622983f906d6338a0e5c4f519dd06ee29c852b04f1061e11f88de82bb062c47881b1197e2cba010c03b1871000600080210bb1037603c81c281af11e423240a7880a1ce2026c3330ba10006000802183da1bec4b9400193d200044fd40058326305410a4001800212ac010400183da25cc00282691016202400081d703ba27944f189eb195630540c5826f04da2ecc1c68267009a197c4f780a710a227c2053c9ed13fa0ec42c589f8800309a41198083000200860f6897303ae07744f288f113c5000613480a713ea07b44b983af13e60ecc4f88cb518a616c41da89f906b2201406b89e5097e014c0f68973000a202c4048001004600844f789e3182a062c32f825f04e21bf206bc1ed03ae) (q (ReplayFast.packedGroup 6 0xf3c1f088770cc618d437d879b177e1384583442b99e62ee421585bc8167038c13e80dd0b7a02cc0874437808605b43f98c5d09e62484183848d0aae0c640d786e11036250427c8363086e03cc24944958f72101465144938aae09e440b8726886f1a74662829d1362157436d858f0cfe13bc2cd431f89e62484183873918ba0c64141867304f6056c0d782af01ca1b8466241bf82da010c3f984f312420c1c246855709560c64199854104be10041b7836112821a540df84f912360f7c071845f063e22dc1e783e1887e0bc443b89550cc62dec3cd431f89ca168418f85be876f13cc4be87e1094505fe426899d02fe140a1bfccbd16c50c9e3378212864721340e243218602128429b84911065082629c820882db05b4176c4df09aa1d42174c4a909460c24438415d84f20714672824902b90b9627986e119ca21ac0d742098a56082213dc86b04de15f4116420984fa082413d426b977202fa104c6e1041105b62ad804300c613cc5978c5d008212342ab82e50602324c58881bf02da00641ec80cf177209aa172c041091a155c2a08ca1061a0b8c211875505be250406e85bd116e19041728267021d0ad603d817f80fe05fa139c4430ef508d6224858484630b5413b824907c1010e02181ed89b613543ca41eb89aa1f0a0aec2350a1d010e021817d02ba010c129804310d630340b7804302ba07ac15682af03da155c261853701920a741188179059a2ec4300843310ae09ca118c45704e507b61d28cae83d7010c0ae8231008621ac0b781eb02ba0f0c3ab81ec83d705740f5857d008607ac15782ad02ba32bc021886b02ba07ac064829d07460e9c4078c0d10ae05bc139c4d917c507ae0ae804303d608c4129c50102d21baa118c2bd0506094c0e08169042907ae0218283045a05bc2a1855702ba020403f83a3186a13fc1d383c3074a07ac26184cd0926033c139415d808605f40ae804310de09bc0b781ed981a1a745df415d808605a4021815d055a07b427f82cd0a2507b60bc808282bb010c141855703da2d2c27f8253037e057407580cf04f60c9c49a415d8aae010c14181ed169613fc286857f046209bc0b78cfd02ba125426185d104e6220c15a427384e6215c54a415d8aae03d413d893505d20572139c84918e22dfa118c417064a125426141ed8cf20b520dac3d708960bb4058843682b72d2c6788082823303bc2c589b703ba2952077c9a703ba291a065c2950c31032615782ad042902f622f81b5010213fc42d40658a8615bc1eb853c8087010c0a9874f00ca010c05e8501056d02f60a98417056e155c0e08231098a180424a40438e9e019405e804309fe1d32021c119038206fc06485130c7e07040df80c90a26202c20b85570b4e010c42d84c308be112c24a40c9882e0f1c10a845f02b60f5c22584370e52220c2ec80c9187102f63a78065082e032c27f81ed04e603940778bf506e602f417e86e7037e12ec0b642738e9e019406581ed09fe140420b85430106015c1bc837b0646086c07783050dce208c079872483db140420b85050a1208542ea878901ca002407780bd037e12ec13983d903da05b2139c41700aa0c141bb40ef8646086c662853b0bb22c42065c74f00ca0c840e080ef00ee31943a7806501de01dc19081bf082e155c13984c30a6e124c24a80cb0bb220cc2c1860110b206cc43e42738e9e0194077807f0f560c840df841706460d7c067872907fe10ec300824104e60dfc3a082c50c0e2c3450e437f8b160dfc6018b170e810dfe22c886c84e7151c35c874081df0c840e0880b082e155c07785130086130c1bc849506fe112c13983b6808706fc0e08323064a12f4067866519960dfc0b681b1060a010a190c557098a14bc29b82810bb2038c5b940ef8aae08540e084c5098e14bc1298537050203bc190456b80220e12177c66504d107b617e82ee819714dc06581ec86432f1c1af83fa82db150c0b642538aae0c82032c253037e070403284570e9e1d1c27c84ff0436169c43d887300ee1d1420e81710ad60dcc1bc857f10b20374108887d900e2e4a43dc3c710e721bc4aa47478e9e094c0e080650e8e01ec03f83c30a261d9e5c58b2c8c7f01dc31f474780ca094c0e0874684a701943a786bf0ece058412985010b4d094e3b382530e9e1afc3cec8e10a251d9e3a786bf00ca04643a6c5010e8f05542d3c74d08cd094e3a786bf00ca0f1c0c0421587860f24041406d8a8e1d1c120825280cb1d3c2d3879d05a61d9c0368c2310f61e740e0874f0aae1d64439807b09fe0c9441a85130986311c5c58b7300aa01941ba8041042921ee3a7879d05a6169c2ab887b10e61d9a43dc4ff064a0edc13984c290e701b40e08be690db136c3d743b789fe0c941db42d3883a0b4a3cec74f0b4e0f1c1e1806d03820f2404181630ecf151c2b1866b0c1a1a743a082a109f22efc61984eb1811169e200886f078e0b4e3d584ff05a501b63a786bf0f5601b42d3886f0e8e33ac14e886f04622e2c3afcc2d1361169e3a786bf0f5621bc3af85a70a5d1d7e2ab8cc08e8f144c2d3c4f90541149e2a3886f04a7158c335860d058a1d0208cc557098a14bc3b381ba80db1d3c35f83c900da061c2ab874f0d7e01b414e87ab0a8e1314263853717ee066421f811911c22c5410fc4f50a1d04664368c67023106662198439187a) (ReplayFast.packedGroup 6 0x12442a3810f08760392087c4f3021e06ba0b9c2530191056e0a8815a82bf1c84202871482b7151c34e80e482a301b40ac40c981922efa088c53108522c844be40e389b607aa036c20902e2039c03681110fe6056c02182b3181a156c0d8818d0516291c683818d02a20704071874082a315cc30682c10e810446073806d0fe607042a585630cc6180c3308111051e079c117406d8412039c03684f30e7205441e3867082a301b462e819d0412054421d80430ab610fc08c856f07b61b6c0b2815f0526029a0b2c4f30a822d22036c20902e221bc03641198e12110c381406d81ce010c0ad82b3031a01b4021855b03620a2c4d8867b155e13e41b8811880db01b40adc16f04110546104817102b6059424a8043014e1b6c1218151162d05966208c0d037d056e073826b09e608240b9873902ca056a117c8a1045d09c62898c15098d09ae606886f037d099e34484450e11094e26d8c6a846313cc24684c7130e144a0c6c04309b60632117c4db0dd1082607381f30a8213cc3f98c5d033a082402182150d3a303c27c8211045e1a6421d84410eea15bc5ab858505a21caa117c4470d35085638184470d1108263688c8d09de19da0f9c1f30412136c36b420989b631ac64685ef0c1230dc0be873283e730340f986d0837f218c2a581be8383010c26d870a837f010c35b890481cb158c0728662836b0c9c1074191836a220a0bfc4ef0d8d05b6151865682c30d0c4dc4133935626bc1a38ac2820b17b42fc8b4481cf137c3a540e388da256a05ac86b04a609ba059c2990b71010e0738043016602d408281ad0a8e13cc6078015074208441e38c430dea09bc27c8241083a038c1bc810704ee0a7408bc58f0d061834161872c81cf010c27980b3016a04141e381ad181e0c64490855718ba1ce413e82ef01ce0f1c169841d02c2217c1bc4105808613cc05980b5078e310c1088b5102fa02ca067c4f30d8902d6059804309e602d42278301021e041431683d9019e1b62087c00d0612043c1744105808602d408282ec821f0c042a084a10a6e14c429583fc820b13cc1808557165e31742468c0a81cb166c064c4ef0da102d605980c90ab6010c03182ed008613cc1718b2f091a126405a83b7110e0b7c34a84ff01ca224c1e5885481cb010c59782df0d2a13fc62e85571282037410088e10aae250400488b70b72099c138847d021d03260218ba905d902ce064816d008602cc05fc303192d02ce05f819d0166056448040c781ca135413940bf808605b405980c909e612a418181590322151c17f817f086a10fc25184910a5614dc18c80e3018e02fc08b81330d8a02040e281048267158c3348629077204cc0988475100e1ee4431419189e612a42518307050606420ccc601048e08520cbc1c519ca31fa0bfc4f309521aec48d40c982da010c27980c902bb0c0c20b8320819302cc0648159837e1014072c4d50f6d032661f80e500fe0204021816d019202cc18c84f30952128c35d83070a5621c40e280e3020b0adc14040e5808613cc0b680b3046204140ce80c9063206b40cc854705e2038c31980c102b2057441280e482bb00541c282f102ba04743328467108e180436280e90132084a0aec54701cb03940df4159840205fc2c04105808605b418c80b3046206b40cc815d05e2038c00a862d0d3a03242798541094614dc298852b070a065c14084f3094614dc0d6810502b202fa0cbc19711ea33941178581041d04162a385630cd218a433186350182041408083ef0bca07041dc847482bb05b40218231035a038c06480b3008618b4191884d02b906660b68043046206b40718015001a18b406480b3063213cc2a084a1194a14dc298852b04120e1413580bf033205641404199832e09e403c806882b316340ac812316c2066213cc19711ea3394478807d0826084a135c1050202199a118c69d016608c417885470ac6198c31a8863194613f426a86a08463010c61f8ca4838313543d441bf89aa1e820aeccdd04ed039634e81be819302cc0b68043050605741818043016605b4141815d060e13cc0c88cc3033a09ec34e80c9092a2412064c04302da1a74059828302ba0c1c279819119860b9413d885d01ca047c0ce82f10a8e19cc0e0852d01920f0c2868b2d075e10e40df8ca310c506fe13581be81cb0a0c15780e504ed0326141804302da13cc059815d060e064466182e50d8a03241b6823105a21c9a135c3d105ae1a920e0c0b302da010c141815d060e13cc0c88cc305ca0c6413c829d019213cc3af41bf90f20fa20c8c20901c621c20aec27b0ce60c6427985410942329429b85310a561244104819102ba032415688130a1a0ecc1ba40b382da010c24680b50e722f9c05940b58aae14040e084c48167010c0b6831f037e13cc4908c5d060e123418c8437016613b431680b501fa09aa13ec36301ba2502135c0430fe6029c24684f309da150418c8921060e0bfc071826b079e15742ab80430632150424684f312420c1c31683df04fa13e435c427d8fe61a74279892105e21a541af851304820b1430486070c6a2c3413e879b143909f620283ed01861a9a053c0a70e7d09ae1358cf2816b038c2ab827d01ba043c21480b48167010c0b6873909e6248418c85570a82123418384370c5a0f7c49687f308be13b4071869d037e317417f80b30856))) (q (ReplayFast.packedGroup 6 0xd6c1a78355138d038e3618b13138a038a08ec0e7023a0d441a489d4823b272c1ab8af881cf039c08e834b069a276208ec9d306a62c2208bc4f30922129a077c0ef1325044608884af09622b2a088ca6f095a29ea077ca6f068229ca073cafb15ee0d644e440e581ca25b44c681d314850396533883b1479000600f801d0001038e5898b0281a316ec2cf83350b41032e09980ca818f03440638a87135d032e4da8ad506822b22063c971066a26a205fc08117dd02f65658a7b09622b82056c77f08821a6a032c0650e0901b6036865c814f129c29b83fa80ef146c1f6406d890a129a032c72d0a9600142b086610bf2198c2f7829f0a96095c2d181cd0e750156043805480c3021c3ec405580521fea019c1470c85009e38c84050e1d001603680e700c213d40ae800503d9004e1818ca4800b01b4019826f00c213d407387cd0a86010c2ad828b000a0a6422980a70a020634159890f0a0e009a002c06d006609bc2ad80430516018427a80e70f9a0ccc0c682b3155a001400984ff0a02009c1008c2703f230543328cef140e2a4c5358141070e022c024822119622aaa013c4f50cf22a5c08b80e480272ab413783330a2609c455a8247049a309c0fc8c15064a0e540418a07152629ac0a0808b044a01242c94005808601b4019826f0566018427a80e70f9a06342ad828b148e01dc021806d006609bc159806109ea039c3e6818d0ab60a2c52380050cf208145038027155a022c2a380bf0a0213fc25581f1066606dc0e184c1097612fc0098017032a2aa40328385024a02f45558a2f1562017c05681c108de1692002c04300da00cc13782b300c213d407387cd031a156c1458a47018e093402a8069000a01da063c1db152d02fe021806d006609bc159806109ea039c3e6818d0ab60a2c523804300da00cc13782b30ab60a2c03084f501ce1f340c68513049a031c05f807680ab0c1420b805506f5029e03684f50a1a00ce073806d00c200cc14c8453014e14cc56f40a789ea2da2019c0e70792018403684f50f9a00cc14a824b10d6038c0078069019500ce073806100da13d43e680430ab60a2c0c682b30066091c2848ab5014e29ac26383670bfd029e0c981c31526005c5fe84e7155501de0e88a6a8067010c03682b300c213d407387cd031a156c14583c9152e01dc01985830b0213e41508401014e06cc0c580e583aa29aa053c305007a0ffa019c66f09ea06d418d819300661c9a03bc04300da0acc03084f501ce1f340c6855b05162a5c0ed8a4680c301dc094806d03e2039c19980430ab6029c137828b01ca04442a081ad0c5a00540e3843507120544040807f071a0ae40048315023a056461380ef155a281c045806107790566021808100fe0ae46528159008603bc5578a6b148e0dbc0e789a682a301dc03680a702c60bba088c1ed01cb01b4053807701ce044439c80e504d201b2088c077022213fc280815102ce21ba0a8c06d022213e4053826f0541047603680a704d1045e0c981c30316083a088c0a718ae01b205fc51300da091c13780430326070c00b8385031a0acc5558ab509ce2a4a053c07702de01dc05380bf0086156c145811100da0a6444885090c5a13d466f813d042502fe03680e700ee0f0c05f80e582c61992053c07702de029c0f640bf843e01b2053c55b00860a2c07383c7014e142443780e5182a2f1c05f40e58ab6010c14580e7031a0acc07280be814f039c0368077014e13e41e3886f0541038e66f882c814f13d414c80430ab60a2c07180a7031a0acc54b81df134d038e021820f03262902053c36701ba131a03bc06d01ce029c03b807b07920bba053c043014e01b427a80e7078609bc06380e302b220e4607824109f2151c0a8811681c7039c03680e3035a00340348043014e020406381c900fe13d41e1826f05720e342ad828b023a11ac6078b2d076610745058ad3158a29d456c8aaf0116012c113821c823b029c03680e7078609bc15a40e3808601b407380a703da031e1e1808109ea13fc35f8513106a070c11b8004816b0a5427a8327077d029e03680e7016a031c05380e700da13d407181590086151c073806d09ea038c2b18661161a156c14582b3035a0054198862d038e00340a889b10b22338427c845701920f7408e85130c022ff4219411d835a003431683dd002a199408e8b4682a3010c077c4d50305029e073806d01de02d4073806d035a00340348043018e31740ce81510482029a0a8c4f502a214041188581105d05462ad828b165e18b427a819b0386084c3b68b210e4d029e48081ff014d031e0d6800d0c5a13d414a824b10d601a441440b580da13d407380b501c6031a05ac06d01ce02d4077c8390f56055433240b5816a039c03680ef10de156c021828b00da13d4073818d017e26c427c85270482144c5e38193041e062c41640b5816a01b2077c0430ab60a543a2828b031a0acc43789b1155e13e42c08835040203961b880ee81c70f1c36240c789aa038c26d86ae817f010c0c6849c80db039c072815b017e056c07284f300da039c0638c0f042205dc67640c98f6211643db40c782a201b406380c882b701b40f6410f8ef21e3a072c0e700da03940f983c7112613cc607817d19d903960ad806d01ce039420081ed15660c0c10184910c6e3292072c17301ce056c1818ca51566) (q (ReplayFast.packedGroup 6 0x10ec0ba8639027e1df20bac19d0bed048e0d586b10f821eb406ec3d1018623f204ac09501ba1e5c41f8037012a03743a984dd034e05d206ec037107e0c2c593810701ce1d2a04ac4830afe221401b84830afe317428a8ca5161619b42f48752806f120c2bf821101ba048c2418451041e02540bd816b02fa00dc2c1857f0ffe06cc332831709fe0de44bf810715ba29dc0e88a5081bb120c228820f012a05ec0b5817d006e160c2bf80dd062e08443ff83790cca041c27f897f15b6293c0e88a7481bb120c2bf817b02fa0372091c4830892083c146817b02fa00dc032857f0246037606e81b389061144107809502d600dc2c1857f042e19941d984ff06f225fc0838ac914de07445254123866611ac18b840f0c76186c0e08ba306f2041c40c40dd8ffe084201bc4830892083c146816b0386028411980370836041c1228378806f05ac0be81c30142120c22884490b0615fc2358be104660ccc27c8b5103e209141bc80dd020e03ec0788037000a0bbc27f812302f209da091c19d057206cc09186ff11f2080a01bcad511a22b4401b8a0c841f070c1198373076605f40b582ef16a1070e241857f0421061e1c58114824b109422f40d1836222e405fc1a703461bb2001c011024a000c0688009156e2ddc05f8187102103462b78011002a005c59f8c39199e0342001c011024a10a40088125002e083c0e185870ade14c42948213182630c455b859909c6162459f80030de21324258824b03ce1b2a109c20f002204940ea859c838715d460e8c450385083e008842f024b016403d8b7702490826246855319262dd4040823d06522f6a102c4190ba5080e239868c8003000402941ff89e607fc28688ff075e326c4be41ff89e607ba0fcc9bd15d6077c54e41f383e607e44e881d5132d07e60ef8b6683e72a844d081d714c907be5fe8c73191507b654f81ed03be075c53141ed933e07544ca41eb834e068c36041e5935a26cc216898081c7039c41380e283b725d4100872683a70acc00441cf89a6121c25c41cb871e19220e0c5cd0c360e744bb8b6a83770d6419f89b8836b29fc4df81d715d906965bc83fa832732f408f883d0871064603c87ee82ff29bc1ce8a7682f321d461d821280db1504415856f00d905d60d5830b14b1057e0d38488826706d436a412788d2335c041411780fa01fc28141138a522f5a074c01717b1039627881a4816b280c2598a0e81272b942598a8080cb208400980650086024c0ba8732804f009c093406581260192056c4d30b89029e3e28566812f092c05a4093800a05bc4108093077e07940be8c110cc6180c0098c6b179a025c0e5869f02261e2a04bcc0318ce20145ff4093800a004c5ca8c110cc617bc64686d680eb126c087406382661e3a02fc00f038d00de045805e804f00dc04b401998b61dca009c547000a004c2b0866b0c1a1704396401382de05f40138013094a0c0c34e8a8d09d6123451f8bbf000a01d2009c01300c6009c04982c909e6330c65286bb032e14ac247830704aa0062049c02709e6329435d8515032e0db42b840758d3a2c12031cc5d00260a0c2798cc30d76065c0dd402780c6092c04980630a8213cc01382d1105633bc036c86700e9009e013817d014e001421d8bcc80c7156c031801300da009c049817d0802029c00289a3032202b45e640a782fe1ee2049c55b004e05f43aa402798ba024c1258093004e05f4002854109e612a41688cef1912151c03a855f0b0a198c21d88af014d009e65280271942024c009824f04922bf40e282cd04ee03d43a4406d850613dc14a820f045a01b408b85da814f166c3dc86df0c8d024e279817d02f22c3a036c295012a085a013c2830027156c013801300ca029c0368c5d0126046400286b502bd01b6032806d014f317405383be80db009c036855b002501b662e84f301ca024c21f854b000a15840af8abb0cc6328c24a863503820bc41f2806c81cb009c22680650ade0592049c02701260a5c03240138026018a053c86b04de0ea4074409389e615042908cd2804f029c3b980e5014e024c032817d004d03960538093042a001407280c30d11039628c85f30abd024e62e86bb038e0194002854b0ac2198c2f78abb01863234342824b0ec6024c2b840a78026073c27b80650ec60394200809504fe029a072c065039e0efc0c98763124e092c39e810b01c9073e0e9800518ba07b40f781db03d615242a58267039d07be0f684b7000a159433181ef080e1a120f7c1d30da907b662e81d303da07bc36481d308121ee20f7c1ef02ff10240bf41ef8f2232345b2851083db00142b286630bde323436841eb97d632320edc6d508121a3c20186b283a705f403241cf88061c842048700812f025c3f5807903dd07062778ca3170a1b4a0dfc0fb06f106d622186ce82bf2e7c0af8c1a834b069432641b38e3a15443df41af814a0f320d6c7b307d906ae0ad875a82bf15242a5815e8337234c66d850c832b0ce4553418d81022fca0c5caef15ce0d1c4e14177895e12b453e40f7854e03da0b9c35d0c3e157a0b3c17315e2059c57c833d15e905ce0d5849f15ee0cfc579416786920cdc57f415d93822ba41a08ae4812f025c107415b82b61eb4179879682b70bcc3be41598ade08d20a8c66d0bd104ce1798776824b15bc322411d8bd21bdc073c11d01ce) (ReplayFast.packedGroup 6 0x31202ec02914ea29cc0118a17004a03ac538838f00ba0d5453c40eb82060b7c0148a7514e6008c50b802501d629dc23783930f76264c59f803506c62ce2075c103009a0b7c09180eb023b205459f8223084a01845164103805229d45398023142e0094537833d0722017207fc0f1144500a6084802881f70d842e840d38046285c09180a9029622fc10c8bd080c3008c50b812b015616a42d580d517ca018408a40b98046285c516812b1326021c0558a6d101a0b2c5398a750ec229bc48a82d9102a29e42d485ab0c3603545f280b900c229ec08a85050a1210943c440618046285c0958123028e051453b8a6b075a24944708060819b0b8401a836d16a90306212838281632eb465d8674815f224c2e18cc2811304244c940559a0231640e54023823a015401180b1145a022407d81370b52173406c4089811229b40668a75069e29e2011c08914da033453a812300460ccc1a880c0804704bc51680cd14ea008c23580d90bae2cd430285af08160f8c0968055102a1a5c500408981fe29cc0448a6f019a29d45908993068a03fc5398b211326015404c8a01007e20542d485af0b9a178408183e301a602bc05881751445040e0668a75004611ac20540ff811229bc0668a7500aa048c19e80ff0c6216b43f58a01102a04b207fc08914de033453a833d072203ec4c9802308d6023c1dd4089819a29d4044899306c603fc53981570e9503fe044899305be2c62044c089190a29ca044c1ad1402033453a8357102a16c430985ab17ca021c011846b07760e5453d8089027e2982066c181027203343e48a6c819b008c06681390302040c4c980ff071e06a20d6c12300aa1faa0c0c103132629bc0c08a7301de0e4407f8a6d011e0154011846b0246216450083c11029060624080228273107401140ff804611ac0d640eb88ba264a030ca5f00c22982014c99314e629e400e8359005103362408a7280ab05c4011403d878e1742014c815010e1f4a011c0eb01fe29d40118031007a25d2011c0fb144600a419980231326015409b85a90b9a0364066413793262054393897517c2280202ac13714da04a402a8139140104de0c0802906660db41af899314de03ac5118c7314e205945d18a010c42026459a813702e9060607f8181037e00a20c0c1e714ee0ec40c041e794e60e4c07f8a7508de00a40758a2303d204b419981e683d3052c2e6856d01b2116c51684251705079e047839308de307a0d6cd010b62184c324412d81f6264a014c0ff005104160828258818318bc4c9402994ea00a453680fb13260d443a54029824600fc0148a6f01fe030453a40ed874e0602066cbc5145903063a58345035900a6011803f0ded008e06083e3005229cc0118a7503ce03b4511815703ea264c04781e9019a1a4c205863b0bc217342d780d9102a28dc2ee812c83d307a4537820305be00a4539802314ea079c23787d714ed080e0fa8993005229cc0118a7503ce07a45378a6d0e52075468085b10c26072c0d441f583ce048c317415782460d241ab8a6d132600fc02c40ed804629d40148a7302ae0d5c076899282af008c53a802914e6079c0f48a6f03ea29dc23780cd0ba2055a0fac7db0e5211820abca7114ee203c3b28157180907a60118a75005229cc19e874b03cf008c01481bf004600a40f380fb06f5079e0668333004600a4539812305fa21641b18a011326022c40a85b10c26079c1d0864b14f5079e4c9801d14ea0c940c081f714ed07562378b4114ed06a62e88a708047105c1f98a6d005229cc1f181a914de040c2e8899314e20d3401181b39a020b6c34841a987e629b40148a7307c60cd416c81031326008c3488d008053048c0d48a6d0052082c0d98103122a1d2a0d9ca6f14ea0cdc3a54029835229b40d98a7105b60f8c0918333019a1fac500802905ee18442f1861b0b6220544c98367174629ba0d9c12307460f3456781a908021ca466741a982461fd40d9836d07e606a20e1cd05081906a60d485090e4d06ce09187f507e60f341d481a8835b01644c941a994f22c9c2638111000a1e620bdc34502c905d606c8a2c82cb207c40a405d811625ec02e415181ea288a09fc395072629ec3668a76826730645384123813602844c9881d14c104760758a22823329cc537833f14f1043e4c980dd94de0d1c53c40898f6a02240f881f5147607a452f40758dc2329a021c04300ea16d408e407580ea10ec34e843f0ade05940878793050a046415380430352079c3e84043808604cc21d843f0ade1a74447879300eb10fc2b7869d087620840b2810e80870374021812300ea198a091c7930032159203ac5ef0f26095c0ce801300e9010e3c9811d0086046426d810f0026067412b871f053e17b40ea875c823b196c39840dd82661a7421d888f0ade10fa04ac6450b0901de3128076806f025401b874a812b00dc04a80650a6a20fc06e80410239037601b809500ca14d40734095806e025406e85350e96174c0a880e681bb02540ce803709061124228843b107e048c24b81ab0d461e3406e877c824720fc04a819d006e120c22484510876048c3b4883f0efa00dc3a98483089204fc3c682f1165e025427c879902ea18e432a83eb066e0d3c245854d096904fe04a84830892114421d883f027e1e9c35680c302ea18e40d6413f907e025424184510ed2)))) (q (q (ReplayFast.packedGroup 6 0xccc4b34025802a0ccc0158993005a0004538836506c229cc0128a6c802b00a4539803b002a29dc0aa847b107900ee0148a73005a00ec536802b13260d444018a74802b00a4539802d007a0ca4008802b132623144638015102a28040358653026d00560008a71073200b401e8329002a00ec53682db0b52183c1c082bb084a28b40a7812102e20a42014c00114e200ec536802b1326340402a85a90b5611ac30780291702116453b403d807629b40158993005a0e94539834d0e9500ee01682df06523244015803d00761c9a01ec001121500ee53d802d076229dc091803b0b1629aa01dc07f01020b3440b8b8b03f607f40bc402b805a01cc0848a75007629cc016800114e2008c50b8a6d00560b6c1a483e705ee18ac30b84250bc229e4002841108d6075201dc109164203fc0118a1714ea29b41f3800114e20b6c015802d06ce048c53c834f05ee18442e68bd5006629da016c02d01e2264c06e8023142e007c01e803b000229c453782dd009623144638165174601c45008c53026216c45168949015602342ca8a61033e194c51d8039040d00f608c8a73005a00f404780c0807b00045388a6f1746314c2d8802d0046285c4a480c0807700b4537800114e2008c50b803b14e603c44c980ef003e023c062403b805a00045388a6f05ba008c50b80f1132603d400f8a7502f60d1450080710132177c5c78a6c805b00ec511800114e229bc01e8ba3021200b453a403d8046285c05480010246188459a8d1116d60364681825f14ee28b453587df10c2242a01dca2314de00045388023142e264c00f810f00762e8a012cd01011e009201dc62118a62cd42d88843114900ce23d8ce8805f081c329402d868629e2014c623024a2e02012c5b10c263062010c86508bd00060008a6d004a048c46288c70052280401783a31006133c53783710096264c53c8021043200ec53d8111005a0e7c428806f006500ee1d185050ca60182019c993179e2f4c0468a610fce2562010c025005e0e8c2678333100629bc0008a6d0046285c091826117d20aac53b817f145a288c0558020805f00045368025024629cc0178993008a023c68085a9006600ec53783ab14f203d4511803d010609845e8814102a629dc51688f314d60e4c152864e807b0094539802f007629bc1d58c4b01ea288c0008a6d132634042d6807d14e6264c0478045024600f453581490d0204fc06f86ef14bd00f611f879c807700940a88391004a00cc0008a6d005e264c68085a90b9a16b4047804502462dac53b847908ca0984516821902862f4a019c023142e02a40a8402f82120092014c025000200a408480b8805300940118a1701ea288c05480d714ee052c0148be9043200bc0bf88bf010e0222017c761004900a601280f51446035c53b814b0046285c0548047000229b40918a730052022c094802f072629bc1d585d117a20ccc1b48219176a04da017c335072200865b585d718a61f92000c0250046285c0108a0101f629bc0178a730052022c0958a2d0212264c07780010b5203d451181c101ae29da017c02507460dac267402185c2009401d802f0042105c1894021824621043168021193600ec0918069075a1d64644402f8076048c034884105c2231c18688310ed500960118025140200f40178033009a29b41b1805c809b02c4094803305ce0eac0268a2d01a629dc0a38023142e02ac53a86750b8e03540c340b1804a280401e802f024601a2019c025140200f4017812300d2034c53b8a7514de05fc01e8023142e013451680ab025202c453680cd14e611bc019842514f20a3408884c702e21eda01ec0d314ee00945008a7506fa23144638993007a02dc0468a7314c22fdc3f38a6f068a03ac09e813b0a1503ae0118a170132019453683e703862eb2069c0d3002232b2069cc4914da0eb40118a17009a28b40558025140229d40918069025219d42e380d5070e109408a806f0286172451180c181e2264a05bc993011e00f2030c56b00d101360a78123004a28040268069001a047a026c02502622802012ca750046285c0128993010e01345378345102a02dc516812b0596018401480c114d902de012837d01d629dc2188b1f06fa00940758a770862264c53a804d14de0d141d6808714e600a409480b7165204b4511404d86fa00940758a7713260b9c026811c804b00941738b19004a0eac0118a1714e600a40958a2d01e2288c069892b14ed034e045839301a501ce091845c804b29d40118a6f004a29b40668a73067a040a012ca6f14ea03c4511833714f229bc16c8023142e0f9c0258025024602a40978a7702aa04e449c831d00e604444528717175e173c2eb8a5f0bbe18140c282fb0622103209cc3e7004a259c30e412f97aa2cdc5d6410394de29d40118a1714e600a40458129025628b40788a23025a119453b846f020504b6235810314ee10c449780151661040e1c881c1183d03ae4c98087007b29d45388023142e264c00f803d03ee29ca01ec023142e264c00f8123074600f41e6833300a616a430d8c7314ea29b45d68bf714dd00f61d18993193629d40118a17003e29b41a880530b52186c5d6803d14dd031640f805280bb0b8459c8b3e800f2ef42db85cb01160f9c33a8007076900a6539808b0046285c012802914ea0174536834907ce2ef41da85b7000e) (q (ReplayFast.packedGroup 6 0x643c3400d88e21592004c0091906003465c8289007a15a2004c89b00120034009805509e6009462381af0d8900962798055148a004c0068b930562311c210888516de33b431e801b81ee1e14019884480270034279889b00aa004c1448c83197200dc2b4401391360acc279850f00ea145400984f30a2a143c1d480090035004e5ac852b09420db4029400d8096004c27b84a3001a080444d85150a1e0ea4004806700370644281401389ee128c00682010a2a317c590801b0c5a0dac2e98b4f032e15541598052801b226c01780090052003400d84f718be004c5ac8553004a0ad4362402589ee006c62f800d005200bc0098b5903fe14b400483c9178200ec21c4013801201044438b43004a064c6348893002610e408b811e805f00a4006800908aa13dc00d800d113600bc035867c805f2d6401c8112805313dc0148113109500a662f80a7005213dc677862d003600241f883f50ba62d3c044819708be1554159802f0bd21bc414881b4805f0034053801b00120dfa006cc5f113613dc00d862d03fe074c448802f0ba62c9c0cb800d05fe058c02383a100b6041c1bc405b85662c84284805381ee07b2023c19918d100362e9800c805f226c2108053001b317c014801b056613dc251800900d2091c0068183005d00ee0aa800909ee119c41e803a807300240538454803b01cc3c3401b80ba0182009c039019d0036279801b005e1bc4279801b09ae10bc00984d7184e13cc00d802f001a29140048129089a117c00e80cb021617a200ec509182e06bc4b18047012e07c41c6814d008a0074043805b0b66189c045822b1521012e295879e806705dc049402f801a13cc52280090066113422f81b501920a4426b802f012614240c5403389c6004e27980b319da004c287401b8b862c2c254400d865e336c469819b010201ec63040078136016457e8031157e287c0038add001a2b2400d810915b5006e09780f1145500360038add00b200c40068afd124e042400d8abf143e2b6c1f38a0d01e228ac5ea85cf0c462e1c5918a35029e04842e8842515a20b6c1cc8380800f249c57e8059001a00440188007143e2afc5068129025604240aa8a3515b60484497842515a21f5c5648337072d001e02c80110096001c1948ac8800f001c0198ad480970ec41d38ac9000e2b5200dc05900622bf4084817115b620dc5938754800f2bf455f82d9009601640188a1f0122294c00d8927141a2ef419a85b7000e185456d82f901f210f40d080a90b2d025e4cd89d10966277204ac0051a19023e24384d301c9022e0248c9881130cb45b8893280ef069c03b407d8bd22dc4073402d80fa00b203fc43b07ee010a03ec23b174e0b5203cc0c30d1501ce002807300c901de0d186e280e706746434071951e26ba037c48701c901b60d3825d04ea01dc2fa406180120182011c54f004500ce051803280d70acc2b780030d79019e279806680d333dc3004067965e31742f582df04110176125865f00b90186435826f07520af202ec16f04de21ac1d48097047205a404140558ba6014e2798b2f0bd60d8416f82091519011e05a8a1080830f5c171403d89e600de2958cb28027305c2864009802613cc2a08037090211f428a8c43007a2d44100858519ba002201ec4f3006e120428a847d00d900260ff8008806f13cc01b847b09d100de279803708fe07bc020803d008e08fc2a0857709e60b1c66e404789e600dc23f854103de01042bb803d058e004c3ee850f0402230a020c4f30a82118c023857d101100de01b850c807b014c020817d02d605c4279858309060f1c1e287dd0026024414d82010a1e020c67a803d03b5014e0be817109e6004c029850f04020a6a029c58309060f1c02087dd00261424279809100ea1c9a020c05502d6160c2418041091a2cbc6428cf50985010602a80f3059e004c02084f300a623c410089450515014e279858309060f1c0cd8055059e004c1e280410a1e140c11e828b01fa03cc0b8810700ce067414080bb00a6063a02ac0fd02d605c41678013020e160c24183c5078e019c0ff8041033a13cc296852b08662734250805d1686321428781210536049c67a8559007a014e3a58907129a07cc4c1812b0d521e0426b8c868083004c279854100a6128402a83c7078a120423f8c850ba62c9c5a781070a5215540898b2b00ba143c2c680f703f201043a5405d840205c414d405589e6014c2508c690a2a017402a84e9006d01765cc8009075e1b9a02ac4f308fa14540508c690026150464a882b04021ffa029c01309e614c42958b4f0ad2120423e85151886325410088ea802713cc009841f1109004e0098c5d02fa1e6439b804d89f6153435c40478a8213cc0ac83c508fe0252020c04106b60d14572404182c2270201ec1bd032d00ee03f807b165900e603f807b01021d9a017c15d03762b8c1a389ba805b06e4000402b80820c3c20a877080532c84057402592422a342f580410ded008e12182a312b9007e0158bf10179005603c82331a2500060158993002a0ccc0118a17003e00b40128a6d06be29cc04780530b62184c0008132804b009453a80150666008c50b802b1326007c0008a71118a231c1f381b314e629e40ee8a3b005216ac40a813714021c9c01c802e8053008c50b802514ea0f9c0158993000229c416d8015003e) (ReplayFast.packedGroup 6 0x12401f8009010201ec04889af00422b0c2e883b3159a2b5c114818d155a012c63a8051009e2a641cd8c2704a216cc5d58a08804300fc004807b0122014a004c01d0012007401f80310832222c074832902120082025c031029203d45144047803a00fc484801d11362e7201fc01d0012293403b8a4d006200fc54c81d9021226ba01fc01d006224241238109003a00c420c80710002071400b8a15003d00f620c801c80772de400e4037999a007201ac89b003900ce00e8289003a002400e8cb9003609ec03b806704f606c45294029802601b2007c00f0039009e19580208037242400e40198032006a00fc32d004100660f2805d00a9003600e8b27020e00740198b4f0a5a00640138583001200a42aa85530afe2914229801f0132321401b8509003a32040064033803a2d3c2a98453089e15fc640819b006a0dfc01f401f803a2d3c2a9857f0065006600e857f190200ec00c800f00ae310c4c44019803a00ec5a785530afe007c2278019006714341bc83b30bc9006600e8b4f0aaa32045938009036200cc00c8c8501fa069200cc01d19020acc1bb801901ee295a01dc01d169e155464080090362113c2a9857f148a066c01a803f0322305c2b84035803a15fc0078b6d008d00be2e9801c804f0fdc1fd8937005e007402085830afe3204025801d0ba600ec0748017004d00c6593801c805f00741fd8b27169e154c017810106f500be080803c8053007400880290ba60c141fd80310ccd00a601783fb006200a2017c01d0fe2114c227802f006a00fe00e8b4f0aa600f2014c01d002200fc2e9802880ab2b1c519842d1581014e029805500be26ba029c05b136900ce0f58d07109e1ada017cc8306fd006600e8205003200bc0298019005e0c0c019401980ce0dac2b385451902019439680190f09019e029878480cb0a1c032800909a61c2a032c2870e19018e02980230e45016e02d8ad480c30cd43a5405f867e1d2a02ec33b0e95016e1a0874a809f013c3a5405180a21d2a02ac3470e95014e26b874a804713743a5400b889a002a00fc44b0015003e02a878500aa226c00f85170a12027c0078371021a024454d400f80aa226c00f85170a12027c0428053164200245a78b270a5a04041fd800f0666135c02d809115422a240e68a5a801f003c3968b21169e14b427c8053113600243a583c700fe1b44011808f0e35016e59381010666135c048805b03722a2c19b8a8480b71adc3878a1314b20f9c52e401f80aa226c3c28743010a027c1b8810d00b2017c00f40558ba60434484400f91362c8404f8c8106e204343a58059012224240078085038e001c000878303a20ce45254053809609ec0868c808097012c1b887428097226c590809f00b20244493800f00222c6402585090cb21d0c26382b3000e043402981110305014e3a58007021a0654554404b89ea0834287402d805a0024399404786e6059c3a540418012007201ec07d0e9500ce26980328077199c014403789ea1bf2019c0730f2d00be0398798805b01cc39b402981c61d2a00dcabd157210b45184005800a0baa006c2b30035002e005800d0e5d0086063874a801b00340108025834e0092006c00d11361c1a012c2a30be100863c580090019002e0b7800a802b06e4082401385e61d2a005c00d001600243c5400b801a226c50d85ef0c12002c48b870680171cbc005800d80e61e32005c285001a002c3c6400d80ca067404a87068017320420f80090f5e320c021828919721d2c005871112121e94268806f0dba0a54012400b99721d2c640840105e61a940d382d6800b002c083800480170384002c03b00160f1c076800480170054005874b001a0d44009401580160034017803a801b002c200874b12f21fa40198800801700343fc800500162df423b8868801b00ec002800d00520ec42bd85250ba211dc010400d8e96001422b85410a7e150c1858015163a004c1a6833b02b6251c23b8043001a018a009c74b0a82150c1858b1d000a14fc01e8477084500162a08543000a004c3a58037005a0c2c58e40298a82150c18580290e9500b601b80130e9600140208029805a00a2020cc85007500de0858036802700dc085803b078e14fc2a18041002625aa020c03b078e002c29f85430082004c481404183be001201bc005001623dc0ef8922800b00143fc80db006e1f2a002c7fd00821f3c0a5803b000a0ccc1b2836b0fda1fa41ce87e50c422cd445289ff0f95001629f85430846011c2a1853f0a820c2c3f481ab0e9610041dc83170a8e00140b940478a82150c1e3874b06160054400404181e61f8a01ec93b127a0d043f4403b801621a201cc0790e2500de07e87e280670d3c1a987f8805f0e943a58c29005b0d6c1a88942805324fc1a9896a802b00545a687ec802b0ce41a387e88017028400580730051002e03980150a7e214c016800b188e1ffc6558c510f8e1e62016c00b005900560398015005305bc0148541001614fc2a187bd0f461dbc37240298a7e1aaa00ac015013a02942a0853f00160aa40d880bf005a086c01740158052214c291851f010632ac00a8541066203a429f857900161b1405f802d010a00be44a81d70fa900a64298081005100b62a0853f01a100a621383b30551000e0e98003186a331a012c4ab005900660dc82a304c5001e08680068027))) (q (ReplayFast.packedGroup 4 0x134c0d380070a3a0f4c1ea81b9034e134c2a8848705ea0f9412d81e3099617b402285e70bf619440f086f91742099460380ad039e02345db814903120e7c3fb4001807a0002001c00d006e00bc01e804300a2014c001800b09f20084151805102da13ac287850d04820afc30585fd168a06dc263852f0009003600684fb0f29003627d8049004a002e38d84fb0e1a002601b802f007a014402980430046057a003c26d04ad0006000800d00760fe2000c0fd006a006c018803f003a00040038041001210a400781b101d20154393800b00620104015824d003e209c08d8ce9026a0062007c01d000e01044ba80098392071c0408191002e1a1c0134007806200f401f80410616003c004801300b200441968047000d004e004807b16ee0cbc003c05b00650006018803d0082007400d805d0002001c01080150f09001e021877300c600a438d400180ba006c02b80010062017c3b9803900c6004c0038abf111625d202fc1b90f09015e00e80570391017601f803080672a9c0308aa8805b00cc01640038066000a00ec89d003900ae015801c80b700cc07b40578066213202ac88f0039014e5ac801c80a3154c00e404f80661bca025c0330e5501260198734808f00cc159403f88420072010c0330e59002600e8c4f003a226c01980470002) (q (ReplayFast.packedGroup 1 0xc000871b000b323c5ab81cd112d000601a8021004a1c34026802d0002001402584fb0a9a069c2394005806a13ec2a681a7000a11cc0274005890e) (ReplayFast.packedGroup 0 0x208001006a1c6c01080030009000600480350042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22960 : (runProg 6 (evenMask 217) (s22960,get4 s22960 0) p22960).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h43 h64 h76 h80 h84 h90 h93 h102 h107 h116 h117 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R (R (R (R Z4518 u38 38) u43 43) u102 102) u107 107)
  have u5 := (R (R (R (R Z4519 u38 38) u43 43) u102 102) u107 107)
  have u69 := (R (R (R (R Z4520 u38 38) u43 43) u102 102) u107 107)
  have u26 := (R (R (R (R (R Z5364 u38 38) u43 43) u90 90) u102 102) u107 107)
  have u29 := (R (R (R (R (R Z5533 u38 38) u43 43) u93 93) u102 102) u107 107)
  have u53 := (R (R (R (R (R Z5721 u38 38) u43 43) u102 102) u107 107) u117 117)
  have u63 := (R (R (R (R (R Z5724 u38 38) u43 43) u102 102) u107 107) u127 127)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s22960 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6022 u116 116),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1113,(R Z6961 u28 28),Z1113,Z1113⟩,Z2242,Z3589⟩,⟨⟨(R u71 Z332 71),Z6260,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1393,(R Z7603 u116 116),Z1393,Z1393⟩,(R u80 Z2498 80),Z3883⟩,⟨⟨(R u76 Z586 76),Z6516,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1746,(R Z7828 u116 116),Z1746,Z1746⟩,(R u120 Z2858 120),Z5449⟩,⟨⟨Z811,(R Z6769 u28 28),Z811,Z811⟩,(R (R Z1893 u5 5) u38 38),(R u126 Z3208 126),(R (R (R (R Z5718 u38 38) u43 43) u102 102) u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6070,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1141 7),(R Z7205 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u76 Z2288 76),Z3647⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z6364 u28 28),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z7716 u116 116),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R Z2607 u116 116),(R (R Z5007 u38 38) u102 102)⟩,⟨⟨(R Z647 u69 69),(R Z6560 u28 28),(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1791 u43 43),(R u121 Z2950 121),Z5489⟩,⟨⟨(R u20 Z868 20),Z6832,(R u20 Z868 20),(R u20 Z868 20)⟩,(R u7 Z1997 7),Z3328,(R (R Z5756 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6124,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1182,(R Z7512 u28 28),Z1182,Z1182⟩,(R u62 Z2358 62),Z3750⟩,⟨⟨Z440,Z6404,Z440,Z440⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z7748 u28 28),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,Z2658,Z5241⟩,⟨⟨Z705,Z6620,Z705,Z705⟩,Z1825,(R u126 (R u121 Z2996 121) 126),(R (R Z5619 u43 43) u107 107)⟩,⟨⟨Z961,(R Z6854 u116 116),Z961,Z961⟩,(R Z2055 u56 56),Z3386,Z5826⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u38 38),Z6208,(R (R Z271 u5 5) u38 38),(R (R Z271 u5 5) u38 38)⟩,⟨Z1358,(R Z7578 u28 28),Z1358,Z1358⟩,(R Z2449 u107 107),Z3858⟩,⟨⟨(R u76 Z520 76),Z6452,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u65 Z1692 65),(R (R Z7768 u28 28) u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2722 53),(R (R Z5278 u43 43) u107 107)⟩,⟨⟨(R u71 Z751 71),Z6678,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1846,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z5674 u43 43) u107 107)⟩,⟨⟨(R (R u20 Z992 20) u28 28),Z6885,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,(R Z2131 u107 107),Z3501,Z5988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6030,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1119,(R Z6996 u28 28),Z1119,Z1119⟩,Z2259,Z3615⟩,⟨⟨(R u7 Z337 7),Z6274,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u76 Z1439 76),(R Z7616 u116 116),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u57 (R u53 Z2512 53) 57),(R (R Z4955 u38 38) u102 102)⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z6528 u116 116),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1758,(R Z7844 u116 116),Z1758,Z1758⟩,(R u120 Z2914 120),(R (R Z5457 u38 38) u102 102)⟩,⟨⟨(R Z833 u25 25),Z6795,(R Z833 u25 25),(R Z833 u25 25)⟩,(R (R (R Z1922 u69 69) u102 102) u117 117),(R u63 Z3230 63),(R (R Z5725 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6082,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1148 7),(R Z7252 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2304,Z3663⟩,⟨⟨(R u1 Z389 1),Z6374,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z7734 u28 28),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R Z2612 u116 116),(R (R Z5024 u43 43) u107 107)⟩,⟨⟨Z652,Z6572,Z652,Z652⟩,(R (R Z1813 u67 67) u107 107),(R u121 Z2954 121),Z5596⟩,⟨⟨(R u26 Z882 26),(R Z6840 u28 28),(R u26 Z882 26),(R u26 Z882 26)⟩,(R u71 Z2013 71),Z3351,Z5769⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6144,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u120 Z1217 120),(R Z7523 u28 28),(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u126 Z2377 126),Z3762⟩,⟨⟨(R u76 Z470 76),Z6416,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1637,(R (R Z7752 u28 28) u116 116),Z1637,Z1637⟩,(R Z2663 u116 116),(R (R Z5249 u43 43) u107 107)⟩,⟨⟨(R u7 Z722 7),Z6636,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1829,(R u57 Z3020 57),Z5636⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6859,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R u120 Z2075 120),Z3413,Z5956⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z6218,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1372,(R Z7586 u116 116),Z1372,Z1372⟩,(R (R Z2453 u107 107) u127 127),Z3863⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z6468,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R u65 Z1700 65),(R Z7789 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2738 53),Z5292⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z6688,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,Z1853,(R (R Z3119 u116 116) u128 128),Z5687⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z6890,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R Z2157 u58 58),Z3512,Z5998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6048,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1125,(R Z7036 u116 116),Z1125,Z1125⟩,(R Z2268 u12 12),Z3632⟩,⟨⟨(R u7 Z344 7),(R Z6288 u116 116),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R Z7632 u116 116),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,(R u121 Z2542 121),(R (R Z4993 u43 43) u107 107)⟩,⟨⟨Z599,(R Z6538 u28 28),Z599,Z599⟩,Z1762,(R (R u120 Z2928 120) u128 128),Z5465⟩,⟨⟨(R u65 Z847 65),Z6807,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1984 7),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5733 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6092,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1163 71),(R Z7354 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2336,Z3691⟩,⟨⟨(R u65 Z418 65),Z6382,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1600 u93 93),(R Z7738 u28 28),(R Z1600 u93 93),(R Z1600 u93 93)⟩,Z2623,Z5045⟩,⟨⟨(R u80 Z680 80),Z6586,(R u80 Z680 80),(R u80 Z680 80)⟩,(R (R Z1817 u67 67) u107 107),(R u121 Z2958 121),(R (R Z5601 u38 38) u102 102)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6844 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u71 Z2021 71),Z3359,(R (R Z5791 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z6172,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1229 u84 84),(R Z7528 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u126 Z2390 126),Z3786⟩,⟨⟨Z484,Z6428,Z484,Z484⟩,⟨(R u80 Z1646 80),(R (R Z7757 u28 28) u116 116),(R u80 Z1646 80),(R u80 Z1646 80)⟩,Z2669,(R (R (R (R Z5259 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z6650,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,Z1833,(R u57 Z3033 57),(R (R Z5658 u38 38) u102 102)⟩,⟨⟨(R u20 Z974 20),(R Z6867 u116 116),(R u20 Z974 20),(R u20 Z974 20)⟩,(R u57 Z2089 57),Z3425,Z5964⟩⟩,⟨⟨⟨(R u7 Z306 7),Z6232,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1381,(R Z7591 u28 28),Z1381,Z1381⟩,(R Z2475 u64 64),Z3873⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z6484,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1712,Z7798,Z1712,Z1712⟩,(R u62 Z2790 62),Z5431⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z6712 u116 116),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,Z1862,(R u62 Z3191 62),Z5700⟩,⟨⟨Z1076,Z6894,Z1076,Z1076⟩,Z2173,Z3566,Z6006⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6060,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1129,(R Z7105 u116 116),Z1129,Z1129⟩,(R u76 Z2284 76),Z3641⟩,⟨⟨(R u71 Z364 71),Z6354,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u126 Z1546 126),(R Z7692 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2576,(R (R Z5002 u38 38) u102 102)⟩,⟨⟨Z629,(R Z6550 u28 28),Z629,Z629⟩,(R Z1787 u43 43),(R u57 Z2940 57),(R (R Z5474 u43 43) u107 107)⟩,⟨⟨(R u65 Z854 65),Z6814,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1992 7),Z3322,(R (R Z5745 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6114,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1171 71),Z7490,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2347,Z3715⟩,⟨⟨(R u65 Z428 65),(R Z6394 u116 116),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1604 u127 127),(R Z7742 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2637,Z5235⟩,⟨⟨(R u80 Z689 80),Z6600,(R u80 Z689 80),(R u80 Z689 80)⟩,Z1821,(R u121 Z2962 121),(R (R Z5608 u43 43) u107 107)⟩,⟨⟨(R u20 Z926 20),Z6849,(R u20 Z926 20),(R u20 Z926 20)⟩,Z2030,Z3380,(R (R Z5800 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z6192,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z7544 u116 116),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,(R u63 Z2404 63),Z3830⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z6442 u116 116),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u1 Z1663 1),(R Z7763 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2680,(R (R Z5266 u38 38) u102 102)⟩,⟨⟨(R u71 Z745 71),Z6664,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1837,(R (R Z3069 u107 107) u127 127),Z5667⟩,⟨⟨(R u20 Z982 20),(R Z6879 u116 116),(R u20 Z982 20),(R u20 Z982 20)⟩,(R u121 Z2117 121),Z3441,Z5978⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6248,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1389,(R (R Z7595 u28 28) u116 116),Z1389,Z1389⟩,(R u80 Z2487 80),Z3879⟩,⟨⟨(R u76 Z581 76),(R Z6496 u28 28),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1735 u38 38),(R Z7810 u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2825,Z5436⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R Z6729 u116 116),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,(R Z1869 u116 116),(R u126 Z3204 126),(R (R Z5711 u38 38) u102 102)⟩,⟨⟨Z1103,Z6898,Z1103,Z1103⟩,Z2185,Z3572,Z6014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6024 u116 116),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1114,(R Z6969 u116 116),Z1114,Z1114⟩,Z2253,Z3591⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6264,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u76 Z1426 76),Z7604,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R Z2501 u128 128),Z3886⟩,⟨⟨(R u76 Z587 76),Z6518,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1752,(R Z7830 u116 116),Z1752,Z1752⟩,(R (R Z2877 u117 117) u127 127),(R (R Z5454 u38 38) u102 102)⟩,⟨⟨(R u1 Z814 1),Z6775,(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z1919 u69 69) u102 102),(R u126 Z3209 126),(R (R (R (R Z5719 u38 38) u43 43) u102 102) u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6076,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1143 7),(R Z7217 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2289 u107 107),Z3651⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z6366,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u63 Z1560 63),Z7727,(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R Z2608 u116 116),(R (R Z5010 u38 38) u102 102)⟩,⟨⟨(R (R Z649 u69 69) u93 93),(R (R Z6562 u28 28) u116 116),(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,Z1794,(R u121 Z2951 121),Z5494⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z6835,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,(R u71 Z2007 71),Z3333,(R (R Z5759 u43 43) u107 107)⟩⟩,⟨⟨⟨Z87,(R Z6130 u28 28),Z87,Z87⟩,⟨(R u20 Z1193 20),Z7518,(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R u62 Z2360 62),Z3752⟩,⟨⟨(R u26 Z459 26),Z6408,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z7749 u28 28),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,(R Z2660 u116 116),Z5242⟩,⟨⟨(R u7 Z716 7),(R Z6622 u116 116),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1826,(R u126 (R u121 Z2997 121) 126),(R (R Z5623 u43 43) u107 107)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z6855,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R u120 Z2062 120),Z3388,Z5838⟩⟩,⟨⟨⟨Z287,Z6212,Z287,Z287⟩,⟨(R (R Z1363 u25 25) u28 28),Z7579,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,(R (R Z2450 u107 107) u127 127),Z3859⟩,⟨⟨(R u76 Z522 76),(R Z6454 u28 28),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u65 Z1694 65),Z7777,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2729 53),(R (R Z5279 u43 43) u107 107)⟩,⟨⟨(R u80 (R u76 Z785 76) 80),Z6680,(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,Z1848,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5678 u43 43) u107 107)⟩,⟨⟨(R (R u20 Z994 20) u28 28),Z6887,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,Z2136,Z3503,(R Z5990 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z6032,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1121,(R Z6997 u28 28),Z1121,Z1121⟩,(R (R Z2264 u12 12) u43 43),Z3616⟩,⟨⟨(R u7 Z338 7),Z6276,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z7628 u116 116),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u57 (R u53 Z2518 53) 57),Z4960⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z6532,(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R Z1759 u102 102),(R Z7852 u116 116),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u120 Z2920 120),(R (R Z5458 u38 38) u102 102)⟩,⟨⟨(R u65 Z840 65),(R Z6796 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z1923 u69 69) u117 117),(R u63 Z3231 63),(R (R Z5726 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6084,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1149 7),(R (R Z7255 u28 28) u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2306,Z3665⟩,⟨⟨(R u1 Z392 1),Z6376,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u63 Z1571 63),(R Z7735 u28 28),(R u63 Z1571 63),(R u63 Z1571 63)⟩,Z2613,(R (R Z5027 u43 43) u107 107)⟩,⟨⟨Z657,Z6576,Z657,Z657⟩,(R Z1814 u67 67),(R u121 Z2955 121),(R (R Z5598 u38 38) u102 102)⟩,⟨⟨Z897,(R Z6841 u28 28),Z897,Z897⟩,(R u71 Z2016 71),Z3352,Z5774⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6148,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u120 Z1223 120),(R Z7524 u28 28),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u126 Z2380 126),Z3763⟩,⟨⟨Z473,Z6418,Z473,Z473⟩,⟨(R u80 Z1638 80),(R Z7753 u28 28),(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R Z2664 u116 116),Z5253⟩,⟨⟨(R u7 Z723 7),Z6638,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1830,(R u57 Z3022 57),(R (R (R (R Z5654 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨(R Z969 u67 67),(R Z6861 u116 116),(R Z969 u67 67),(R Z969 u67 67)⟩,(R u120 Z2076 120),Z3415,Z5958⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z6224,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1373,(R Z7588 u28 28),Z1373,Z1373⟩,Z2454,Z3864⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z6472,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u65 Z1701 65),(R Z7792 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2772,Z5296⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z6694 u116 116),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,Z1855,(R Z3120 u128 128),Z5688⟩,⟨⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R Z6891 u28 28),(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,(R Z2159 u58 58),Z3550,Z6000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6052,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1126,(R Z7093 u116 116),Z1126,Z1126⟩,(R u76 Z2281 76),Z3633⟩,⟨⟨(R u71 Z361 71),Z6292,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R Z7643 u28 28),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,(R u121 Z2547 121),Z4995⟩,⟨⟨(R u29 Z609 29),(R Z6542 u28 28),(R u29 Z609 29),(R u29 Z609 29)⟩,(R Z1763 u102 102),(R (R u120 (R Z2929 u116 116) 120) u128 128),Z5467⟩,⟨⟨(R u65 Z849 65),(R Z6808 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1986 7),Z3318,(R (R Z5736 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6098,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1165 71),(R Z7355 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2342,Z3696⟩,⟨⟨(R u65 Z421 65),Z6386,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z7739 u28 28) u116 116),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,Z2632,Z5210⟩,⟨⟨(R u80 Z681 80),Z6592,(R u80 Z681 80),(R u80 Z681 80)⟩,Z1818,(R u121 Z2959 121),(R (R Z5602 u38 38) u102 102)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6845 u28 28),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u71 Z2022 71),Z3372,(R (R Z5794 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z6178,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u121 Z1276 121),(R (R Z7529 u28 28) u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u126 Z2393 126),Z3787⟩,⟨⟨(R Z491 u90 90),Z6432,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u80 Z1649 80),(R Z7759 u28 28),(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u20 Z2670 20),(R (R Z5260 u38 38) u102 102)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z6652,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,Z1834,(R u121 Z3046 121),(R (R Z5661 u38 38) u102 102)⟩,⟨⟨(R u20 Z976 20),Z6874,(R u20 Z976 20),(R u20 Z976 20)⟩,(R u57 Z2091 57),Z3427,Z5968⟩⟩,⟨⟨⟨(R u7 Z315 7),Z6238,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1384,(R Z7592 u28 28),Z1384,Z1384⟩,(R (R Z2477 u16 16) u64 64),Z3874⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z6488 u116 116),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1726,Z7799,Z1726,Z1726⟩,(R u126 (R u120 Z2809 120) 126),(R (R Z5432 u38 38) u102 102)⟩,⟨⟨(R u80 Z798 80),Z6713,(R u80 Z798 80),(R u80 Z798 80)⟩,(R Z1865 u116 116),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R (R (R Z5708 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨Z1077,Z6895,Z1077,Z1077⟩,Z2177,Z3568,Z6008⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6062 u28 28),Z35,Z35⟩,⟨(R u7 Z1132 7),(R Z7126 u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2285,Z3642⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z6356,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z7695 u28 28) u116 116),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,(R Z2582 u58 58),(R (R (R (R Z5003 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨Z632,(R Z6552 u28 28),Z632,Z632⟩,Z1788,(R u57 Z2945 57),(R (R Z5475 u43 43) u107 107)⟩,⟨⟨(R u65 Z856 65),(R Z6816 u116 116),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1993 7),Z3323,(R (R Z5753 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6118,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1172 71),(R Z7491 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2348,Z3725⟩,⟨⟨(R u65 Z430 65),(R Z6396 u116 116),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z7743 u28 28),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,Z2652,(R (R Z5236 u38 38) u102 102)⟩,⟨⟨(R u80 Z692 80),Z6602,(R u80 Z692 80),(R u80 Z692 80)⟩,Z1822,(R u121 Z2963 121),Z5610⟩,⟨⟨Z943,Z6851,Z943,Z943⟩,(R Z2052 u38 38),Z3382,(R (R Z5802 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z6194 u28 28),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z7550 u116 116),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,(R Z2423 u43 43),Z3833⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z6444 u116 116),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R u1 Z1666 1),(R (R Z7764 u28 28) u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u20 Z2681 20),(R (R Z5268 u43 43) u107 107)⟩,⟨⟨(R u71 Z746 71),(R Z6668 u116 116),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1838,Z3071,Z5670⟩,⟨⟨(R u20 Z983 20),Z6880,(R u20 Z983 20),(R u20 Z983 20)⟩,(R u121 Z2119 121),Z3443,Z5980⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6252,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1390,(R Z7596 u28 28),Z1390,Z1390⟩,(R u80 Z2489 80),Z3880⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z6500,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1736,(R Z7813 u116 116),Z1736,Z1736⟩,(R u63 (R u53 Z2836 53) 63),Z5437⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z6735,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,(R Z1870 u116 116),(R u126 Z3205 126),(R (R Z5712 u38 38) u102 102)⟩,⟨⟨Z1104,(R Z6899 u116 116),Z1104,Z1104⟩,Z2186,Z3574,Z6016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6026,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1116,(R Z6990 u116 116),Z1116,Z1116⟩,Z2254,Z3613⟩,⟨⟨Z334,Z6268,Z334,Z334⟩,⟨Z1427,(R Z7610 u116 116),Z1427,Z1427⟩,Z2507,(R (R Z4926 u38 38) u102 102)⟩,⟨⟨(R u76 Z588 76),Z6524,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1753,Z7831,Z1753,Z1753⟩,(R u120 Z2907 120),(R (R (R (R Z5455 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨(R u1 Z817 1),(R Z6777 u116 116),(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R (R Z1920 u69 69) u102 102) u117 117),(R (R u126 Z3210 126) u128 128),(R (R (R (R Z5720 u38 38) u43 43) u102 102) u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6078,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1145 7),(R Z7249 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2295,Z3658⟩,⟨⟨(R u71 Z370 71),Z6368,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u29 Z1564 29),Z7729,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R Z2610 u116 116),(R (R Z5021 u43 43) u107 107)⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R (R Z6564 u28 28) u116 116),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,Z1797,(R u121 Z2952 121),Z5588⟩,⟨⟨(R u20 Z877 20),(R Z6837 u116 116),(R u20 Z877 20),(R u20 Z877 20)⟩,(R u71 Z2010 71),Z3339,Z5763⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6134,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1206 u56 56),(R Z7520 u116 116),(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u62 Z2364 62),Z3759⟩,⟨⟨(R Z462 u12 12),(R Z6410 u28 28),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z7750 u28 28),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,(R Z2661 u116 116),Z5245⟩,⟨⟨(R u7 Z719 7),Z6632,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1827,Z3018,Z5627⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6856,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u120 Z2064 120),Z3390,Z5855⟩⟩,⟨⟨⟨Z290,Z6214,Z290,Z290⟩,⟨(R (R Z1365 u25 25) u28 28),Z7581,(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,(R Z2451 u127 127),Z3860⟩,⟨⟨(R u76 Z525 76),(R Z6456 u28 28),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u65 Z1695 65),(R Z7780 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u53 Z2731 53),(R (R Z5283 u43 43) u107 107)⟩,⟨⟨(R u80 Z787 80),(R Z6682 u116 116),(R u80 Z787 80),(R u80 Z787 80)⟩,Z1849,(R (R (R Z3097 u28 28) u58 58) u64 64),Z5680⟩,⟨⟨Z1023,Z6888,Z1023,Z1023⟩,Z2145,Z3505,(R Z5992 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6040,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1123,(R (R Z6999 u28 28) u116 116),Z1123,Z1123⟩,(R (R Z2266 u12 12) u43 43),Z3619⟩,⟨⟨(R u7 Z340 7),Z6278,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u29 Z1461 29),(R Z7630 u116 116),(R u29 Z1461 29),(R u29 Z1461 29)⟩,(R u121 Z2535 121),Z4989⟩,⟨⟨(R u76 Z592 76),(R Z6534 u28 28),(R u76 Z592 76),(R u76 Z592 76)⟩,(R Z1760 u102 102),(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R Z5459 u38 38) u102 102)⟩,⟨⟨(R u65 Z843 65),Z6802,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1977,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5730 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6086,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1158 71),(R Z7322 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2310,Z3689⟩,⟨⟨(R u1 Z398 1),Z6378,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1584,(R Z7736 u28 28),Z1584,Z1584⟩,Z2619,Z5034⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z6580,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,(R (R Z1815 u67 67) u107 107),(R u121 Z2956 121),(R (R (R (R Z5599 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨Z909,(R Z6842 u28 28),Z909,Z909⟩,(R u71 Z2018 71),Z3353,Z5777⟩⟩,⟨⟨⟨Z141,Z6150,Z141,Z141⟩,⟨(R u120 Z1224 120),(R Z7526 u28 28),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R u126 Z2384 126),Z3778⟩,⟨⟨(R u76 Z479 76),Z6422,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u80 Z1640 80),(R Z7754 u28 28),(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2665,Z5256⟩,⟨⟨(R u7 Z725 7),Z6644,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1831,(R u63 (R u57 Z3029 57) 63),(R (R Z5656 u38 38) u102 102)⟩,⟨⟨(R u20 Z971 20),Z6864,(R u20 Z971 20),(R u20 Z971 20)⟩,(R Z2078 u102 102),Z3422,Z5960⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R Z6226 u116 116),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1375,(R Z7589 u28 28),Z1375,Z1375⟩,Z2455,Z3866⟩,⟨⟨(R u76 Z574 76),Z6476,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u65 Z1704 65),(R Z7794 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u62 (R u53 Z2777 53) 62),Z5301⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z6704 u116 116),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,Z1857,(R (R Z3123 u116 116) u128 128),Z5693⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z6892,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,(R Z2161 u58 58),Z3563,Z6002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6054,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1127,Z7096,Z1127,Z1127⟩,Z2282,Z3635⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z6350,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u126 Z1541 126),(R Z7649 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u121 Z2548 121),Z4996⟩,⟨⟨(R Z621 u5 5),(R Z6544 u28 28),(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1764 u102 102),(R (R u120 (R Z2930 u116 116) 120) u128 128),Z5468⟩,⟨⟨(R u65 Z851 65),Z6809,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u7 Z1987 7),Z3319,(R (R Z5738 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6100,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1167 71),(R (R Z7360 u28 28) u116 116),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2344,Z3708⟩,⟨⟨(R u65 Z422 65),Z6390,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z7740 u28 28),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,Z2634,(R (R Z5211 u38 38) u102 102)⟩,⟨⟨(R u80 Z682 80),(R Z6594 u116 116),(R u80 Z682 80),(R u80 Z682 80)⟩,Z1819,(R u121 Z2960 121),(R (R Z5603 u38 38) u102 102)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z6846 u28 28) u116 116),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u71 Z2023 71),Z3373,(R (R Z5796 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z6184,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u121 Z1277 121),(R Z7530 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2396 u102 102),Z3792⟩,⟨⟨Z493,Z6434,Z493,Z493⟩,⟨(R Z1654 u128 128),(R (R Z7761 u28 28) u116 116),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u20 Z2675 20),(R (R Z5261 u38 38) u102 102)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z6656,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,Z1835,(R u121 Z3048 121),(R (R Z5663 u43 43) u107 107)⟩,⟨⟨(R u20 Z977 20),(R Z6876 u116 116),(R u20 Z977 20),(R u20 Z977 20)⟩,(R u57 Z2093 57),Z3428,Z5974⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z6240,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1387,(R Z7593 u28 28),Z1387,Z1387⟩,(R (R Z2480 u16 16) u64 64),Z3875⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z6492,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1732,(R Z7801 u116 116),Z1732,Z1732⟩,(R u126 (R u120 Z2813 120) 126),Z5433⟩,⟨⟨(R u80 Z799 80),Z6718,(R u80 Z799 80),(R u80 Z799 80)⟩,(R Z1867 u116 116),(R u126 Z3197 126),(R (R Z5709 u38 38) u102 102)⟩,⟨⟨Z1079,Z6896,Z1079,Z1079⟩,Z2180,Z3569,Z6010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6064 u28 28),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1137 7),(R Z7128 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u76 Z2286 76),Z3644⟩,⟨⟨(R u71 Z366 71),Z6360,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1553,Z7701,Z1553,Z1553⟩,(R Z2584 u58 58),(R (R Z5005 u38 38) u102 102)⟩,⟨⟨Z638,(R Z6554 u28 28),Z638,Z638⟩,(R Z1789 u43 43),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R Z5479 u43 43) u107 107)⟩,⟨⟨Z864,(R Z6829 u28 28),Z864,Z864⟩,(R u7 Z1995 7),Z3324,(R (R Z5754 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6120,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1174 71),Z7497,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u62 Z2351 62),Z3729⟩,⟨⟨(R u65 Z431 65),Z6398,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1606,(R Z7745 u28 28),Z1606,Z1606⟩,Z2655,Z5239⟩,⟨⟨(R u80 Z693 80),Z6610,(R u80 Z693 80),(R u80 Z693 80)⟩,Z1823,(R u121 Z2964 121),Z5615⟩,⟨⟨Z954,Z6852,Z954,Z954⟩,(R (R Z2053 u38 38) u56 56),Z3384,(R (R Z5805 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),(R Z6196 u28 28),(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z7562 u116 116),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,Z2429,Z3835⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z6446,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u1 Z1672 1),(R (R Z7766 u28 28) u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u20 Z2682 20),Z5269⟩,⟨⟨(R u71 Z748 71),Z6672,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1843,Z3079,(R (R Z5672 u43 43) u107 107)⟩,⟨⟨(R u20 Z986 20),(R Z6883 u116 116),(R u20 Z986 20),(R u20 Z986 20)⟩,(R u121 Z2126 121),Z3454,Z5982⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z6254 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1391,Z7598,Z1391,Z1391⟩,(R u80 Z2493 80),Z3881⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z6508,(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1740,Z7823,Z1740,Z1740⟩,(R u63 Z2842 63),Z5438⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z6737,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,Z1871,(R u126 Z3206 126),(R (R Z5715 u38 38) u102 102)⟩,⟨⟨Z1105,Z6900,Z1105,Z1105⟩,Z2187,Z3575,Z6018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6028,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1118,(R Z6992 u28 28),Z1118,Z1118⟩,Z2256,Z3614⟩,⟨⟨(R u7 Z335 7),Z6272,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u76 Z1430 76),Z7615,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u57 Z2509 57),Z4953⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R Z6526 u116 116),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1754,Z7837,Z1754,Z1754⟩,(R u120 Z2908 120),(R (R Z5456 u38 38) u102 102)⟩,⟨⟨(R u1 Z823 1),Z6793,(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R (R Z1921 u69 69) u102 102) u117 117),(R u63 Z3229 63),(R (R (R (R Z5723 u38 38) u43 43) u102 102) u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6080,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1146 7),(R Z7251 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2297,Z3661⟩,⟨⟨Z387,Z6370,Z387,Z387⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z7733 u28 28),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,Z2611,(R (R Z5022 u43 43) u107 107)⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R Z6568 u28 28),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,Z1803,(R u121 Z2953 121),Z5591⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z6839 u28 28),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,(R u71 Z2012 71),Z3341,Z5766⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6136,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u120 Z1212 120),(R Z7522 u28 28),(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u62 Z2367 62),Z3760⟩,⟨⟨(R u76 Z467 76),(R Z6412 u28 28),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u80 Z1635 80),(R Z7751 u28 28),(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R Z2662 u116 116),(R (R Z5247 u38 38) u102 102)⟩,⟨⟨(R u7 Z720 7),Z6634,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1828,(R u63 (R u57 Z3019 57) 63),Z5633⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6858,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u120 Z2073 120),Z3412,Z5954⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6216,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1369,Z7584,Z1369,Z1369⟩,(R (R Z2452 u107 107) u127 127),Z3861⟩,⟨⟨Z531,Z6460,Z531,Z531⟩,⟨(R u65 Z1698 65),Z7781,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2735 53),Z5287⟩,⟨⟨(R u80 Z788 80),(R Z6684 u116 116),(R u80 Z788 80),(R u80 Z788 80)⟩,Z1851,(R (R Z3118 u116 116) u128 128),Z5682⟩,⟨⟨(R u53 (R u29 Z1032 29) 53),Z6889,(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,Z2151,Z3509,Z5996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6046,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1124,(R Z7020 u116 116),Z1124,Z1124⟩,(R (R Z2267 u12 12) u43 43),Z3620⟩,⟨⟨(R u7 Z341 7),Z6284,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z7631,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,(R u121 Z2541 121),(R (R Z4991 u38 38) u102 102)⟩,⟨⟨(R u76 Z596 76),(R Z6536 u28 28),(R u76 Z596 76),(R u76 Z596 76)⟩,(R Z1761 u102 102),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R Z5464 u43 43) u107 107)⟩,⟨⟨(R u65 Z845 65),(R Z6804 u116 116),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1981 7),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5732 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6090,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1161 71),(R Z7353 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2313,Z3690⟩,⟨⟨(R u65 Z415 65),Z6380,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1585,(R Z7737 u28 28),Z1585,Z1585⟩,Z2620,Z5042⟩,⟨⟨(R u80 Z679 80),Z6584,(R u80 Z679 80),(R u80 Z679 80)⟩,(R (R Z1816 u67 67) u107 107),(R u121 Z2957 121),(R (R Z5600 u38 38) u102 102)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6843 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u71 Z2019 71),Z3355,(R (R Z5790 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z6162 u116 116),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u120 Z1228 120),(R Z7527 u28 28),(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R u126 Z2386 126),Z3780⟩,⟨⟨(R u76 Z481 76),Z6424,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u80 Z1644 80),(R Z7756 u28 28),(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z2668,(R (R Z5258 u38 38) u102 102)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z6646 u116 116),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,Z1832,(R u63 (R u57 Z3031 57) 63),(R (R Z5657 u38 38) u102 102)⟩,⟨⟨(R u20 Z973 20),Z6865,(R u20 Z973 20),(R u20 Z973 20)⟩,Z2083,Z3424,Z5962⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z6228 u116 116),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1376,(R Z7590 u28 28),Z1376,Z1376⟩,Z2459,Z3868⟩,⟨⟨(R u76 Z575 76),Z6478,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1706,(R Z7796 u116 116),Z1706,Z1706⟩,(R u62 (R u53 Z2781 53) 62),Z5305⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z6708,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,Z1859,(R u126 (R u121 Z3156 121) 126),Z5696⟩,⟨⟨(R (R (R Z1075 u69 69) u93 93) u117 117),Z6893,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,(R Z2162 u58 58),Z3564,Z6004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6056,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1128,(R Z7097 u28 28),Z1128,Z1128⟩,(R u76 Z2283 76),Z3637⟩,⟨⟨(R u71 Z363 71),Z6352,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u126 Z1542 126),(R Z7688 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2560,Z5000⟩,⟨⟨Z626,(R Z6548 u28 28),Z626,Z626⟩,Z1765,(R u57 Z2939 57),(R (R Z5473 u43 43) u107 107)⟩,⟨⟨(R u65 Z853 65),Z6811,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u7 Z1990 7),Z3321,(R (R Z5741 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6106,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1169 71),(R Z7393 u116 116),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2346,Z3713⟩,⟨⟨(R u65 Z424 65),Z6392,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z7741 u28 28),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,Z2635,Z5216⟩,⟨⟨Z683,(R Z6596 u116 116),Z683,Z683⟩,Z1820,(R u121 Z2961 121),(R (R Z5606 u38 38) u102 102)⟩,⟨⟨Z917,(R Z6847 u28 28),Z917,Z917⟩,Z2024,Z3375,(R (R Z5797 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z6188,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z7537 u116 116),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,Z2401,Z3823⟩,⟨⟨(R Z514 u12 12),Z6440,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1659,(R Z7762 u28 28),Z1659,Z1659⟩,(R u20 Z2676 20),(R (R Z5262 u38 38) u102 102)⟩,⟨⟨(R u71 Z742 71),Z6658,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1836,(R u121 Z3059 121),Z5666⟩,⟨⟨(R u20 Z980 20),Z6878,(R u20 Z980 20),(R u20 Z980 20)⟩,(R u121 Z2115 121),Z3430,Z5976⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6244,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1388,(R Z7594 u28 28),Z1388,Z1388⟩,Z2485,Z3876⟩,⟨⟨(R u76 Z580 76),(R Z6494 u28 28),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1734 u38 38),Z7808,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u126 Z2816 126),Z5435⟩,⟨⟨(R u80 Z800 80),Z6720,(R u80 Z800 80),(R u80 Z800 80)⟩,(R Z1868 u116 116),(R u126 Z3199 126),(R (R Z5710 u38 38) u102 102)⟩,⟨⟨Z1088,Z6897,Z1088,Z1088⟩,Z2183,Z3570,Z6012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6068,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1139 7),(R (R Z7135 u28 28) u116 116),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u76 Z2287 76),Z3645⟩,⟨⟨(R u71 Z367 71),(R Z6362 u28 28),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u29 Z1554 29),(R Z7703 u116 116),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2605,(R (R Z5006 u38 38) u102 102)⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R Z6558 u28 28),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,(R Z1790 u43 43),(R u121 Z2949 121),Z5483⟩,⟨⟨(R u26 (R u20 Z866 20) 26),Z6830,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,(R u7 Z1996 7),Z3326,(R (R Z5755 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6122,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1175 71),(R Z7499 u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u62 Z2354 62),Z3732⟩,⟨⟨Z436,Z6400,Z436,Z436⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z7746 u28 28) u116 116),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2657,Z5240⟩,⟨⟨Z703,Z6614,Z703,Z703⟩,Z1824,(R u126 (R u121 Z2992 121) 126),(R (R Z5618 u43 43) u107 107)⟩,⟨⟨Z958,Z6853,Z958,Z958⟩,(R (R Z2054 u38 38) u56 56),Z3385,(R (R Z5809 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),Z6200,(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨Z1341,(R Z7568 u28 28),Z1341,Z1341⟩,(R (R Z2448 u107 107) u127 127),Z3854⟩,⟨⟨(R Z519 u43 43),Z6448,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u65 Z1689 65),(R Z7767 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u20 Z2686 20),(R (R Z5277 u43 43) u107 107)⟩,⟨⟨(R u71 Z749 71),Z6674,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1845,(R (R Z3092 u58 58) u64 64),(R (R Z5673 u43 43) u107 107)⟩,⟨⟨(R u20 Z989 20),Z6884,(R u20 Z989 20),(R u20 Z989 20)⟩,(R u121 Z2128 121),Z3477,Z5984⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z6256 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1392,Z7602,Z1392,Z1392⟩,(R u80 Z2495 80),Z3882⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z6512,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1741,(R Z7825 u116 116),Z1741,Z1741⟩,(R u120 Z2857 120),Z5441⟩,⟨⟨(R u80 Z808 80),(R Z6746 u116 116),(R u80 Z808 80),(R u80 Z808 80)⟩,(R u53 Z1888 53),(R u126 Z3207 126),(R (R (R (R Z5717 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨Z1108,Z6960,Z1108,Z1108⟩,Z2188,Z3579,Z6020⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22960 ok22960)
