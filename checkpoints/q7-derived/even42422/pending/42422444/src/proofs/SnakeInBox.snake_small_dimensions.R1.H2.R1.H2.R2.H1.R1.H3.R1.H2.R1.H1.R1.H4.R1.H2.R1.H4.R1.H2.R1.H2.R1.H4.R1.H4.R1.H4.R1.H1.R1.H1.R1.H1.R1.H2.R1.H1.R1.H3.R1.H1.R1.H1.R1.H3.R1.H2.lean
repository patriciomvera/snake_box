import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s26393 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 112159514787898) (lf 155653) (lf 155653)) (node (lf 1035927981061849222) (lf 981884780365168694) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854107422429315212) (lf 138000118366250) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1007723)) (node (node (lf 1663115) (lf 1144000075715018776) (lf 1663115) (lf 1663115)) (node (lf 35737416605737) (lf 954868682172563520) (lf 35737416605737) (lf 35737416605737)) (node (lf 135254830104726) (lf 792724797103849480) (lf 135254830104726) (lf 135254830104726)) (lf 3244303)) (node (node (lf 1220629) (lf 9371765730346996776988) (lf 1220629) (lf 1220629)) (node (lf 105565801250972) (lf 15301804132) (lf 105565801250972) (lf 105565801250972)) (node (lf 15101321425) (lf 7453367392674450538516) (lf 15101321425) (lf 15101321425)) (lf 3260743)) (node (node (lf 4228112407) (lf 94566053478444) (lf 4228112407) (lf 4228112407)) (node (lf 125908377247941) (lf 1130496974890811412) (lf 125908377247941) (lf 125908377247941)) (lf 7315742821) (lf 100064618266648))) (node (node (node (lf 1138823) (lf 1035937874518523976) (lf 1138823) (lf 1138823)) (node (lf 90067113590792198824411146) (lf 119858981978166) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 16443179078) (lf 14966972619) (lf 14966972619)) (lf 2007261)) (node (node (lf 7527046286980976582794) (lf 100062672109592) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3959857203) (lf 981894677983346760) (lf 3959857203) (lf 3959857203)) (node (lf 9224371956933029675162) (lf 909834881834975240) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3277083)) (node (node (lf 30238650343447) (lf 954848890023739420) (lf 30238650343447) (lf 30238650343447)) (node (lf 140200551833759) (lf 138002668888144) (lf 140200551833759) (lf 140200551833759)) (node (lf 15504007331) (lf 7674728322658879438870) (lf 15504007331) (lf 15504007331)) (lf 3391835)) (node (node (lf 15100780689) (lf 126455380754476) (lf 15100780689) (lf 15100780689)) (node (lf 4899528713) (lf 137998776188950) (lf 4899528713) (lf 4899528713)) (lf 16040902862) (lf 954848892238331932))) (node (node (node (lf 2483134469) (lf 14228217940) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292645) (lf 12885426234) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008921229322191048) (lf 1130534361507938372) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 9445881521099734106302)) (node (node (lf 1695883) (lf 13690830872) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503578646) (lf 981896877006602316) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832853197) (lf 7674512144379207122956) (lf 14832853197) (lf 14832853197)) (lf 3244337)) (node (node (lf 50031738707987) (lf 94566053412904) (lf 50031738707987) (lf 50031738707987)) (node (lf 17248559295) (lf 16443179016) (lf 17248559295) (lf 17248559295)) (node (lf 56631493189671) (lf 882806693175001126) (lf 56631493189671) (lf 56631493189671)) (lf 3309935)) (node (node (lf 12013838499) (lf 7114014772) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385788735498) (lf 1130517866014703642) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2056439) (lf 9329115176))) (node (node (node (lf 22541666230281) (lf 126452897874022) (lf 22541666230281) (lf 22541666230281)) (node (lf 8707709976289488486540) (lf 14630469690) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1744981) (lf 738671705165299720) (lf 1744981) (lf 1744981)) (lf 3416479)) (node (node (lf 1712273) (lf 983064) (lf 1712273) (lf 1712273)) (node (lf 9076653869361651826838) (lf 14228062292) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202833862875) (lf 6125057704176870785044) (lf 140202833862875) (lf 140202833862875)) (lf 3522875)) (node (node (lf 1279072873654419468) (lf 1035947767908483112) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 15235326147) (lf 1130494775330652172) (lf 15235326147) (lf 15235326147)) (node (lf 8121000009) (lf 1071971072872398928) (lf 8121000009) (lf 8121000009)) (lf 3441021)) (node (node (lf 94569074278532) (lf 1144030862041055284) (lf 94569074278532) (lf 94569074278532)) (node (lf 59928820162629) (lf 1103478676869480486) (lf 59928820162629) (lf 59928820162629)) (lf 2007253) (lf 9060679732)))) (node (node (node (node (lf 155659) (lf 119856096297018) (lf 155659) (lf 155659)) (node (lf 22542605918217) (lf 7527136373262611120182) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465223) (lf 1130534359763107882) (lf 5436465223) (lf 5436465223)) (lf 2056411)) (node (node (lf 81000833945388945089052676) (lf 11543085080) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91880723694654925561987088) (lf 9371927879724791709760) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15034122440) (lf 936839987327189000) (lf 15034122440) (lf 15034122440)) (lf 3195157)) (node (node (lf 46731190542357) (lf 10469457948) (lf 46731190542357) (lf 46731190542357)) (node (lf 69823350956091) (lf 983146) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305041) (lf 7674755343157132083220) (lf 15101305041) (lf 15101305041)) (lf 3244363)) (node (node (lf 1302679) (lf 918828887084318764) (lf 1302679) (lf 1302679)) (node (lf 8412670170696942895236) (lf 1130507970007253012) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7315497005) (lf 119855827861528))) (node (node (node (lf 1204363) (lf 954875280248963148) (lf 1204363) (lf 1204363)) (node (lf 11544125578) (lf 1026920777712959542) (lf 11544125578) (lf 11544125578)) (node (lf 1712209) (lf 138002669437008) (lf 1712209) (lf 1712209)) (lf 1810621)) (node (node (lf 253963) (lf 119852807700504) (lf 253963) (lf 253963)) (node (lf 12282388627) (lf 1026930674257133640) (lf 12282388627) (lf 12282388627)) (node (lf 6510321755) (lf 936859778536783880) (lf 6510321755) (lf 6510321755)) (lf 3490077)) (node (node (lf 12282159251) (lf 119857237147676) (lf 12282159251) (lf 12282159251)) (node (lf 1144019871287656606) (lf 137998104625160) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 130307497435301) (lf 828755800259641370) (lf 130307497435301) (lf 130307497435301)) (lf 3277151)) (node (node (lf 123155906789520) (lf 100059450884148) (lf 123155906789520) (lf 123155906789520)) (node (lf 5436416009) (lf 1130534358420930582) (lf 5436416009) (lf 5436416009)) (lf 1007735) (lf 94560953106439))) (node (node (node (lf 11074117765) (lf 1008926172627337306) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 13422362682) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229322158224) (lf 138004682096710) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 17249067233)) (node (node (lf 927828394321723526) (lf 14227767320) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 105015777091735) (lf 13691191372) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101304989) (lf 7453160222693544607756) (lf 15101304989) (lf 15101304989)) (lf 3424565)) (node (node (lf 85232590957989897410068490) (lf 139646432870440) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526449) (lf 16844898312) (lf 12953526449) (lf 12953526449)) (node (lf 135255904018658) (lf 999900283486847014) (lf 135255904018658) (lf 135255904018658)) (lf 3252619)) (node (node (lf 15235080355) (lf 981890277923356724) (lf 15235080355) (lf 15235080355)) (node (lf 927853687049044106) (lf 1130496975964553252) (lf 927853687049044106) (lf 927853687049044106)) (lf 2056419) (lf 11543863340))) (node (node (node (lf 79790579942186610048679940) (lf 139647037456490) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288719399) (lf 126450951569466) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726246480931749908) (lf 101165002031112) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3178761)) (node (node (lf 1812111379) (lf 85765799706652) (lf 1812111379) (lf 1812111379)) (node (lf 1515702) (lf 1035947768177016922) (lf 1515702) (lf 1515702)) (node (lf 17114587355) (lf 6494001592850987663380) (lf 17114587355) (lf 17114587355)) (lf 3350935)) (node (node (lf 86322065875085) (lf 15033172008) (lf 86322065875085) (lf 86322065875085)) (node (lf 46734412161093) (lf 138001058463756) (lf 46734412161093) (lf 46734412161093)) (lf 1621351947657871400) (lf 3359103)) (node (node (lf 125355869642884) (lf 125351439925300) (lf 125355869642884) (lf 125355869642884)) (node (lf 130305886871749) (lf 1130507971215212582) (lf 130305886871749) (lf 130305886871749)) (lf 8121147447) (lf 954863185621057590)))) (node (node (node (node (lf 548883) (lf 1138746) (lf 548883) (lf 548883)) (node (lf 2751782921) (lf 105565330604086) (lf 2751782921) (lf 2751782921)) (node (lf 6375989323) (lf 138000521019440) (lf 6375989323) (lf 6375989323)) (lf 2056429)) (node (node (lf 112711552868493) (lf 109955995041816) (lf 112711552868493) (lf 112711552868493)) (node (lf 11215908654132547092496) (lf 1144019866924957760) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 52232909905947) (lf 1071953475719790600) (lf 52232909905947) (lf 52232909905947)) (lf 3277079)) (node (node (lf 83417800140907063963435012) (lf 8043645193033766928412) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 69823216705591) (lf 16845283336) (lf 69823216705591) (lf 69823216705591)) (node (lf 2105569) (lf 7010510428015306260502) (lf 2105569) (lf 2105569)) (lf 3244369)) (node (node (lf 12819095707) (lf 105564659515436) (lf 12819095707) (lf 12819095707)) (node (lf 12027736546106405347334) (lf 1130534358286712852) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 1957999) (lf 1138712))) (node (node (node (lf 1597587) (lf 112159515033676) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 12214681654) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553310987325458780586000) (lf 138001460543550) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 69826975096895)) (node (node (lf 647199) (lf 139646432919576) (lf 647199) (lf 647199)) (node (lf 11363716796102272647188) (lf 13422755912) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510321749) (lf 6124985642184786214924) (lf 6510321749) (lf 6510321749)) (lf 3260711)) (node (node (lf 153933305790484) (lf 10469851164) (lf 153933305790484) (lf 153933305790484)) (node (lf 21475369022) (lf 137999044263944) (lf 21475369022) (lf 21475369022)) (node (lf 9003074083391570215076) (lf 7674611236765148987428) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440993)) (node (node (lf 1335331) (lf 100062672109620) (lf 1335331) (lf 1335331)) (node (lf 50033081294923) (lf 1130496975293464602) (lf 50033081294923) (lf 50033081294923)) (lf 1007667) (lf 100059182333963))) (node (node (node (lf 13221798021) (lf 14630871130) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577765) (lf 13690830906) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698586323) (lf 1130525566220091472) (lf 14698586323) (lf 14698586323)) (lf 3162371)) (node (node (lf 5435957261) (lf 119854821228568) (lf 5435957261) (lf 5435957261)) (node (lf 100617327796375) (lf 981901275053113428) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 828755799320117260) (lf 1826911) (lf 1826911)) (lf 3359031)) (node (node (lf 8043492070650799079562) (lf 7114014760) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9445602264933595545776) (lf 138003608223752) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 135255904018598) (lf 855785096081817648) (lf 135255904018598) (lf 135255904018598)) (lf 3449251)) (node (node (lf 29139809902627) (lf 918844280247222324) (lf 29139809902627) (lf 29139809902627)) (node (lf 1679437) (lf 138001058660388) (lf 1679437) (lf 1679437)) (lf 1859763) (lf 9060171828))) (node (node (node (lf 79791760605869320014209030) (lf 85765396856856) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 4228243499) (lf 8053932090) (lf 4228243499) (lf 4228243499)) (node (lf 14832803989) (lf 999880487445102600) (lf 14832803989) (lf 14832803989)) (lf 3293449)) (node (node (lf 10134659219) (lf 10469408796) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 14630715482) (lf 34638576050203) (lf 34638576050203)) (node (lf 17114587295) (lf 828755799856988180) (lf 17114587295) (lf 17114587295)) (lf 3506497)) (node (node (lf 12684861581) (lf 15435874344) (lf 12684861581) (lf 12684861581)) (node (lf 125907571876035) (lf 936825696159399948) (lf 125907571876035) (lf 125907571876035)) (lf 61030076801067) (lf 9060024331)) (node (node (lf 88858040197222780681601030) (lf 868404) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912724033677) (lf 1130517866820010022) (lf 114912724033677) (lf 114912724033677)) (lf 2089207) (lf 1008906381418037302)))) (node (node (node (node (lf 1138821) (lf 139647305891898) (lf 1138821) (lf 1138821)) (node (lf 3288670217) (lf 9371864823832450269238) (lf 3288670217) (lf 3288670217)) (node (lf 7449862223) (lf 1130525564072607792) (lf 7449862223) (lf 7449862223)) (lf 2105581)) (node (node (lf 112711552966797) (lf 7113965592) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879678096) (lf 8265060189303468556360) (lf 11879678096) (lf 11879678096)) (node (lf 104576584825608357357961242) (lf 114361557975048) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3490073)) (node (node (lf 954848892909928580) (lf 7527172387765978988572) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 96114251527134608856825886) (lf 138000118751274) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15504023779) (lf 936849887629803542) (lf 15504023779) (lf 15504023779)) (lf 3424597)) (node (node (lf 12953313437) (lf 8486484153190006341676) (lf 12953313437) (lf 12953313437)) (node (lf 4899528773) (lf 1130500273559961622) (lf 4899528773) (lf 4899528773)) (lf 13503584176538181550126) (lf 85770967089180))) (node (node (node (lf 1409359877) (lf 981901276328181844) (lf 1409359877) (lf 1409359877)) (node (lf 59926403964941) (lf 1144014369366933558) (lf 59926403964941) (lf 59926403964941)) (node (lf 123709085573325) (lf 1130534361105285182) (lf 123709085573325) (lf 123709085573325)) (lf 14093884496544902398014)) (node (node (lf 1187975) (lf 105561169854488) (lf 1187975) (lf 1187975)) (node (lf 34638307581975) (lf 116561923440716) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241820701) (lf 7010429357724455305228) (lf 6241820701) (lf 6241820701)) (lf 3244331)) (node (node (lf 50029725442067) (lf 94561892663336) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691389105) (lf 137999849668616) (lf 106115691389105) (lf 106115691389105)) (node (lf 7449927719) (lf 936849888569327652) (lf 7449927719) (lf 7449927719)) (lf 3309929)) (node (node (lf 3422904355) (lf 105557411708980) (lf 3422904355) (lf 3422904355)) (node (lf 58829979607107) (lf 1130507970409906202) (lf 58829979607107) (lf 58829979607107)) (lf 2056437) (lf 126452897726504))) (node (node (node (lf 319495) (lf 15033491552) (lf 319495) (lf 319495)) (node (lf 130303739076749) (lf 116556286296122) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728707) (lf 882782497342062600) (lf 1728707) (lf 1728707)) (lf 3252619)) (node (node (lf 1187981) (lf 15435874328) (lf 1187981) (lf 1187981)) (node (lf 7010591510958326464662) (lf 125358553464916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825364451359) (lf 909828289194442764) (lf 69825364451359) (lf 69825364451359)) (lf 3391803)) (node (node (lf 1286173) (lf 13422362664) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 666609718919331852) (lf 5033746499) (lf 5033746499)) (node (lf 6913040425) (lf 936856486981271620) (lf 6913040425) (lf 6913040425)) (lf 3219847)) (node (node (lf 55528894308389) (lf 13690830900) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388921869) (lf 1130517866685792292) (lf 44535388921869) (lf 44535388921869)) (lf 958565) (lf 119856096297012))) (node (node (node (lf 614411) (lf 981870486713761816) (lf 614411) (lf 614411)) (node (lf 7449600047) (lf 139646433427514) (lf 7449600047) (lf 7449600047)) (node (lf 1728663) (lf 747687700647411720) (lf 1728663) (lf 1728663)) (lf 3244301)) (node (node (lf 10403111059) (lf 7084369465202851627036) (lf 10403111059) (lf 10403111059)) (node (lf 11585104749883086422042) (lf 126458870415456) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1585320401457348688) (lf 909828289731313684) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3342661)) (node (node (lf 1302559) (lf 983080) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 1130485979774369812) (lf 117111747322053) (lf 117111747322053)) (lf 109412288176133265261609002) (lf 9060024344)) (node (node (lf 88859811120685952352403462) (lf 139646433427508) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854109071898132676) (lf 134702523826218) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2023607) (lf 12214919222))))) (node (node (node (node (node (lf 286725) (lf 116557292929082) (lf 286725) (lf 286725)) (node (lf 126456052375686) (lf 100062672142390) (lf 126456052375686) (lf 126456052375686)) (node (lf 8707854109071898083468) (lf 1130514568553513002) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1007707)) (node (node (lf 1155085) (lf 119852807553048) (lf 1155085) (lf 1155085)) (node (lf 26941055115281) (lf 9371900858127027437632) (lf 26941055115281) (lf 26941055115281)) (node (lf 1843413) (lf 101166210138120) (lf 1843413) (lf 1843413)) (lf 3260687)) (node (node (lf 29138736029715) (lf 864776894657544220) (lf 29138736029715) (lf 29138736029715)) (node (lf 1564735) (lf 15435907174) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 7674728321559367811092) (lf 1843423) (lf 1843423)) (lf 3293511)) (node (node (lf 6375596055) (lf 7379517379178834346028) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311429) (lf 1130500273425743892) (lf 125907840311429) (lf 125907840311429)) (lf 7315742797) (lf 100064886702104))) (node (node (node (lf 1204359) (lf 13422878792) (lf 1204359) (lf 1204359)) (node (lf 90068884532267570048622602) (lf 9371927874227233570870) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040714443) (lf 16845832262) (lf 16040714443) (lf 16040714443)) (lf 2007229)) (node (node (lf 7527046286980775231620) (lf 12214255640) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3557187603) (lf 123158724870216) (lf 3557187603) (lf 3557187603)) (node (lf 9224371956933029609626) (lf 936856480001851400) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293467)) (node (node (lf 84022336846697872777953286) (lf 116558702215196) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105565935550622) (lf 138003608412254) (lf 105565935550622) (lf 105565935550622)) (node (lf 6778560549) (lf 936831191234428950) (lf 6778560549) (lf 6778560549)) (lf 3440987)) (node (node (lf 15101075613) (lf 11543593004) (lf 15101075613) (lf 15101075613)) (node (lf 5436416069) (lf 1130514567211335702) (lf 5436416069) (lf 5436416069)) (lf 17047609550) (lf 981870490002604060))) (node (node (node (lf 4630618117) (lf 116557293224020) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292621) (lf 105561169854522) (lf 97318390292621) (lf 97318390292621)) (node (lf 8265082710607389065360) (lf 138002265882694) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 9445881521099733975230)) (node (node (lf 1302663) (lf 112158239719448) (lf 1302663) (lf 1302663)) (node (lf 101717107957927) (lf 123158993305676) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853149) (lf 8191020978444014092300) (lf 14832853149) (lf 14832853149)) (lf 3309873)) (node (node (lf 85231410240267290920763402) (lf 1144008871808172072) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115557171377) (lf 16845832200) (lf 106115557171377) (lf 106115557171377)) (node (lf 65428391780423) (lf 101166210400294) (lf 65428391780423) (lf 65428391780423)) (lf 3482023)) (node (node (lf 15235063971) (lf 8053538868) (lf 15235063971) (lf 15235063971)) (node (lf 120410282221763) (lf 1130525562596212762) (lf 120410282221763) (lf 120410282221763)) (lf 2023651) (lf 954857688062918700))) (node (node (node (lf 40133852274697) (lf 1144040757645852683) (lf 40133852274697) (lf 40133852274697)) (node (lf 8707709974640019669132) (lf 119854821228602) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132995510293) (lf 747678904554258440) (lf 51132995510293) (lf 51132995510293)) (lf 3449251)) (node (node (lf 14027202705) (lf 139646433427480) (lf 14027202705) (lf 14027202705)) (node (lf 9076653868811560468630) (lf 139652204838996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114603743) (lf 6272631656766815633428) (lf 17114603743) (lf 17114603743)) (lf 3211583)) (node (node (lf 10537361557) (lf 119853881704488) (lf 10537361557) (lf 10537361557)) (node (lf 15235375299) (lf 1130496974353940492) (lf 15235375299) (lf 15235375299)) (node (lf 8120999977) (lf 936853181466984510) (lf 8120999977) (lf 8120999977)) (lf 3473789)) (node (node (lf 125355869642914) (lf 119854821228596) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388872717) (lf 1130500274633703462) (lf 44535388872717) (lf 44535388872717)) (lf 2023543) (lf 9329115188)))) (node (node (node (node (lf 286731) (lf 126452897726522) (lf 286731) (lf 286731)) (node (lf 2751782949) (lf 7822284278442500816950) (lf 2751782949) (lf 2751782949)) (node (lf 6376005711) (lf 138001058758704) (lf 6376005711) (lf 6376005711)) (lf 893021)) (node (node (lf 81000834017446539126980612) (lf 100059182432280) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11215841098488869093392) (lf 123158187999296) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1794139) (lf 1071947978161569800) (lf 1794139) (lf 1794139)) (lf 3162391)) (node (node (lf 29138736029701) (lf 85769960505372) (lf 29138736029701) (lf 29138736029701)) (node (lf 69823350956087) (lf 17046683754) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843421) (lf 828747003898052630) (lf 1843421) (lf 1843421)) (lf 3260747)) (node (node (lf 1564831) (lf 981879282807029804) (lf 1564831) (lf 1564831)) (node (lf 8412670172895966150788) (lf 137998641971220) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906676941) (lf 123154362794008))) (node (node (node (lf 1335435) (lf 954875280517398604) (lf 1335435) (lf 1335435)) (node (lf 94569476931722) (lf 125356540198966) (lf 94569476931722) (lf 94569476931722)) (node (lf 53331750412361) (lf 138003608961118) (lf 53331750412361) (lf 53331750412361)) (lf 9445858999802391134396)) (node (node (lf 385035) (lf 7114014744) (lf 385035) (lf 385035)) (node (lf 100067571941522) (lf 126457259802696) (lf 100067571941522) (lf 100067571941522)) (node (lf 6241869909) (lf 5534689831825006821388) (lf 6241869909) (lf 6241869909)) (lf 3162407)) (node (node (lf 12282224791) (lf 981870488727535644) (lf 12282224791) (lf 12282224791)) (node (lf 139650796011678) (lf 134700106678280) (lf 139650796011678) (lf 139650796011678)) (node (lf 1099008066820260036) (lf 6494001601647080685604) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3318163)) (node (node (lf 123158188507292) (lf 864791188308672564) (lf 123158188507292) (lf 123158188507292)) (node (lf 14027399365) (lf 1130493676758532122) (lf 14027399365) (lf 14027399365)) (lf 974947) (lf 94567328481320))) (node (node (node (lf 13221601413) (lf 1035947770123173978) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125925) (lf 109959216431162) (lf 130303739125925) (lf 130303739125925)) (node (lf 1008921229187940496) (lf 1130517869235929162) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 17249067201)) (node (node (lf 1187857) (lf 116556286296088) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 139651667968076) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832804045) (lf 7674521151578461880332) (lf 14832804045) (lf 14832804045)) (lf 3473717)) (node (node (lf 120407194837147) (lf 12214255656) (lf 120407194837147) (lf 120407194837147)) (node (lf 141300197695665) (lf 138002265882632) (lf 141300197695665) (lf 141300197695665)) (node (lf 1108016365720846502) (lf 1071957877524906022) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3375481)) (node (node (lf 12013887651) (lf 105560230330420) (lf 12013887651) (lf 12013887651)) (node (lf 981897982156300426) (lf 1103478676735262756) (lf 981897982156300426) (lf 981897982156300426)) (lf 2056403) (lf 94567329103916))) (node (node (node (lf 79791760533807327459983364) (lf 1138808) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228259887) (lf 15435874362) (lf 4228259887) (lf 4228259887)) (node (lf 12544308438262509764628) (lf 882786895388639240) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3211529)) (node (node (lf 1812127763) (lf 864776894657495068) (lf 1812127763) (lf 1812127763)) (node (lf 12886417590) (lf 126458467762266) (lf 12886417590) (lf 12886417590)) (node (lf 14967070879) (lf 828753600833699860) (lf 14967070879) (lf 14967070879)) (lf 3375425)) (node (node (lf 10537312397) (lf 1035953265466703912) (lf 10537312397) (lf 10537312397)) (node (lf 55531042086981) (lf 1130507969470382092) (lf 55531042086981) (lf 55531042086981)) (lf 1621361843396739112) (lf 3383707)) (node (node (lf 1368103) (lf 15301640244) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 1130511269750145062) (lf 112713566560397) (lf 112713566560397)) (lf 8523800679) (lf 954863185889493046)))) (node (node (node (node (lf 548899) (lf 9060679738) (lf 548899) (lf 548899)) (node (lf 26940786647049) (lf 864791192066850870) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731147) (lf 1130514568956166192) (lf 7449731147) (lf 7449731147)) (lf 2056413)) (node (node (lf 95118293049477) (lf 112155286732824) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751766673) (lf 12885884992) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232909840411) (lf 104465953177608) (lf 52232909840411) (lf 52232909840411)) (lf 3293463)) (node (node (lf 117108525670547) (lf 105563585773596) (lf 117108525670547) (lf 117108525670547)) (node (lf 69823216705583) (lf 137998105485324) (lf 69823216705583) (lf 69823216705583)) (node (lf 17248821457) (lf 828759098526138390) (lf 17248821457) (lf 17248821457)) (lf 3342673)) (node (node (lf 14966579355) (lf 109962706092076) (lf 14966579355) (lf 14966579355)) (node (lf 12027736546106338197510) (lf 1130493676490096662) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 69826438324327) (lf 9060679704))) (node (node (node (lf 1597603) (lf 13691314252) (lf 1597603) (lf 1597603)) (node (lf 26941055131661) (lf 1144014369366818870) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396576851988690042896) (lf 1130514569895690302) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 69826438225983)) (node (node (lf 647215) (lf 954868679756480536) (lf 647215) (lf 647215)) (node (lf 1387172460461588500) (lf 139651399532616) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6510321741) (lf 6272559594774731063308) (lf 6510321741) (lf 6510321741)) (lf 3309863)) (node (node (lf 153933305774088) (lf 10469965852) (lf 153933305774088) (lf 153933305774088)) (node (lf 21475369008) (lf 134701180551176) (lf 21475369008) (lf 21475369008)) (node (lf 1099008066820014244) (lf 828759099465662500) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3490145)) (node (node (lf 2617548835) (lf 12214255668) (lf 2617548835) (lf 2617548835)) (node (lf 50032947060803) (lf 1130500273828397082) (lf 50032947060803) (lf 50032947060803)) (lf 679987) (lf 109960223064104))) (node (node (node (lf 1105927) (lf 119855828107354) (lf 1105927) (lf 1105927)) (node (lf 103915728511117) (lf 1144026463994478650) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916739) (lf 1130534362313244752) (lf 14295916739) (lf 14295916739)) (lf 3187075)) (node (node (lf 3288473609) (lf 1144034160575987736) (lf 3288473609) (lf 3288473609)) (node (lf 105015642742935) (lf 9371927890719907987540) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701915) (lf 7453250294686092181516) (lf 69825498701915) (lf 69825498701915)) (lf 3408183)) (node (node (lf 981871590655615114) (lf 475176) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1597507) (lf 138004682096648) (lf 1597507) (lf 1597507)) (node (lf 1108016365720846502) (lf 936845484885590064) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3506553)) (node (node (lf 29140078338083) (lf 981894675969933364) (lf 29140078338083) (lf 29140078338083)) (node (lf 44535388921925) (lf 1130507971080994852) (lf 44535388921925) (lf 44535388921925)) (lf 1728691) (lf 109960223064116))) (node (node (node (lf 106507) (lf 85765799510040) (lf 106507) (lf 106507)) (node (lf 7449468971) (lf 139646433312826) (lf 7449468971) (lf 7449468971)) (node (lf 14295802005) (lf 82468069883912) (lf 14295802005) (lf 14295802005)) (lf 3326217)) (node (node (lf 10403094675) (lf 85769960456220) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909034) (lf 139652607492186) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9371954918371161129118) (lf 828759098391920660) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3522881)) (node (node (lf 14832345229) (lf 1144040757645852712) (lf 14832345229) (lf 14832345229)) (node (lf 117111747289283) (lf 1130517865075179532) (lf 117111747289283) (lf 117111747289283)) (lf 61030076604459) (lf 1138695)) (node (node (lf 88859811084653856798556166) (lf 8053932084) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510062301325) (lf 1130525563401519142) (lf 121510062301325) (lf 121510062301325)) (lf 17114783927) (lf 100064618692662)))) (node (node (node (node (lf 1204357) (lf 12886007872) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 8265096208204882935862) (lf 1400875) (lf 1400875)) (node (lf 14027448523) (lf 1130534360165761072) (lf 14027448523) (lf 14027448523)) (lf 2105565)) (node (node (lf 6346382602072256233604) (lf 426008) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12886352016) (lf 918844283200045128) (lf 12886352016) (lf 12886352016)) (node (lf 104576584816600607743361050) (lf 104458302767112) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3522841)) (node (node (lf 116558702747794) (lf 7822320292945868685340) (lf 116558702747794) (lf 116558702747794)) (node (lf 96114251522628260181950494) (lf 138001460928574) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15369789635) (lf 855766397270605846) (lf 15369789635) (lf 15369789635)) (lf 3490133)) (node (node (lf 15100797085) (lf 119858310889516) (lf 15100797085) (lf 15100797085)) (node (lf 40136939708425) (lf 134702523662358) (lf 40136939708425) (lf 40136939708425)) (lf 140203773452495) (lf 85771235524636))) (node (node (node (lf 2483101701) (lf 1035944471588290644) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 954868679756480570) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573321) (lf 138001863196740) (lf 123709085573321) (lf 123709085573321)) (lf 141304358756543)) (node (node (lf 1302673) (lf 1144019866924613656) (lf 1302673) (lf 1302673)) (node (lf 65425170161703) (lf 954875279242330188) (lf 65425170161703) (lf 65425170161703)) (node (lf 6241755165) (lf 7231790286609372577804) (lf 6241755165) (lf 6241755165)) (lf 3260715)) (node (node (lf 50031738724379) (lf 981879282806915112) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575609) (lf 138000118136840) (lf 12953575609) (lf 12953575609)) (node (lf 6912794663) (lf 828755801064947750) (lf 6912794663) (lf 6912794663)) (lf 3359083)) (node (node (lf 6644129827) (lf 109955995090996) (lf 6644129827) (lf 6644129827)) (node (lf 99739700883462732043010058) (lf 1130511268944838682) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2007267) (lf 126450682626059))) (node (node (node (lf 581639) (lf 15033524320) (lf 581639) (lf 581639)) (node (lf 6936768500368374268044) (lf 1144030862041055290) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728659) (lf 76970511663112) (lf 1728659) (lf 1728659)) (lf 3285391)) (node (node (lf 11879456909) (lf 868376) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925158) (lf 126458065109076) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12913153249393756454942) (lf 936849886958714892) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3440955)) (node (node (lf 15944730714125) (lf 13690830888) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570617411) (lf 1130484879725854732) (lf 5570617411) (lf 5570617411)) (node (lf 8121016393) (lf 114361557975110) (lf 8121016393) (lf 8121016393)) (lf 3375485)) (node (node (lf 55528894341157) (lf 112158239719476) (lf 55528894341157) (lf 55528894341157)) (node (lf 59928551710789) (lf 1130525563267301412) (lf 59928551710789) (lf 59928551710789)) (lf 958549) (lf 126452897726516))) (node (node (node (lf 1155211) (lf 85769020735512) (lf 1155211) (lf 1155211)) (node (lf 1450033) (lf 112163071557696) (lf 1450033) (lf 1450033)) (node (lf 2023647) (lf 792723697592205320) (lf 2023647) (lf 2023647)) (lf 3326221)) (node (node (lf 14161207443) (lf 7379517370382741323804) (lf 14161207443) (lf 14161207443)) (node (lf 12953559213) (lf 15033253984) (lf 12953559213) (lf 12953559213)) (node (lf 193520556818512) (lf 936849887495585812) (lf 193520556818512) (lf 193520556818512)) (lf 3162439)) (node (node (lf 2080595991) (lf 17046683688) (lf 2080595991) (lf 2080595991)) (node (lf 125907840344261) (lf 1130488178797658132) (lf 125907840344261) (lf 125907840344261)) (lf 109412288167125515646877738) (lf 9328459800)) (node (node (lf 127005875298467) (lf 864791188308705334) (lf 127005875298467) (lf 127005875298467)) (node (lf 8117504253868195217548) (lf 138001058709546) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 206716307161204) (lf 12214951990))))) (node (node (node (node (node (lf 548869) (lf 116553870163979) (lf 548869) (lf 548869)) (node (lf 1035927981061849222) (lf 12214288438) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695823) (lf 1130517867088445482) (lf 1695823) (lf 1695823)) (lf 1007675)) (node (node (lf 42334217805837) (lf 327704) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737416605713) (lf 119859653066816) (lf 35737416605713) (lf 35737416605713)) (node (lf 1745097) (lf 855775192826560520) (lf 1745097) (lf 1745097)) (lf 3293455)) (node (node (lf 29139004465171) (lf 954848888547131420) (lf 29139004465171) (lf 29139004465171)) (node (lf 35738356244535) (lf 15436021862) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321425) (lf 936830091722801172) (lf 15101321425) (lf 15101321425)) (lf 3342663)) (node (node (lf 6375858207) (lf 100067101294636) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182341) (lf 134702523645972) (lf 125908377182341) (lf 125908377182341)) (lf 7315742765) (lf 116557292929048))) (node (node (node (lf 1335431) (lf 13422911560) (lf 1335431) (lf 1335431)) (node (lf 90068884532267569981440010) (lf 1008906379203444790) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040845519) (lf 138002266783818) (lf 16040845519) (lf 16040845519)) (lf 1941725)) (node (node (lf 253969) (lf 105557411708952) (lf 253969) (lf 253969)) (node (lf 3959873587) (lf 8486529204579442917448) (lf 3959873587) (lf 3959873587)) (node (lf 9224362949183415074970) (lf 114354578571272) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3391773)) (node (node (lf 10256524826167014998022) (lf 954848890963263516) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 139650863194294) (lf 138004682154094) (lf 139650863194294) (lf 139650863194294)) (node (lf 107598678076771388835266596) (lf 7674755344256643710998) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3490139)) (node (node (lf 15101075601) (lf 11543707692) (lf 15101075601) (lf 15101075601)) (node (lf 44535120437257) (lf 1130517865746268182) (lf 44535120437257) (lf 44535120437257)) (lf 139654017630414) (lf 85771235967004))) (node (node (node (lf 4630683653) (lf 1144030862645379156) (lf 4630683653) (lf 4630683653)) (node (lf 130304007577771) (lf 1144019866924613690) (lf 130304007577771) (lf 130304007577771)) (node (lf 941365585509941392) (lf 138002668585030) (lf 941365585509941392) (lf 941365585509941392)) (lf 9445881521099197104318)) (node (node (lf 1695879) (lf 981901273039798296) (lf 1695879) (lf 1695879)) (node (lf 101717107957911) (lf 126457528238156) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305045) (lf 8781316788803793485836) (lf 15101305045) (lf 15101305045)) (lf 3375413)) (node (node (lf 85232590831888008332066826) (lf 426024) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559225) (lf 138001460477960) (lf 12953559225) (lf 12953559225)) (node (lf 65428391780391) (lf 909828290939273254) (lf 65428391780391) (lf 65428391780391)) (lf 3359091)) (node (node (lf 11476983971) (lf 139646432919604) (lf 11476983971) (lf 11476983971)) (node (lf 981897982156300482) (lf 1130534358689366042) (lf 981897982156300482) (lf 981897982156300482)) (lf 2023635) (lf 94567328989228))) (node (node (node (lf 40134926016521) (lf 1106026) (lf 40134926016521) (lf 40134926016521)) (node (lf 8707709976289488437388) (lf 1144034160575987770) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12544308438262509879364) (lf 765693303332175880) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3514795)) (node (node (lf 1204243) (lf 85769960357916) (lf 1204243) (lf 1204243)) (node (lf 12886417590) (lf 1144030862041350228) (lf 12886417590) (lf 12886417590)) (node (lf 140202833862863) (lf 6493992585651732906004) (lf 140202833862863) (lf 140202833862863)) (lf 3277119)) (node (node (lf 10537361549) (lf 119854821228584) (lf 10537361549) (lf 10537361549)) (node (lf 1017928978064244931) (lf 1103478675124649996) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 6778593321) (lf 936856480001867844) (lf 6778593321) (lf 6778593321)) (lf 3506557)) (node (node (lf 125355399856260) (lf 1144034160575987764) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912724082885) (lf 134702523793446) (lf 114912724082885) (lf 114912724082885)) (lf 8523817079) (lf 139647037456436)))) (node (node (node (node (lf 548875) (lf 9329000506) (lf 548875) (lf 548875)) (node (lf 26940786663433) (lf 8043645207327418089526) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449747535) (lf 1130507971886301232) (lf 7449747535) (lf 7449747535)) (lf 1711434936395595868)) (node (node (lf 81000834017453136398098442) (lf 3892740120) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11215908654132681342992) (lf 126456722931776) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52233044189211) (lf 101166881308680) (lf 52233044189211) (lf 52233044189211)) (lf 3211543)) (node (node (lf 46732801155093) (lf 1144000075715264540) (lf 46732801155093) (lf 46732801155093)) (node (lf 69823350956079) (lf 139646433427562) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101305041) (lf 828752501456273430) (lf 15101305041) (lf 15101305041)) (lf 3178833)) (node (node (lf 1826975) (lf 94565114003500) (lf 1826975) (lf 1826975)) (node (lf 12027628456416746422278) (lf 1130514567077117972) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 15906676909) (lf 126452897726488))) (node (node (node (lf 1597579) (lf 981896878281670732) (lf 1597579) (lf 1597579)) (node (lf 11476942986) (lf 126456051843126) (lf 11476942986) (lf 11476942986)) (node (lf 53331750395977) (lf 138004682702958) (lf 53331750395977) (lf 53331750395977)) (lf 2089087)) (node (node (lf 253959) (lf 475160) (lf 253959) (lf 253959)) (node (lf 1387172460461703204) (lf 13422641224) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6241869901) (lf 5682263784414951669772) (lf 6241869901) (lf 6241869901)) (lf 3211559)) (node (node (lf 819742003734659206) (lf 9371954881531346681884) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581121) (lf 137998641561608) (lf 1581121) (lf 1581121)) (node (lf 1099008066820260004) (lf 828753601907441700) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3342687)) (node (node (lf 123158188507280) (lf 900819985864507444) (lf 123158188507280) (lf 123158188507280)) (node (lf 13960290500) (lf 1130494776270176282) (lf 13960290500) (lf 13960290500)) (lf 974931) (lf 9060122664))) (node (node (node (lf 11074183301) (lf 119856096428122) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125901) (lf 1035940071326974010) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107603027) (lf 1130525565817438282) (lf 6107603027) (lf 6107603027)) (lf 17248821441)) (node (node (lf 1140957193) (lf 1144030862041055256) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669479) (lf 8265123246295321624660) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832803997) (lf 828747003226963980) (lf 14832803997) (lf 14832803997)) (lf 3506485)) (node (node (lf 120407060603027) (lf 119852807700520) (lf 120407060603027) (lf 120407060603027)) (node (lf 17248559289) (lf 134704133701640) (lf 17248559289) (lf 17248559289)) (node (lf 130857387704486) (lf 936839987327451174) (lf 130857387704486) (lf 130857387704486)) (lf 3408249)) (node (node (lf 15235113123) (lf 105561169854516) (lf 15235113123) (lf 15235113123)) (node (lf 981896882577490058) (lf 1130500274499485732) (lf 981896882577490058) (lf 981896882577490058)) (lf 2056371) (lf 100064618266676))) (node (node (node (lf 79791760605864921497911300) (lf 17046757502) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449485359) (lf 1144040757645852730) (lf 7449485359) (lf 7449485359)) (node (lf 14295916693) (lf 81368558239752) (lf 14295916693) (lf 14295916693)) (lf 3227913)) (node (node (lf 3422773267) (lf 900805692213329948) (lf 3422773267) (lf 3422773267)) (node (lf 1573049) (lf 9371981937213971415130) (lf 1573049) (lf 1573049)) (node (lf 140202699612319) (lf 7010510426915794632724) (lf 140202699612319) (lf 140202699612319)) (lf 3408193)) (node (node (lf 12684861589) (lf 15301640232) (lf 12684861589) (lf 12684861589)) (node (lf 97926090784102505085681668) (lf 137998105100300) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 61030211084331) (lf 3408255)) (node (node (lf 56628540153895) (lf 125352379449396) (lf 56628540153895) (lf 56628540153895)) (node (lf 130305886871693) (lf 137999849930790) (lf 130305886871693) (lf 130305886871693)) (lf 8523800631) (lf 981884783385329718)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8053538827) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 109963377180726) (lf 3288670245) (lf 3288670245)) (node (lf 6375989319) (lf 1103496269726875696) (lf 6375989319) (lf 6375989319)) (lf 2056381)) (node (node (lf 112710479093893) (lf 116553870114840) (lf 112710479093893) (lf 112710479093893)) (node (lf 105564995944592) (lf 1144019866925072448) (lf 105564995944592) (lf 105564995944592)) (node (lf 50033349713947) (lf 107764488110088) (lf 50033349713947) (lf 50033349713947)) (lf 3326231)) (node (node (lf 117108525670533) (lf 864776898415689756) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823216705567) (lf 137999716098084) (lf 69823216705567) (lf 69823216705567)) (node (lf 7181475939) (lf 855785094336987158) (lf 7181475939) (lf 7181475939)) (lf 3375445)) (node (node (lf 12819095703) (lf 112161729380396) (lf 12819095703) (lf 12819095703)) (node (lf 1646665) (lf 1130494776001740822) (lf 1646665) (lf 1646665)) (lf 69826438291535) (lf 139647037456408))) (node (node (node (lf 7158066364012550996100) (lf 13691347020) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 12214796342) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502292496) (lf 1130517868430622782) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 14093884496544902529118)) (node (node (lf 81605370723245044590002182) (lf 981890277923356696) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499191) (lf 8043735291414593568844) (lf 1499191) (lf 1499191)) (node (lf 6510321693) (lf 6493920523659648335884) (lf 6510321693) (lf 6510321693)) (lf 3326247)) (node (node (lf 1269787) (lf 139648446742556) (lf 1269787) (lf 1269787)) (node (lf 106115691421881) (lf 137999715434504) (lf 106115691421881) (lf 106115691421881)) (node (lf 1892455) (lf 8781442902787499622436) (lf 1892455) (lf 1892455)) (lf 3514795)) (node (node (lf 2885984291) (lf 100063611633716) (lf 2885984291) (lf 2885984291)) (node (lf 58829979623499) (lf 134702523695130) (lf 58829979623499) (lf 58829979623499)) (lf 111830139851395718072385586) (lf 112159514787880))) (node (node (node (lf 73735) (lf 1144034161180262490) (lf 73735) (lf 73735)) (node (lf 130304007577741) (lf 981901273039798330) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916691) (lf 1130534363252768862) (lf 14295916691) (lf 14295916691)) (lf 3195139)) (node (node (lf 5435957257) (lf 15033171992) (lf 5435957257) (lf 5435957257)) (node (lf 135802505322647) (lf 123159530176596) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701855) (lf 882806691430170636) (lf 69825498701855) (lf 69825498701855)) (lf 3424567)) (node (node (lf 981870491076804746) (lf 8053538856) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 4765294659) (lf 666609718516678668) (lf 4765294659) (lf 4765294659)) (node (lf 8121016421) (lf 107764488126532) (lf 8121016421) (lf 8121016421)) (lf 3539321)) (node (node (lf 29140078370853) (lf 13422362676) (lf 29140078370853) (lf 29140078370853)) (node (lf 51132727140427) (lf 137999715713060) (lf 51132727140427) (lf 51132727140427)) (lf 9224480056518695862450) (lf 116557292929076))) (node (node (node (lf 221195) (lf 864776894657298456) (lf 221195) (lf 221195)) (node (lf 4228243495) (lf 983098) (lf 4228243495) (lf 4228243495)) (node (lf 9003002017000365523092) (lf 936831191234035720) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178765)) (node (node (lf 12013707411) (lf 1144000075715215388) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957909018) (lf 1144034160576233562) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1843297) (lf 855785094202769428) (lf 1843297) (lf 1843297)) (lf 3547567)) (node (node (lf 121506572181645) (lf 868392) (lf 121506572181645) (lf 121506572181645)) (node (lf 125907840311491) (lf 1130525561656688652) (lf 125907840311491) (lf 125907840311491)) (lf 58830516477995) (lf 85770966892568)) (node (node (lf 88859811120682653817520134) (lf 139646433312820) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130306155323533) (lf 1130534359494672422) (lf 130306155323533) (lf 130306155323533)) (lf 2023655) (lf 100062672109579)))) (node (node (node (node (lf 1335429) (lf 12886040640) (lf 1335429) (lf 1335429)) (node (lf 58827026571307) (lf 9371900852629469298742) (lf 58827026571307) (lf 58827026571307)) (node (lf 14966989007) (lf 134702926594110) (lf 14966989007) (lf 14966989007)) (lf 2105533)) (node (node (lf 7526974222789667537028) (lf 8053489688) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1466419) (lf 116561655005256) (lf 1466419) (lf 1466419)) (node (lf 122610245001371) (lf 936853181466918920) (lf 122610245001371) (lf 122610245001371)) (lf 3162395)) (node (node (lf 116558232961156) (lf 109961632350236) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200686117047) (lf 16845283398) (lf 140200686117047) (lf 140200686117047)) (node (lf 15369789603) (lf 8781505945485701529622) (lf 15369789603) (lf 15369789603)) (lf 3539285)) (node (node (lf 15101075615) (lf 123156845821996) (lf 15101075615) (lf 15101075615)) (node (lf 5436416071) (lf 138001058545686) (lf 5436416071) (lf 5436416071)) (lf 139654017630414) (lf 819740903416971292))) (node (node (node (lf 4630585349) (lf 116557561544788) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416805) (lf 981890277923356730) (lf 59926672416805) (lf 59926672416805)) (node (lf 123709085556937) (lf 1130517868833275972) (lf 123709085556937) (lf 123709085556937)) (lf 140203773386943)) (node (node (lf 1695889) (lf 13422362648) (lf 1695889) (lf 1695889)) (node (lf 65425170161687) (lf 8265123241897275113548) (lf 65425170161687) (lf 65425170161687)) (node (lf 15101305051) (lf 666609715362562060) (lf 15101305051) (lf 15101305051)) (lf 3178801)) (node (node (lf 50029859659795) (lf 1035922479140667432) (lf 50029859659795) (lf 50029859659795)) (node (lf 141300197744825) (lf 134701985955848) (lf 141300197744825) (lf 141300197744825)) (node (lf 61029808365639) (lf 828759099599880230) (lf 61029808365639) (lf 61029808365639)) (lf 3457387)) (node (node (lf 11208532131) (lf 116553870164020) (lf 11208532131) (lf 11208532131)) (node (lf 99740291179273090748661770) (lf 137999044624410) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2007251) (lf 1105960))) (node (node (node (lf 1237127) (lf 15301959780) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488486564) (lf 1035947767908483130) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698569923) (lf 909804095508938760) (lf 14698569923) (lf 14698569923)) (lf 3318163)) (node (node (lf 14026940557) (lf 8053932056) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651925142) (lf 9371981933915436531796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12913288357382577569822) (lf 828744804740546580) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3473723)) (node (node (lf 51129237069837) (lf 112158239719464) (lf 51129237069837) (lf 51129237069837)) (node (lf 13624713411) (lf 1130488178260787212) (lf 13624713411) (lf 13624713411)) (node (lf 8121016361) (lf 130854232637510) (lf 8121016361) (lf 8121016361)) (lf 3391869)) (node (node (lf 125905692565667) (lf 14227767348) (lf 125905692565667) (lf 125905692565667)) (node (lf 42336231399437) (lf 1130534359360454692) (lf 42336231399437) (lf 42336231399437)) (lf 958517) (lf 1105972))) (node (node (node (lf 1269899) (lf 10469212184) (lf 1269899) (lf 1269899)) (node (lf 26941189365801) (lf 8043735284817523802176) (lf 26941189365801) (lf 26941189365801)) (node (lf 1826967) (lf 101166075904008) (lf 1826967) (lf 1826967)) (lf 3162383)) (node (node (lf 14161240211) (lf 8264961085922410414108) (lf 14161240211) (lf 14161240211)) (node (lf 12953559197) (lf 15033368672) (lf 12953559197) (lf 12953559197)) (node (lf 193520556802128) (lf 855765297758978068) (lf 193520556802128) (lf 193520556802128)) (lf 3211591)) (node (node (lf 4228112411) (lf 900814488306352172) (lf 4228112411) (lf 4228112411)) (node (lf 125908377215173) (lf 1130493676355878932) (lf 125908377215173) (lf 125908377215173)) (lf 109412288176132714901618730) (lf 9060122648)) (node (node (lf 100066766635142) (lf 918834384642457654) (lf 100066766635142) (lf 100066766635142)) (node (lf 8707800064226900869260) (lf 1130507971483648042) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2056315) (lf 100064618807350))))) (node (node (node (node (node (lf 548871) (lf 119855827861562) (lf 548871) (lf 548871)) (node (lf 26940786663461) (lf 100063611666486) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465227) (lf 1130525563669954602) (lf 5436465227) (lf 5436465227)) (lf 2089211)) (node (node (lf 80999653353768227677749252) (lf 94565113888792) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416572945) (lf 981890279936835648) (lf 35737416572945) (lf 35737416572945)) (node (lf 1843401) (lf 91264163037192) (lf 1843401) (lf 1843401)) (lf 3326223)) (node (node (lf 29139004497941) (lf 981870486714007580) (lf 29139004497941) (lf 29139004497941)) (node (lf 35738356244511) (lf 139653412798566) (lf 35738356244511) (lf 35738356244511)) (node (lf 17248821471) (lf 999880487445512212) (lf 17248821471) (lf 17248821471)) (lf 3195211)) (node (node (lf 1302683) (lf 819749698234925100) (lf 1302683) (lf 1302683)) (node (lf 7822338331541218279556) (lf 138001058529300) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7315693613) (lf 116557561364504))) (node (node (node (lf 1597575) (lf 109960223457352) (lf 1597575) (lf 1597575)) (node (lf 94569476931722) (lf 123157516910646) (lf 94569476931722) (lf 94569476931722)) (node (lf 1071978771065200842) (lf 114361558278224) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 1941693)) (node (node (lf 647185) (lf 116553870163992) (lf 647185) (lf 647185)) (node (lf 12282388643) (lf 125357748158536) (lf 12282388643) (lf 12282388643)) (node (lf 1810525) (lf 122052099489800) (lf 1810525) (lf 1810525)) (lf 3440925)) (node (node (lf 10256632915856606773254) (lf 9371900838335818137628) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 139650863194270) (lf 134699569741832) (lf 139650863194270) (lf 139650863194270)) (node (lf 125909316706469) (lf 828753601236353050) (lf 125909316706469) (lf 125909316706469)) (lf 3211615)) (node (node (lf 105563720745104) (lf 139649520484396) (lf 105563720745104) (lf 105563720745104)) (node (lf 4899512329) (lf 1130525562327777302) (lf 4899512329) (lf 4899512329)) (lf 139654017630414) (lf 10470121500))) (node (node (node (lf 10000375941) (lf 1144030862913814612) (lf 10000375941) (lf 10000375941)) (node (lf 103915460059301) (lf 981894675969933370) (lf 103915460059301) (lf 103915460059301)) (node (lf 1008921229322190992) (lf 138003608223814) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 9408965512754617893054)) (node (node (lf 1695903) (lf 116555346771992) (lf 1695903) (lf 1695903)) (node (lf 105015777091751) (lf 13691076684) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305037) (lf 7231799293808627335180) (lf 15101305037) (lf 15101305037)) (lf 3391797)) (node (node (lf 85232590957989897477251082) (lf 8053489704) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953559217) (lf 134703328296968) (lf 12953559217) (lf 12953559217)) (node (lf 61029808136231) (lf 936849888703545382) (lf 61029808136231) (lf 61029808136231)) (lf 3473779)) (node (node (lf 12013854883) (lf 954868679756480564) (lf 12013854883) (lf 12013854883)) (node (lf 8043708269824413548682) (lf 1130494776941264932) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2023603) (lf 11543830572))) (node (node (node (lf 40134926082057) (lf 1138794) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288719403) (lf 15033172026) (lf 3288719403) (lf 3288719403)) (node (lf 12544308438262509879316) (lf 792714901499052040) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3383707)) (node (node (lf 1543675923) (lf 819740897712701468) (lf 1543675923) (lf 1543675923)) (node (lf 12886417590) (lf 123159932829786) (lf 12886417590) (lf 12886417590)) (node (lf 14967070927) (lf 828752501322055700) (lf 14967070927) (lf 14967070927)) (lf 3309887)) (node (node (lf 14832345243) (lf 1144034160575987752) (lf 14832345243) (lf 14832345243)) (node (lf 1613893) (lf 1130500272888872972) (lf 1613893) (lf 1613893)) (node (lf 8120770601) (lf 999913472794427462) (lf 8120770601) (lf 8120770601)) (lf 3539325)) (node (node (lf 1026915284114751620) (lf 15033172020) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724082829) (lf 138001058676774) (lf 114912724082829) (lf 114912724082829)) (lf 8121147495) (lf 900819990092513334)))) (node (node (node (node (lf 286739) (lf 1105978) (lf 286739) (lf 286739)) (node (lf 3288670247) (lf 864791191127326774) (lf 3288670247) (lf 3288670247)) (node (lf 5302214727) (lf 1103489672657010736) (lf 5302214727) (lf 5302214727)) (lf 2105595)) (node (node (lf 95117487743109) (lf 105557411659800) (lf 95117487743109) (lf 95117487743109)) (node (lf 11215908654132681310224) (lf 12885770304) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 51133398212635) (lf 96761721257992) (lf 51133398212635) (lf 51133398212635)) (lf 3227927)) (node (node (lf 46732801187861) (lf 7822284264148849655836) (lf 46732801187861) (lf 46732801187861)) (node (lf 69823350956063) (lf 17046683768) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843409) (lf 828753600967917590) (lf 1843409) (lf 1843409)) (lf 3211601)) (node (node (lf 10671579287) (lf 94566053527596) (lf 10671579287) (lf 10671579287)) (node (lf 98531217785703672605851654) (lf 1130517865612050452) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15906480301) (lf 1105944))) (node (node (node (lf 1335443) (lf 1008918476045942860) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 9371981917422762115126) (lf 1417261) (lf 1417261)) (node (lf 53331750363153) (lf 1130511271360757822) (lf 53331750363153) (lf 53331750363153)) (lf 69826975227967)) (node (node (lf 385055) (lf 8053538840) (lf 385055) (lf 385055)) (node (lf 1387172460461703188) (lf 109959216709704) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6241869853) (lf 6051198665889813790732) (lf 6241869853) (lf 6241869853)) (lf 3227943)) (node (node (lf 13745439023113) (lf 126454307012636) (lf 13745439023113) (lf 13745439023113)) (node (lf 175926223028272) (lf 137998775795720) (lf 175926223028272) (lf 175926223028272)) (node (lf 1099004218327990436) (lf 8781397866791225835556) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3408225)) (node (node (lf 123158188490896) (lf 954863182198259764) (lf 123158188490896) (lf 123158188490896)) (node (lf 1663051) (lf 765696606900404250) (lf 1663051) (lf 1663051)) (lf 974899) (lf 9328558120))) (node (node (node (lf 13221666949) (lf 14630838362) (lf 13221666949) (lf 13221666949)) (node (lf 97318390243469) (lf 112157300195386) (lf 97318390243469) (lf 97318390243469)) (node (lf 1745107) (lf 1130534361910591562) (lf 1745107) (lf 1745107)) (lf 141304291655872)) (node (node (lf 3288473613) (lf 14630469656) (lf 3288473613) (lf 3288473613)) (node (lf 105015642841239) (lf 119860995244116) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832738461) (lf 828753600296828940) (lf 14832738461) (lf 14832738461)) (lf 3522869)) (node (node (lf 711654513434574986) (lf 126450682773544) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 17248559281) (lf 138002668584968) (lf 17248559281) (lf 17248559281)) (node (lf 135255434215590) (lf 101166478835754) (lf 135255434215590) (lf 135255434215590)) (lf 3424633)) (node (node (lf 1351717) (lf 1144019866924613684) (lf 1351717) (lf 1351717)) (node (lf 981897982089117834) (lf 134702523777060) (lf 981897982089117834) (lf 981897982089117834)) (lf 1859795) (lf 100064886702132))) (node (node (node (lf 79791760605869319544422404) (lf 139647037456504) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3154468903) (lf 868410) (lf 3154468903) (lf 3154468903)) (node (lf 14832804037) (lf 936830091722391560) (lf 14832804037) (lf 14832804037)) (lf 3260681)) (node (node (lf 5570256915) (lf 981870486713958428) (lf 5570256915) (lf 5570256915)) (node (lf 34638576115739) (lf 14630600794) (lf 34638576115739) (lf 34638576115739)) (node (lf 17114587343) (lf 6494019607249497178132) (lf 17114587343) (lf 17114587343)) (lf 3440961)) (node (node (lf 14832345237) (lf 125352379449384) (lf 14832345237) (lf 14832345237)) (node (lf 97926681079912863791333380) (lf 1130514566540247052) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 59930564976683) (lf 3539327)) (node (node (lf 56628540203047) (lf 15435874356) (lf 56628540203047) (lf 56628540203047)) (node (lf 130306155323589) (lf 1130514568285077542) (lf 130306155323589) (lf 130306155323589)) (lf 17114783975) (lf 981884783653765174)))) (node (node (node (node (lf 1106053) (lf 139647037456442) (lf 1106053) (lf 1106053)) (node (lf 2751766537) (lf 112162400469046) (lf 2751766537) (lf 2751766537)) (node (lf 7449731143) (lf 1130517867491098672) (lf 7449731143) (lf 7449731143)) (lf 2105589)) (node (node (lf 112711552835717) (lf 119852807651352) (lf 112711552835717) (lf 112711552835717)) (node (lf 12886352044) (lf 7822338331533634011208) (lf 12886352044) (lf 12886352044)) (node (lf 104576584825608357357961290) (lf 12348604424) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3424537)) (node (node (lf 85771907383428) (lf 9371810766343270563868) (lf 85771907383428) (lf 85771907383428)) (node (lf 96111964126363120197550110) (lf 137999850315814) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181492323) (lf 101165136658454) (lf 7181492323) (lf 7181492323)) (lf 3391829)) (node (node (lf 14966841503) (lf 116559775957036) (lf 14966841503) (lf 14966841503)) (node (lf 44535120453701) (lf 1130496975025029142) (lf 44535120453701) (lf 44535120453701)) (lf 13503516619794991923246) (lf 85771235426332))) (node (node (node (lf 872488965) (lf 981901276059746388) (lf 872488965) (lf 872488965)) (node (lf 59926403964965) (lf 139650191573046) (lf 59926403964965) (lf 59926403964965)) (node (lf 12396644407632502259728) (lf 1130525565012131902) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 14093884496544902529086)) (node (node (lf 1187979) (lf 105560230330392) (lf 1187979) (lf 1187979)) (node (lf 34638307680295) (lf 8265096220299510841420) (lf 34638307680295) (lf 34638307680295)) (node (lf 6241820749) (lf 828743704692031500) (lf 6241820749) (lf 6241820749)) (lf 3195179)) (node (node (lf 32437673631771) (lf 1144000075715772444) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953575613) (lf 134701314785288) (lf 12953575613) (lf 12953575613)) (node (lf 7449927751) (lf 855785095276511268) (lf 7449927751) (lf 7449927751)) (lf 3457381)) (node (node (lf 2886000675) (lf 1144014369366392884) (lf 2886000675) (lf 2886000675)) (node (lf 58829979639883) (lf 138001058578458) (lf 58829979639883) (lf 58829979639883)) (lf 2023669) (lf 123154362794024))) (node (node (node (lf 188423) (lf 1144034161448697946) (lf 188423) (lf 188423)) (node (lf 103915460010125) (lf 14227767354) (lf 103915460010125) (lf 103915460010125)) (node (lf 1794259) (lf 666609712007053320) (lf 1794259) (lf 1794259)) (lf 3219847)) (node (node (lf 5436219409) (lf 15301640216) (lf 5436219409) (lf 5436219409)) (node (lf 135801968320663) (lf 9371954912317672259668) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825364451407) (lf 101164465569804) (lf 69825364451407) (lf 69825364451407)) (lf 3359035)) (node (node (lf 981871590588432522) (lf 139646432919592) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5033730115) (lf 1103463281961631756) (lf 5033730115) (lf 5033730115)) (node (lf 6913040457) (lf 909834889216999492) (lf 6913040457) (lf 6913040457)) (lf 3187075)) (node (node (lf 55528357437477) (lf 1144024264971190324) (lf 55528357437477) (lf 55528357437477)) (node (lf 59928820162635) (lf 1130514568150859812) (lf 59928820162635) (lf 59928820162635)) (lf 991349) (lf 116557561364532))) (node (node (node (lf 352267) (lf 954848888546885656) (lf 352267) (lf 352267)) (node (lf 7449468967) (lf 17046683706) (lf 7449468967) (lf 7449468967)) (node (lf 1827027) (lf 84667093172232) (lf 1827027) (lf 1827027)) (lf 3195149)) (node (node (lf 14161191059) (lf 819740897981153308) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751532957843482) (lf 125359358771296) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 193520556818524) (lf 101165002440724) (lf 193520556818524) (lf 193520556818524)) (lf 3195205)) (node (node (lf 8117414155484147122316) (lf 139646433312808) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125908377182403) (lf 1130534357749841932) (lf 125908377182403) (lf 125908377182403)) (lf 109412288176133265261609034) (lf 85771235328024)) (node (node (lf 88859811120685952419553286) (lf 983092) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 130305886822541) (lf 1130500274902138922) (lf 130305886822541) (lf 130305886822541)) (lf 16577781943) (lf 100064887128118)))) (node (node (node (node (lf 1597573) (lf 918844284475113544) (lf 1597573) (lf 1597573)) (node (lf 58827831877675) (lf 981884781439172662) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040730831) (lf 138001461477438) (lf 16040730831) (lf 16040730831)) (lf 2007277)) (node (node (lf 7527046280383705464964) (lf 139646432870424) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3691421747) (lf 8265123239698251857992) (lf 3691421747) (lf 3691421747)) (node (lf 9224371956933029675210) (lf 107756837699592) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195163)) (node (node (lf 116558702747780) (lf 112160655638556) (lf 116558702747780) (lf 116558702747780)) (node (lf 140200686117023) (lf 138002266234954) (lf 140200686117023) (lf 140200686117023)) (node (lf 15504007363) (lf 7453367393773962166294) (lf 15504007363) (lf 15504007363)) (lf 3359067)) (node (node (lf 12953297041) (lf 1026915281094344748) (lf 12953297041) (lf 12953297041)) (node (lf 44535120453641) (lf 1130507970141470742) (lf 44535120453641) (lf 44535120453641)) (lf 17047609574) (lf 954848891969896476))) (node (node (node (lf 1409392645) (lf 14228185172) (lf 1409392645) (lf 1409392645)) (node (lf 59926403915789) (lf 105560230330426) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709085556881) (lf 1130525565414785092) (lf 123709085556881) (lf 123709085556881)) (lf 9445881521099734106334)) (node (node (lf 1302667) (lf 109959216431128) (lf 1302667) (lf 1302667)) (node (lf 11437512784544503578662) (lf 119860458373196) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832853205) (lf 7453151215494289850380) (lf 14832853205) (lf 14832853205)) (lf 3211569)) (node (node (lf 50031738740763) (lf 11543085096) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953575601) (lf 138000520839176) (lf 12953575601) (lf 12953575601)) (node (lf 61029808365607) (lf 855785095410728998) (lf 61029808365607) (lf 61029808365607)) (lf 3285391)) (node (node (lf 11476967587) (lf 119852807700532) (lf 11476967587) (lf 11476967587)) (node (lf 99740291233317385855918090) (lf 1130514567479771162) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2007219) (lf 1138728))) (node (node (node (lf 1368199) (lf 15436177510) (lf 1368199) (lf 1368199)) (node (lf 8707655931444491223180) (lf 119853881704506) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569875) (lf 936825693675814920) (lf 14698569875) (lf 14698569875)) (lf 3350935)) (node (node (lf 1450129) (lf 139646433312792) (lf 1450129) (lf 1450129)) (node (lf 9076626847213796245654) (lf 14227947604) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321435) (lf 828747003763834900) (lf 15101321435) (lf 15101321435)) (lf 3506491)) (node (node (lf 1279072873654468628) (lf 14227767336) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 14161584323) (lf 1130493675819008012) (lf 14161584323) (lf 14161584323)) (node (lf 6912811049) (lf 936859785516154954) (lf 6912811049) (lf 6912811049)) (lf 3416479)) (node (node (lf 125905692565637) (lf 116556286296116) (lf 125905692565637) (lf 125905692565637)) (node (lf 51132727140421) (lf 1130496976098770982) (lf 51132727140421) (lf 51132727140421)) (lf 2007269) (lf 1138740))) (node (node (node (lf 1400971) (lf 85769960259608) (lf 1400971) (lf 1400971)) (node (lf 35737416622125) (lf 116561118134336) (lf 35737416622125) (lf 35737416622125)) (node (lf 2023575) (lf 1071946878649925640) (lf 2023575) (lf 2023575)) (lf 3211535)) (node (node (lf 7748434236364146507923) (lf 100066027552796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684992669) (lf 126459138850916) (lf 12684992669) (lf 12684992669)) (node (lf 15101321437) (lf 882786895523250196) (lf 15101321437) (lf 15101321437)) (lf 3227975)) (node (node (lf 6375596059) (lf 11543150636) (lf 6375596059) (lf 6375596059)) (node (lf 125907571875973) (lf 1130494775867523092) (lf 125907571875973) (lf 125907571875973)) (lf 1941613) (lf 9328558104)) (node (node (lf 126455045701766) (lf 954863182198292534) (lf 126455045701766) (lf 126455045701766)) (node (lf 8707854109071898132620) (lf 1130511270018580522) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1040507) (lf 1144014369970962486))))))
set_option maxRecDepth 524288 in
private def p26393 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4bc0914e8581a6033c5944e83840e083459a4e81847608cc5e44e7d8c0e39f273fc7490cd939a602c820d1cd139f60ca82c9065539ee02b81249cf315cc5f74e2f80ae38ba73bc0d7016939d615681c905e939ce3b586d69ce30384737c50f035939b6304808107962db41f38c449cd708c45af4e69807201a2733c6070b9a17040c58ded05be0caa732cbef0a8e310a731c7590ced374e6e9828a9af30ad46ec4745975a151c5de46678b6a18346bc87448c73199c31c4e618bae199c6dc4e5f81ba3976024809a9cb70ad41954e598eb21ada718ce310d5d395e02c8e389cab19f43ab86749ca718245758a6b027624ba728c0370cba01b40f986690026194c37d838e9bbf106c6ef4e4f8826105c6214e278e0a197e05a865f0d0d197635586b30ca6197433487031c4d393632c8e4b8d0202d2724ce2304da18247128bb118022cec20b8aeb14d604fc723c0b50cfa1a0432986590cd21bfc713ce2700d9391605a838f0d02390e3a486fe9c831acc39587029c7f016402d8bec9c7b01dc13686091c7a10345818aeb14d6087c14586bd0ca619f435580b51c7204fc5d64e3d97e2311471c84170d66197438183909c7706c41164e39836e07ca71bc5471c29377e03d86091bbd38860b581a69c2b0d641c94e13805e08b26ebc05903e237640d8822d17ed302e03e8dd68d7f38547008de11bda1afc5fd4b698d1e048a4d3c0e501d637a45d846bf981630b470a8ded1c02181c0c5832706560ad416986bf16d1266e034800102451afe5ce823304e601dc02f86bf02f603ac4cd428d851a10345a7499b80ae033c119827300ee384c4cd80c9080a38ba4cdc6090c0e02f40d284f31856269c4cd84d31339384e04087c50ae6309235fc32d176e1b4c6f9801b005e05640f08bd1019e01047098087051219dc3ac86be981737b46054e198102106c0644e1580be38540de8e1903163882716ce2d016938d63a4868e9c671a3c718c7490d0138b63418e2b9b32048a710c0d91c2a01ec708805f185a181c193832b01920cb41698e091c4208bc7128e2b181638b45ce4e2f816a1a0432c868f024d38b602b84050b961704146841d09010a361368e23016a1a1414686c38cba1b0a715cb9d02f62eda714c17b02fe2e9a713c005071d389603a80771761388e06b80d3169d38860de804903c1385603d8e1100be30b4303818b064e0cac19682c705a603640648e091c2a38845fd8b9d18162edc139817b00ea101402b8dd501a62d0a710cc0b1c422f426e7c07b02d6373a710c23117f5387e3ab868a9c3b07644bf4dd19ba219a270dc05f1c330b1c0fe4e178e7e1a8270ac60706560b1c5e88e139816084c5a1494f8c0e087c4ab8593129d38460e2822c9c1f181c19c82c70649383615a832d1b45382e13480590c0e02d46ea8681065a196419286af056a07c26f1cde30d5538260b28df29b470a246d181f09c0f1d5c3554e059bea3802701c7590d3d380630a86111bff09841328df980fe37e26fec2651bf306fc116451387a2182430383eb07ce31246208c5300b610241aa83971bf2315421084f309ea144a6fdc7570df537e6204805b02fe37de05a86810e17196437f838c8cb71a7c32bc7590cfd001e0a2869f0d42195c32d867f0e1602d400383ba9beb062c303833f064d30b66f68c2c9be718246f8c07d02a537be303832a9b9717342e0805d00be0b7c6e54ded8c0e062c19d83269bd702d434086590d1e04926f4c1910da5379e078812c9bcb048c034868b1bc71d5c33446898eb21a226f0c07f0451377e1f383ca9bbb19743594ddb8d6602d432e86849baf18246eb41e99b0e31520f1c1e3003a07a2056c0af015a37660db81f09baf03e40ab4dd58512374e05a86bd1ba31d5c33e4dcf808e026a6e6c4151891372e30380c30655372602f8dc7837a07f26e2c4730239370e02f81bd03fd36de00f803303c1199e3b486670eb71d6c30646d38c12199603e81568cc30bd436b86d90cce198436286d3055a082c15f41c99b6e1b5a0e3c1c7039217522fdc4670e3617ec33287529b830d9c2014dbf8276057a6dcc5e50d9136be6d786d68d8f1d7c36344f98c1a13e46dc875c9b7b070401a46eb8cce1baa6ddc5ed0c711b463b586d09b731d7c39746c98bfe18e2331c6c90662198c3774db78ed61b126dac2af038718340e186c89b67175c2fd46a78d4e1c663a887188d33199434c4db18e2a1c7e3b5871e9b5f1dac3a54dad8d4e36ae3a886c89b530bf4315444b8e9e1d443984441888202f422542478bda0c2c15f4227837e091c1134da781ea045a6d2c0f1022d368e35587570d793686303864b1b3f0bec3154d9d817a031c0d44d9b8e02366639f86909b2f0304062803483871d443b041c18382070c2ea4d95884a03226c9c4c707fd36460788118835f131c20141ab835e02ec0d54d8f8c0e29ca6c6c0df1b170d2414d4513871a10c437d87570e191436289850d0c5536265a5849316a113fe0c681a70352193427f862a9b0702041ae8d829b0f06346c2c505083a13ca6c1c3e508360f1a6c0c58f0b9616f46bfc4cf05fe18aa6bec4ad0c060ed42c18d7b892e183438f8d798ed61d6a6bbc1c5044d35d6263862a9ae71d2c6b8c76b0ed135be2eb8d6d8bd217ea22ac45308aa00d26b5c58512e935a630282a5060a0bca102c1c50409) (q (ReplayFast.packedGroup 6 0x5241dc82249d9317042e58189031a1202763c2190742391e02a8e469d8b389c1c845fb86a60d742fd838c96d31d245b44e4f9c9e31242078c4e9d8719f405a4ebb9bbe30ca759cdd104d62ff2757ce25176206dc6ed4eab9d5609dc13c8be89d572fd413a8c389ceb18243038bfd180618cc2498aec85770aec15b86669bb7376c0f94e5d8ae62ff272ac1b705e208bc1104a8989a238c2511c6090c0e288c182830b14c928363048607141a2a241888a3c9c6317042e584809c57013408b4e1b80aa082401d80689bf30bc418b4def818e3a5a6f4ce7f0d81379660489cb17b9374613882671819373601b803916c23aac5bf4bd184f230225e6c53503fd266e02a899b0e561acc0f8800f000637924cdc0550ce21a4c4cd4bc9883237325c9ce3103ed288e304860714460c245004b7d865a08bc14a4b7b8c0e3aca32bc015016a195c32a4b79979a37e45fb4b0d961a2f124e5c1bf13952c361788c088d4705f403a86a295231ba43824a3f80f6090c11446a3862e050c373872b0d4528ce72a80b4945301241248a25837e078250fc67f0169196e17880b50cb6050a507cbf705e230324fac07f1c2127a63908332939701fc120822a938306f470d492180aa033449049b1825e2e1a490c08700d6237e73f8678910f0bc411046d78c0e237a0a9c2470fea054c605807d0c2a17342e08611030e382470289b105b9054e4e0892117a21fd4605892113822e4c03e8609030e054c0b18b7d025e1fd40c38eb5179222644438eaf0dad27063fa82471382078460585cd0b8200bc0de8de905c5270603e86090036061c0ab49b185c638446c682609243085c4ba46d98ebe1b6246fc191064d22de05d829a8feb2cc44ba87f511423af445082470b9a170445b834905b922de45082470b9a170445b88c786920b6a2dcc0db0b7122de12382cb176d22ae374867a9143037c14d487b80f6036c1278e5c90d337d45d947218e9e1bba32fc65f0e251b5e2fe860711be22ac45b83091c551b5636a8107021a248236ac8c7021e21ea2fdc39b177516e61278298862718343a6875f0eb9091e18986d7048e29bc36a85b916f6302c0c386d316f200bc15c88688b7329bc12386d5152228fc4ba85fb1816061c369802f0b721c841a48b43025e2e72390c8a1165e1c845cc48a1825e0ae40fe8b388fe702d46e8806a86270c4c36b824714de1b545488a3f12ea1fcc5bd81870da600bc5c3834917060834434c1fd16fd1fce1238a6f0b720c4c36a8a91147e25d40978b9d06921fcc3fac21917651fce60581870da62e640178721841a07f45ca4313848e29bc3038a33062a0c4c3fb8609143e1fd45488a3f1662302c0c386d31c122cbc0a980e51652068c51284d316862d441a484f3167e10140678e2e8daf18242fd807d01e6058c0aa46d58c0e21a418887f28bf70ba45db45b98c0e228418888de8897062409642e58bae113425585fa857f112c27b424792ea091c15f8bb9183e0b941a489c10c2a184460686d5030e38245e9826503aa263215fc607064a3acc19d8bb6848f16e412382bf0dae0cec50746d793d216e615f89b116360afc4ba85b90b9217f430882a105ea1b5c3b586c5055a073c0ec852d14510afe12385fd0c0e0a9415f81cf0e420c9458d8e7513951c8639089e9183d27ce0c58df51bd23824017801b1c0207824f4cdef03222eda390c33b057e2ee436a834918191b5603e86150c12184413d818702ae3824017801b03c208b413046618ebe1c8215fc9f50bda0a944ba85fd0cc2177417a86d70db61dac3a886c50daa0ab415f820905d22d0a330c9f513e617b44ba85fd0cc216e42e486110ac614b44f446618bae0a9433049f5854a25d42fe8607161a175c2f4866113e9091e303832d064a28c458585fd054a0bd436d87510daa1b5c3b586c5163625d475d8247040e0ab44f8474f8ea21d3a760c68501693afe5dc8c0b173d2e765ce8eb998162eda38bc75f0e2d363e2ee82a1055d2a461968a911d72363a51fca91147d3af619c8bb69523181c75e830506222a4275ec60714660c245074ebb9d520cbc375c6eb0dad3ae61858a028b3b38e429a859c9d6f0a841564eb580fa08a2759c19106553ac60d8822a9d5f086c1a48e090cb22d9c11a8bcc9817063c6054eab80fa18247554ead80fa182401b803916d62e24755c0f302d20552754c2a506220bd26e7c0d91b9d3a9e3038d89883e168a3b4c76b0ed236e23d4c7a9127d250e5d88573177d1ea613d87a90d7e37b44a147a99bda3a9c3d4894397ce08345a1493b9b122cc23d4cde1031617042e68607065637b475382df1816389474e8327065a18244a1893912761ea42d184050846107c21284d91baa035c6288c4b09262f0226cc13f09b22f0a753c60703160cac16985c10b963a962408ea38c0e3a8621285a29d3f107c0644e9d84ce09a45ef49a780ae301c4d38183024d3a6e1ac80149d33084c5e34e978c0e168a74ac0f31bd138ae2ee8e2a9d03181c2cf4e6b818e168a715c2a11ce9165671580590d061ac405a859503f119667408e6b16c5194e02c826d016a1a0432c86af0cfa194c35e8e949c1701fc114822d045e06c47054e958c0e376415a8325065a0a3a749c1b70a8e07e2748c0591bb207dc2a38c009d1f02d4746ce311bb13a2e3a486ae9d132e5c5c08b3b1d0f) (ReplayFast.packedGroup 6 0x181c49a42ef80aa2fd46248c1b1882083401e839b00d9023615d808100422f240bf807500aa1824246808d00be27d46008bd1016a0bbc6c1841b17fe3b541e742ef8922124c4fa8c090c66181c53b89f5180a0e7c5e4807502fe01545e880b50d021d2437f867d0eae1c346048633163217f430382ef1e2a14f42a185b50e8e1d0c39e8b0b0866160c2bd448d81023b2406580d3019a0354777822d004a032420d8c17147e2dca046c02106063aac30482bb01022f240bf807500aa181c05a867d0eae19d424686330a2608a41168033037e0f3c1e6841b011a2f7609d8a76903300dc045408d87a208bc02a80b50cfa1d5c33a8607011a205c04c8934902f2dcc5b08b6d16be0e7c2a382091c8d144e3198021179201d40bf83031d56015405a86810e921bfc33e87570cea170430482bb0b92154c040860718022f7c2a38a6d02763c546028eef083600dc76e8088891b020403a8ec90c123024114822d045e00cc0df83cd17ba0f44289803b01162dda15dcf190042124c627848d09222f240bf80751d92015478e8c0304e63c9440b8c33103202d433f86810d061d643a4873f0d6e1abc3728f1f057520660698e9a902f300c30382f10c66206440b8f2781c20322792c0210926313c78e8c0304e62f240bf807500aa02f479280b501a6304c14d834918493c960108493189e3c7460182731e323b2430386810e921abc7378c3306560c9c15a8f1b1e3e2fba737c6830e7e1b9405e8c4f04e605fc178863306320cb47374f23817a0a6a78ec0210926313c5e4817f00ea3c7406980cd182628fc5b74f21841a194a78cc493189603540108c4f091a12445e4817f00ea015478e8c0304e602d433f86810d061d643a4873f0d6e1abc37282bb1e3230cc78fcdf50d7d15c63198a76857709cc764860717de0aec619832b064e0ad478d42bb97de06dc1398b1f02fe01d42fe82f10c660884112831b0b0a15c415d4f1d80aa01fc708822d17de06c40df827717ae08247328dda9e3701546ec820d184a0ce46094f19989e0bc4789c6330c0e29da010cf0b1d4e0082788c0d3081e3b1a010c6070042168a09ec40700aa0d6409e465180aa04f61cf838e804300846268c510182311c1ac839f1e2630dc09e8c070ca23c267888e289d1f3764783865c8ca3181c1cf8021189a0d6420380550ca23c22615c33918551946626840701aa01d402a86ff0e921a0405a82671e1d04f6764860706560ad462880d500ea0154708822d17e606c40df8bdb041200ec03686690eae194400a813d1d1d3c4e0108c47073e0d64060840701aa01d402a860702fa3bec6038271016a1a043a486ff1e130e3c783c5350b3d3bee02a8e11045a2fcc0df82751df62f6a780c0d3019a2d9a77ccef901693b9638684328043181c2d18021092617042e584231e12120274dcdf5182500863038d890041050603f822d004a3c1a010c6071e1a05041388f13092605fc010807500aa181c7728c4b01d6035420580b50cfa19fc34087570eb21d24386869f0d6e1bfc0a18f191896102c06a80c1018a02f4621839f179a3c041104141892605fc03a860902823a6c0408423004e0f3a789c6071b123c4a783c6150c2201fc114822d019206fc7834f1380ba00843038e9b04e23c34249817f00ea01543038c4b01aa102c05a86810e921bfc7898f198b4e14d46218f1788163c5602a839f07213c4e03a8493189603540bf8055081602d434087490dfe19fc3ac86b70d3e19f43ab870d00ba030405e8c43073e2f341108f0102863c0e008838c979b01540d88013036e0e3c5e68bee9e0305643098611045e3c0404d80a100960fe2780cc4b0816184c303861107fe2dbc0428a5309a610c274dc49302fe01d40a08f051e0230020a0cc4b08163bf46214021827e05040108e9b186e37b46154ed1804e0322010cf0b0042124c6198ded18490086249860905e23c0c0128021004e03141168ed09e2339f46154e8f98a201d42038f11180e09bc7474f1198a2101c03a8e0b1e1f37d460c4e9b80ea181c1788c0700fe3844782822d17e631340d881bf04ea2f6c01d8e9b1b12314274dc05501aa101c05a867f0eb2195474d8c469e1b108c2d14f0b88463a5a784cc331cfa3092781c49305e23c0c6008f0518853c1e06e82649e0b01fc11680330c12108c1e74f0385e204fc7538f01882a124c03a8ec90c2618243088efd0102108c1e583cf06ba100c77fc0d901913bf602a8c03189601fc70880d5045a0e7c5f781bf04ea2f5c77dc0b5041200ec77cc6811cfe01b277bce9718913bd628784489de72dd46ef8c509de32ddc6ef8c529d7730dc61a8b6b09263aea777cc0716c630142498ddf18053bb65d48c3901d63bae17881489dd3383c5fd4ee78d0e02d2766c4af05e217f43038573092612547658a73044608941de8b230c5e3b32772cba709262e8a771cbd117fa09cc61c4c2f879e3b541ae8c2e9dc318cc26e4edf88e6122276ec3d107953b6e0978124862f080c14a82b5065a0c5a5bec055016a1a0c39f86e50d021d2437f867f0eb21adc1cd8355071e14d40ff820303620ad41108b7d062d3b660a98ed792862f121e0c57307812f461388bd09dab1a043a486ff06a600cc02a839b179a0e3a769c2b503f93b461e78c029d9f383c6154ecd837606e42c486669d9709c417880110026))) (q (q (ReplayFast.packedGroup 6 0x4e603f807500aa02d44e58a3f045208b411781b10272310c33f87590caa19f43ab867500ea01545ea8b6d00760aea09cc07500aa02d433f87590caa19f43ab867516be00ec61f8bef16c20d6409c4c3f80aa151c1048dda96bf19fc3ac86550cfa1d5c33a807500aa2f5c5af8359006e04e609c8086985709e403a817d00aa02d434087490dfe300c5ef8c0100aa38da5edc0211d4618243038c4f17b6101c5ffcd8718a52f6e604807f1c220c0c755817d00ea015405a86810e921bfc6248b759d921824303835916ea0e7c6c28c5296eb01541c64b238d021d243578c0900fe38445fa83031d563b2402a8de5041206cc11681f1004a00bc15a82b9025a2ea258cc2b9133529de53b8c43080e3a9c6224a77881e10247538c4a94db09ac13a8be292af01545f68c01182201fc116820d036207ca29fc50118090c667538efc847b03ac046c2b91c5d0086010808d047a311c18c8a6d091a30dc784851398aa14fc139841700ea01540db85130a8e255c6ed448d94da01d40be82f1091929b606680d51de5123662a8273188e105c2468c191d8e205e3038a770b2629ba246c81718aa311c20b827300aa02d433e87570d021d2437f848d00be1a0c39f86e50cfe1d6435b870d1d9224d46288a6d0ca214d40ff820303620ad41128593063529b6040860906a625de1e6865387a210ca246cc55188e105c02a8bf30a8e0e4218cc021011a315411e8c47082e020403a8c071c222fcc13b8547091a0c6461b817d0ca51236246823c8ca702047088bf3102e311c3298e4712af083460c48178c12311c1cd839f187e360c6284653988e02047648efb126a0e7c628423d8042023462a8c4d047a034c0668c1916ea37d461b8a3f180e15162b982f114dd13662a38a68847b00840468c55189a104c11e8c370632301c2b984d90a7f2fcc76786be89b300840468c550632301c03a81350c0e144c60c820d12ee194c26c89508a273b243038c2b064d0c6676480550c0e01fc7088de117e608b41958327045e09dc0d881bf056a0cb45ed820903e21aac3ab86bd05123c3a11ec021011a3154209807500aa05f413c80b50cfe1d6434f86b70e0e08f44fa8c070ae60bc47668225001e050a11ec021011a3154209807502fa015413c80b50cfe1d6435b8bf3047a301c2b982f1036e089211ec08d17e6008462a841300ea05f402a8279016a123c24a83191832083411e42b78a8e0e4a11ec07f04f202d434087490d5e2c8c2fe8dd3045e08ac0d881bf1bb607c45ed85450a7e0adc11e8666863301fc33f87590caa19f43ab8675011a01d402a8a3f045208b45ba822f036200dc15dc819010e0ecc09cc1390029023601082bb011a144c18c8817019a035478f8eba902f023401082bb0a260c642da827301022f240bf807500aa182405a867d0d021d5c3a486750e1a1bfc40b86bf181a30c42488c3514da3aea2b8c2330ae1205e0108bc900ea05fc04682bb0a260c642da827300aa02d434087490dfe19f43ab870d1d9224d44ab88170923020402a849092af30d47078c28916302d433e87570e1a1a043a486ff01021246304839f08660f441c6835307990c660bf807505e20c6406680d51de218cc303895700c222c218cc27104360c647898bc904e2015405a86810e921bfc33e87570e1a19d43038c4918362c642488a76963302043048ef118a629b6119841b0ae33b7440c43199792015405a86830e7e1b942b8863306360c6415a832d00be1854308829b01b6371c13182968ae33b2449a8bc900aa02d4341873f0dca1a043a486ff0cfa1d5c386805f1892314c248831b056a15c429a82028ae3015405a86810e921bfc78b4513857615c453680d3019a035475d8df50a2529b604680210ae216d41398609057602045e4817f00ea3b2402a80b50d021d243578b1917fe394c536841b079e009c7934e53979201d40bf85b504e6015405a86810e921bfc72985471e2d394e5f48e4d9bda2f9a5ffc5b518622fb47908c10963300845e4807502fe02342b885b504e6015405a86810e921abc15d8ec9126a2ffc03a817f04e6015405a8b1917b930e661883270672308a5ffca6d18892c6658c881697bb3b24303874797d21d1c1934b198d021d2437f85471e2924d60408609126929b61398ec900aa181c5f88c35036e151c19582b503f1205e6fa8c308ae3008415d808d02fe01d430382f10ae2205a4d3c35d01b6100a40bc817019a0354778481797ea06dc13885c10c1217242a980811792015405a867d0cfe1a0434187570eb21d2439f86690e1a1adc37f86e50442205c60d82ef04660d745bb83eb0799205e3048c4901022f2476488170922314c49ac41b01c63b441e7449180aa0e7c24848178c0e29b418d81ed12ad1246040860909a60e34218835307a20f32046cec90b82181c2e5808d092227d45fe853d86560b4c24044918a7a008404685b505763b24303848d09223aac1368277064e2f8c3a3c33917cd12463048081045a00cc1e683d1079e106c0df8229045e17042e48553179205fc03a8055016a19f43ab86750e1a206440b83eb013212442698e53086a2fc42a38c448b6b30b461c453d811a0aec0108bc902fe01d402a8c0917be2ff413b848d1c9a1a3c764860706560ad44d38b971cfa2fea289cf011bbe305a248c6130c0e1844201809917ba) (ReplayFast.packedGroup 6 0x322585c4170c12181c76484f300aa0e4c2a38b5e8e8f105c31cc22307210f1620b86090cfa1a043ab87490e1a1bfc218838d07220f441a983c51cc9150e1cf81b502723a5c2da84170c1200843038ec909e613d402a8359071a088e37d87570e1a10da09cc1b5004217242e08607084a16d409c8c310446304435f8bed091f154c10683d792e225d42c9897a84473b2430381b5187204e60da8021084a16d420e85c90b8204e461a8223182e1afc5f885530a8e08344b842239d92181c0da8021083a04e461a8327067230a209cc1b5004210942da8421080a134403a80550bfa181c1cf813904e6088c3a386bf18662c6c247857314de2c2c09f80b50cfa1a043ab87490e1a1bfc219813d07ae150c31c47478042109420e8223036a16d409c8273073e10842028075026a01542e485c10aa61d1c2b9870b016a04fc537474780aa304c5f78e65041a38f2385c6810e921bfc35cc39f00aa2c52111c1b5004210843a382231866383c612422397d61d1c0da8021084a16d409c8273073e101405e80c500ea01541ac8573044607fc0d882250e161ae2111c535027a1bf414c8759045e1adc1114beb804210840da8beb17ff37d46194beb880a01d40da8021084a16d409c827300aa04fc5eec0b50d021d2437f839f162b0d641c64747836a008409c84211d92181c58a874718660c9c19c8c248e8f008421285c10b92154c0da85b51d92181c2b98a690a8e1d1a58ac1b5004210942da813904e6108420280751d920154303813f016a1a043a486ff0d5e2f740db8547027a07e472d8c328273008421281b502722c544fa86bf17f92c560108425083a04e41cf81b50b6a108420280c1026a17242e08553149a08a41178a53027e205c5354a53949e01d402a8beb18262fbc1068dd2949f09b413b8be2949b01545fb8bdf041a151c7244139836a04e44fa8ee917f904e60da8021084a16d4210841d0b9217042a981391d9a29345278a3f1bea2ff2527c1b51bea2daa526c6130c22020c1ec83ff0c0e293c5298593149904e60da840500ea3b24303813f02762c540dd8139147e2ff4193833917f504e60da8021084a16d4210840516c604e45b04b15836a008421285b5084210146018bef027309dc09c41bb806e0d641ec80890cf21d2437f8dc6836b00843048607037603540da8b1497b7107462241b580423b243048607036a2f3628184f2963f017c06441b5804210840da4b178c12181c6c38c16962718243038d8712a32dcc51f8c04876f302451f8b76836b06ec06a80cd01a6029c0108055083a38dc6258c1716e60d6451f8c0505e215cc0da87590dfa0e340328950836b1a7c35b8707036906ee0dd83b7162600842108e970c12181c624840d162b361c6224b13876e00840dd841708122c4c2108e9696271824010860717fd0ede30480210c0e3b240dd842109e613d404083cf06ba0d4c1e583d117b609c40be807500aa02d433e86810eae1d2433a870d0dfe0edc61d803d0ada30443178e6d0466022a317c3a5086115b60408609079e0d7401383cb0c2224d406480db035d0ef611e847d17410ede02a8dc7071a0e6c2808c3c837700840dd83bd18862f6c0dd82f1076e29ba1dec6090c0e3b2420284f3081e10241de41bb97b609c40be807500aa02d433f87590d3e1adc38381bb0ada06d4621456d837615b4010423d82fa01d411e456d9dee0d6e2128c4883772f6c138807502fa015405a86810e921bfc33f87590e0e1adc34f82f10042134476486090bfa181c75d81b5163e06ec279849506b60e3224ac39f077b1404625435b8d6e1a7c03a801100260d6c0a18225095e15b46bd41bb97b609c403a817d00aa02d433f87590d3e1adc3838ebb036a2c7c58b805f0d021d2437f867d0eae1c34178802109a21074625839f179a089440b838f08660d6c6be41b9817a0a620dac2f104e205f403a85fd0c0e12542478ecb0ae60ef4112880d044629cc1e88589001e06d40dd81b9045e18bc0a18159010a199c5898b150092028a58bcebb0b222f6c138807502fa015405a867f0eb21c1c35b869f05e217242e08553162e3b367328a6a962f16442e085c90aa60bc4138817d00ea17f424a848f1d9615cc1de822514d2088c2c481b7037606e42a18b170ccd3aee01086071d763a846274ebb97b609c403a817d00aa02d434087490dfe19fc3ac86b70d3e00847658dc71d373b2402a86090c0e38dc27983930a6a169c73ec50118a538de20e842518a5371e02a8e3697b705f401080750c122f6c0408421079e00cc6e3822d1802105c7858c089b8f18242108081079e00cc1168609084202041e7835300aa300473e86ff0e921a0405a8f0b17a12f6e0108ea31c9e2f6c13c817d004201d402a80b50d021d2437f8dc713ea300c6008e5393ea01541ac8e531cfb3b2402a86090c0e13cc1c6839f0a7d394e20e8c051c6f0e7c1c64dc797b609e40be8c2b0272371c0be807517da09e402a80b500fe08a4117867d0eae1af413c8c111bcb08341454dc784f201d40be8055016a1a043a486af0dfe2fac5f78e65182608340f9801307252fae03a8055016a0d6415b82bb17c52d7e2808bf0857701fc33f87590caa19f43ab866900ea0154116801d005e06c40df8bc70076084c00a806d01d20e6c5bf8dc517d50ade1ac8055016a1a043a486ff056d)) (q (ReplayFast.packedGroup 6 0x8403a80550c1217f4303842508462f5c5c98c31163a30046238c4305e209c452f8a65016a15bc2ba86310cfe1d6434f86b70e0e051c0a48ecb077b0ef41dd4bd782fa05fc61b4b9380ea01545eb80b517262fec1388c1e97f705744fa8b9317f52f5e5c98423073e06d460f4b93817a362a09ccf070d021d2437f867f0eb21a7c09e8651027230ca18ccb93016905766fa815c844709bc6ec415d82ba00841118e97063230c2426cc33109a0322333c4bb0ccd2136304807f1cba213218cc5b517d218242e485c10631088e111815d186a2fa401086090b92170420f8c310aa615042da415d844600840ae840517ae3a5c61285018c1210143038ec90a01309630484050c0e3b2427984171cf92f5e42a8bc918aa105c6be4855880a3a5a0aec15d044621540be807500aa3b2474b8eab016a1a043a486ff17ae2c2c30486070a0313cc2808c4497af18243038ec91cfa13ca42ac0210c1217242e0841d084a38dc5ed8bf10633154c2a0415d8446008476486090c0e0c6474b815d17e62fc45fa863301c621545eac857019105760be807500aa0c6474b8eab016a3aac01086090b9217042a98d7d02ba15062a38aea82bb19fc3ac86b70d3e05f401080750c1217f43038c55164a2c8c17881b714be29940a381490442297431880e901de03b411785850a82199c5c8815d1b9e2dda18cc22306323aac5ea817d00ea015405a86830e7e1ca401085c90b82154c61c817d00ea015405a86810e921abc06080210c12181c5eb854714ba2bb417883110c66301c71d81f897af05f403a8055016a19fc3ac87070d6e1a7c0108ec90c1217f43038c55164a314c591841b1cde0bc47658a5f16db29940a38149077615bc2ba8631077b12ec07780ed0ccd0c660be822300ea0154211841f18962fc4622835904ea02d434087490dfe0e4c3038f0684470efc1de8be906323b24304860716da13cc74b84f518620e7c11186b896db008403a8425084230c42da8c330a8e0d6409e8c3b0dfa22ae3ac8706877b0ef41dfc4050812103477b43bd86320efc74b8eab0779205e03f80c8877b3a5c03a817d00aa02d434087490dfe1ae41de8bec8e0b02041e546b980aa0e7c38243bf82fa0c6403a8055084a108475580b50d021d2437f83bf17da1ae45f743bf80ea05f402a80b50cfe1d6438386b70cfa1d5c33a84210182008440b839f06b6310c45583bf077615cc0028b6c902f01d40be8055016a19fc3ac87070d6e1a7c33e87570cd21094210802117ae310c455881707752f5e03a817d00aa02d434087490dfe19fc3ac869f00422f5c1788f0302912f5e03a817d00aa02d434087490dfe2c8c61585471396391c09e820917ad0c6618c8c251861372e2058c46984b309418c80211d2e35f26e3c0df019135f63048607188e31243198af29af7015405a867d0eae19a403680031bb530f606f81a8984b0c646128c3087ab0f543334c3b87820eec5fe83d9147e2daa612c31900aa00846128bd498732fcc7708bf497ab00843048607188e2fb4624863314ca0bc460089cb17aa08244b34c2582fa101406080750846310c5f68275016a19f433f87570eb219d434f86b70e0e22ac1dd80051d962db66008a3f04522db4117808a915709d405e80c100ea0f441e983d918762db451f804b1802395404f481782fa01d402a80051d9601b4600820913962f5218cc07500aa10241cf83191d2e3aac4558c3702fe205a455c3191d2e3aac1cf840900ea01540be8817816a1a043a486ff0e0b0e341c8835306b22d7c7328c4e86330e7c204807500aa0c6461b8be902fe1c142da8eab0a8e3b12382c409004201d402a8607084630cc1ac87050e8f3c1c09e47058dfa1bfc3ac87490e0e1a041dd80b507b209bc2a1cb6b147e2ff218cc409085201d402a817d06323aac21380b50d021d2437f867f0eb21a7c33e87570e1a05f405e80c1073e102401080751d920154304838d06a600441e6814507a2056421884f503510c66211817d01820e7c204807500aa06d405a827104ea0c645ef8359147e08a41c68b61045e1c141ec88ab103106d602a867f0d021d643a4869f0dfe0e3409cc17d004201d4008835902920bc418c4021804206d409c80d301aa1a1c6fa8b16878b3a5c2da413982720f1474b87470d7e150a3a3cdf50a850f161e280211d9206d440b85b50a861d1c247c5c90b82181c5f6848f18211d1e30385cd0b820c9c195833908fa0b7a2a1c3c5036a30c21e2c0210c12181c764813909e606d42a183c5184a3a5c35f8746984b0f142a18139036a008403a80550c12181c40b85b5082e2c2c52786ff0e921a0405a813f1b0e17042e4855317e2151c53546878c12181c34348178c0e04e42d147478a0230d2343cd8718690f162a186090042181c764813909e613d40da807500aa10241cf83c513ea3a5c2da86bf17fa09cc21b87110e261d2437486ff0d0e0e4405a813f102d0f161cf84090a86182401086071d9204e427984f5036a01d402a8e970b6a293c3a3813f016a1c2c1e24747902e1d1a2a1c021036a150c5f54bff85a60caa29fc9f50c12181c29f84f28a873b2430480210c0e04e4279856d036a150c5ff46398a6a18e25f5c6090c0e361c6fa8c349617105c30486071d9213cc02a8b0b06a60d645af8e65092a0e425afc609163702041e74b159b96) (ReplayFast.packedGroup 6 0x2ffc7144139884a057476485c10c0e172c29e8423026e01d402a8139084605744fa839f0369057601085c90b8205742a984270e1705f42da86fb8c12181c5798aef0b262baa213c13702ba1bec03a8ec900aa181c05a84270d021d24357870b065630b415a8e931c991c2e09b815d0df6109c10d807500aa02d42e085c90aa60e7c0108977141e21345f98be917ea1084178870b1d99283e2e085c90aa618245f18a0f1836151c52e4977843604dc37d80210e8e21345f4853f17e9213603a8055016a19fc3ac869f0cfa1d5c3348021026a08346bd806d0a8e00042da8b0d02911d1e606853f18351bee7558a4f1859109e09b80c1026a10a41cf815d0df608a4116822f006601d402a80b50cfa1a043ab87490e1a1bfc3a3842714a62dd46274747873e18244bb46fb8b8217242a98a4d181105761cf81371d920154303842502ba02bc0bf8bd717e63064193832b041a0cb415a86671d1e301a333c0c1045a08a40d8822f1b45057609b86670436057474e826f17c505763338ec90c0e057419582b5064e108c03a8055016a1a043a486af0df63c6c5f746fb80ea01545ee46678c0e057421180c1073e04dc03a80550cce08b40df884d151209a45f78bc70076084c03686690eae1bec3a34a89826e01545f18c1316f20d6401d820900da291e33487570df60e32426c0c1073e3b243038327065a199c114822f0846015405a86810e921bfc357884d1d02375429a820d027a2fba426cec90c0e0cac15a80c117c62de41048dd68ccf181c5fb8bdf04d208347838d7a8adb0bc44a6415d884603041cf813700ea0154333856d045a06fc0ae8be9181a2f4c134820d00763be20aec39f026e01d402a8a6d02b9199e211813700ea015409cc6071ba204e405a456d884606d609b807500aa2fdc5fe826b02bb06d405a41379d9204dc202815d0ada3a5c5e48501188d15b60ae8405081e10540dd89351d2e393a0ddc6090c0e3144625856d09e5057620286090c0e10242038dcb09e615b46214137826e05740be8df517d62f5a0aecdf5037604dc0ae89f500be008476488571d2e21346158667148d213661a85b501c624d442646678c120bc429f88090ccd291e304860718122ff4602863301c62f5242bcbdb1802144c6188c470a7f182430382f10c662992289cc49083e31120ddc13702ba27d403a8ec90c0e06ec19582b505a6215c74b8c2d148e03ac54485130a7e09cc717485783760574764860706560b4c09b89f5004201d402a83bd185a2a24289841d08423014625827310ad125624a80b4948f06ec0ae8ec90c0e0cac169813713ea008403a8055174a2e5c49a82731746215e05a83c1092b22ac33f43bd8b82172c52341bb826e05744fa802100ea3b2402a86090c0e06ec74b8ee3016a19fc34087590e921c1c37f83bd10ae2fec24684f30ada307c24a835907823a6a42bc07500aa05744fa813703763a5c77180b500be008476486090c0e2c8c1788a65101218cc333c0c901c6314a0ddc13702ba27d403a805503760c5c77180b50cce30d420e8c368ccf19fc3ac8707026e0c5c0ae89f5004201d4612848d083a108471b83c118950c5e212841f18a106ee09b815d13ea008403a8ec900aa06ec77180b50cfe1d643838317077b2ff461a85b5126a0f04619431780ea015405a867f0eb21c1c35b869f017a04dc0ae805f00423b2430485fd0c0e2c8c1788a5f14ca2df40a481470c6618c46208011001e03bc0768b2518a6360c1108e6f0b0a15d433383ba837701d430485fd0c0e108c20f8c4b186a2c84602835904e20bc405a8a5f14ca19fc2b785750c621d6434f870702920ef40a3413782ba017c01080751d92182418b885702fa37d406f80c900f602044048c3116d630cc09b81ba90af37d418b815d173e215c74b8c31185727d40108ec90c12181c62384f3189215b460082f114be2e4e2b98c4290af2e7c5c9885718612e7e18b815d13ea008403a8ec900aa1824303839f173e3a5c77180b50cfe1d643838bfb17fa16d461b83c109e615b46194bfb8d021d2437f867f0eb21c1c34f815d13ea008403a8ec900aa1824303848d09e615b41c68c1f00223baa246c02100ea3154603848d078231325cfc31702ba27d402f802100ea01543048b931dc602d433f87590e0e215c5fe85b5078230cc0408c2e90af0c5c0ae89f500be008409a8ec90c12181c06f80c91012215c3198b0c97273a5c18bcdf5062d0f061ac83c08a27144c6034a47884a120218bc317186205744fa831700421824372cc0105e2298218bcb9302ba008403a8055073e0c5c0be817b17ae16d45cf842118660d6461d87090e921bfc5fd431782ba27d45c98ee3004201d402a80b5148e19fc3ac8707062e30dc2da842118660d6461d431782ba27d45c98ee300ea015405a86830e7e1b9434087490dfe19fc3ac86b70d3e291c05e805f0042309417881490022003c32882210a6a08bc18b4c2593ea301c2108c1f8d021d2437f89f51ca6300a523c39f1726057403a8055016a1a043a486ff148e2a245fdcbfb183d291e03a8055016a19fc3ac869f08521344213839f017a03040ae805f004218243038b2305e229945be8a47028e05243198c4102b20394074835d17220f34027837902312c8e341873f0e5200847708b2297f7017c16582030a6a0e425c9c15d13ea)))) (q (q (ReplayFast.packedGroup 6 0x51e178894d01da00843048061115104de119898a81df288c50640ed81de18243038137179203b409c84171b0e311a09cc6090c0e07a2076c0ef179203b46298c51082e140209bc85501df04dc01083bf0272051c61686bf01de18242e485c10c0e259c4b185930aa6258215dc055041a199a0a3c607027203b4764832b077e051c13382bb1b120ad403a8bf105a62e94075817b1c5d0aee1df814704ce3b24303813906560ad4076807500aa08346ec86b30e561a1405a817f062e168a0a3c3bf01da04e475381419d92181c19582b5064e0cb402a8c0500fe38446f0822d17e208bc0d8820d04d2368a09cc021028e04e415d8c308273051c0a080ed0ada01d402a83bf026e04e44fa8eb3016a19fc3ac87070cfa1d5c33a80210c120bbc61a85b5078230cc0408ddf083615c45b542ef8a7a051a15dc2f1084d051e09c89f5180204e44fa80ed180a2ff40a08c090ada01d402a83bf026e3acc05a86830e7e1ca433f87590e0e008430486071b0e3b84246414181da15b403a8055077e04dc09c89f51d6602d433f87590d6e1a7c3038141028e30d420f85a70a6a3b1c618414781da008403a860905e220240a48147001e03a40ac8221045e08cc1188ea7171e2dcc5ec8e97009a02f404d414193ea181c602841f0b4e14d47638c00827303b42b683bf00ea015409c8eab016a19f433f86810eae1d643a486bd0d3e1adc3578141057630c401080ed0436215c755856d00ea18241788a5f0292003c11082331cda0bbc18cce7917e90bbe076856d00ea0084178814901ca1824403860714ca3b2402a820d1bb238e415a82ef025a3bb215dc141186205045f6814101da15b403a805502723aac05a867d0eae1af41df80210c12181c10682bb02ba31244b382ef8c12164c52f8309051d0aee0a08c0082bb01fc05a867d0eae1af418c8ddb056a06c4511822b045e0a220a0c0ed0ada01d402a81391d5602d434087490d5e19fc3ac86b70d3e19f43ab8669077e00842a0814102ba0bc45f485b5041a151c71c415d8b8217242a98137004201d4304860714be29944048149028e297400780e902b2164c1108b9105de08bc119804f16ee037404d414182723aac076856d077e01d402a814117d22ff42da820d00fe151c1ea4141804203b409c85410ada01d402a8eab016a1a0c39f87290d021d2437f83bf02822fd45ef815d16163b845f9415d88360aec1ac8bee8283008409b80ed027215042e085c90aa615b403a80551d5602d434087490d5e0efc764820d02ba0504304860718123a442a38a5d06222bb20aec02101da04e42a085c10b92154c2b6807500aa3aac05a867f0eb21c1c1df80c1083a106c318822d02ba08a2318cc09091a151c73a45418b8217242a9860917e21504629413981da04e42b6c17d0d0e2f5a09cc56d027204dc6e883bf004201d402a8609016a19fc3ac869f0d6e18c45f482f1101205240a3800f02b20884117823304622d8472f8bc68c631a043a486af083e0154303820d0b3904e61df80ed004218245f88139186915b63038d89077e03b45f88c05186a09d403f822d045205f40aec1b1045e05721dfc0ed026e008460b83bf0ada15d660886bf17c6306c30a86090b92170430885470aa62ba452e896104122de410d8573043e304c4cc8ddf04c115b61df830301da04dc60b8591083e0f121dfc137182204dc606817d00ea01541df8c1b04f202d434087490dfe19fc3ac870701da305c0108ec90c12181c2b689f517ee1d1c6c2848c8adb306c60b884d083a2c2a1dfc13701da3a9c60b40ed877e03b2247c2f10572280209cc20d0ad903be1068e4c81db04e409b80ed01de1afc2478c2c81df04e4010860901de27d43728c3081df03b409c802101dd0f566e98ddb045e3ac20aec07500aa02d434087490d5e00841068dd503e20ad451140ef8b9217042798c4881db04e4764860701da0cac07782c7184503be09b8c111d2e3b24303832b056a01d402a842517da311c106826902fe382c05a8e8d180103b609c8137004201d402a86090bfa181c0ae863913ea3a5c759842508462f5c58e8c43188e30c460080b505e219fc52f8a650eb215bc2ba86310d3e1adc3838ecb02920eec07780ed07a918e6303813902ba168c09b807500aa181c2128bd717da30c413a820d016a1a043a486af1e0e2fb402a8e3912ad057609b8c10827304dc01085c90b82057409c86bf185a13ce2a986fa8273057409c839f00423b2402a86090c0e1ae40be8bd70b6a13cc37d84f50c711ae60ae86b913ea3b8c0108139073e01d402a8609016a19f433f87570eb21c34383870b0b6a2ff41e0885108663b74619470b82ba1ae44fa8ee300ea015405a867d0eae1c340108139073e3b24385853d85e214f2385c6090c0e302457984370c6613d42798c068d73057409c802100ea01542e485c11d56154c35c870b01691ae634087490dfe1ae2426c5c10b92154c3048607181a2f8c60d8c19036b18cc2a38aec82bb3a5c09cc137004218240ae89f502721afc0da817d17ae16d45fe8421186615cc57741b5804204dc0ae89f502721afc771839f00ea01543048607016a1a043a486ff036a14f417885b515e62bbc2c983908a7b0084213c60914c106d6304860717fa30245798aef0c66164c603813d0842300a09cc15d1d92181c212813917ae) (q (ReplayFast.packedGroup 6 0x3acc5fb427380c210942a18021084a06ec20f848d080a01545d98bbf17822ef4135807917b901961ac8df680c300840a98ec900aa1824032806117723afc2da807d02ae3ab401880f3171204bc1a9807704e615cc61983cf1862101420d8421091a30d461b839f03061fca1a9c1e900c3019476486130c121844030835313ea13cc1db808d085202041e583cf134e2c7a1a9c35300c23b2427983c08a03182403e8ec902ae03cc0728c0b0042054c02a8079082615cc5ef8b81172e04bc15c81230d221cfc34180b5019a38245b1435380ca3aac03080211d920154304850101020f3c019803106a61b4c5e28bad0e8a105c1c987030e561acc116802100aa2ec41088e388a03018476480651d5613cc727802100aa2f145d68bbf011a151c1ac89cb07262eac38181b304121cac35981f289e71824279408d80423b62030c061011a031403289f5076e302c30480c107ab3b240ab802f0b9a17040fe8d8d05b90ede01081531d922f045e2893512850236010806106b603040a98ec90c1202342898bbd02ae00bc1168c010ae6310c49a8c4486b7030401081531d92182420e8e3708422f0462581570ae600bc1168c04811b170403080211d92172c1ad893501190d6e01081bb00ca3aac06081531d9218242e685c106b6302c0ab82e3005e0394079822d0aea03341db85410ae638245b743b78b8217242a98c070a020f521adc405018200840a98bc5175a2efc4a18079139628fc1168bab16ba06c40668c3e80c3101406280c100ca008476480550c120354030835b03760edc4fa8bd10782302c0ab802f01ca03cc6008ba1171601dc09780b50b2b07f434082b516d10ede010806106b606ec0328eab0b290d6e060802102a60d6c2108b93076d165606a840501823b2402a86090782302c0ab802f01ca03cc1168c0117da2e845c58077057204bc7164575880a00840a980550aea01dc05a86810e921a3c2ca857317de2e8c2b68b8c8b2b01545d48b910ada2fd22bac4050182015418b8bdf172e01e415c80b51c663a221e0c0211779018606280c100ca00840a98ec90c120f046058157005e03cc1168bd1063207fc29a8575084215c41cf80d5080a030402a8061062e2e8c5c68077007204bc3f9457580ca150c1e04319818218247648157005e08b407980e5181600840a985cd0b820b8c2a18421063215c60c08ba9174614fe2b98b9686332f4406a84050042054c02a853f0a0201dc05a86810e921a3c18c80550a8e2ea45c8856d85723a1a29fc5c10b92154c06a8405018201543038061189e2fbc18b8ba3171a06dc03b853e8a87302c71845419c122dda29fc2b9025e165451745019812151c5ef43d58c0e30245ef8b970c660ae451743c181aa1014010815300aa2f1413c83c113ea38944a18421037622c21e0c021178a09e41cf80d5080a054c5d685470782250c21080ec8783008402a89cb147e2eac5ae82091ca103b60108bc5175a151c2e085c90aa609e406a840500aa181c0dd8bc30c66218c05a86810e921bfc78a406580423b243048ea7091a01945dc8c3500fa055c0118dc700423afc5dc860900fa3b240ab80f3171204bc7568055080a108c6198c3106b20f02032c6070b463a9c01085c10b9610940768065011b02345e040ed804210940dd8405018a0304753848d1d92015430483b7177a01dc1388c0b02ae02d45d080e501e61a045c58749025e1a3c09183d505722fb2032c021084a108c2e085cb00ca2efc046cc0b0901019603289f5004210940dd8405018a0304753848d1d920154304808d1816055c01780e501e607fc29a813d00c21c04138873f172e2e043488eda811b01944fa8021084a06ec2028ea7091a2ec413880ec80cb008421281bb084610140608ea7091a3b24304806517de0c5c5df827500ee0232032c021084a06ec20280c11d9218240328157005e08b428082710a7b09d45ef450186b201e41cf8ea7091a01546fb4065804210940dd84051d4e12343038bad04ea0192279c07d02ae008c6e3448d80423b2406680d516e638245e044279db62e3a1eac0211d9201543048bbd1816055c5d0802f01ca03cc5c5812f1da6048a046cc0b02ae2e8c072808c877300845d88c0b172e182403e8ec902ae03cc5c0812f0072054c02a8423062e0edc1dc83c1873e291c03543bf9bf619a20f4c0211d9218245dc8bfd00fa07a21dbc0211d9218245de81e918010c5e0108ec90c122efc60181e99c26055a0ddc181030a2e9c6058bc281db181c032cf0700c3015403c8e2702790086764802101da032c06980d500c201947808c1700f615d40a3c41f1bda2c52032cdf500c303b406a80d3004207a40308065162e1d1c60c406580c23b2401080ed01a6033406a81e90376182449a81470b6a30cc2b9896300ea008407680a700c207a40a385b501aa3b2461880d3019a06ec49a8c3307821c243a486ff06b20154032838c85df2fa42da86090b9217042a98c310a8e2ba20a3c6090042051c030c02101da034c06a81e900c23c0458b8bf700f638444268c1080c3008407680cd01aa07a43048607076e2c4c2a182ef13ea301c31988d300c2259a177c0ed019a07a41db802103d217242e084f28377182460b8c3518a62544178853f14be31442b98c4b084206ea0f4cea701da035406680d30042182460b8c3512a2) (ReplayFast.packedGroup 6 0x2ac0308b50815700845a540619c7e101404680611c4a03b43ac867f0dfa1c9c05a84931c7e10147538021169e2d241ac80ab09b503b620280ad8e0e1adc34f8493004218242fe860716722d1458881b705e23b2c5b68224815710bc1c6408d80422cea030c06104e209bc5f440618a7a2ff2010c0611bea0234010814100c1023603080211d9227d404683151c12380405587a913e61962055c02100c20c5435f8ec9011a01f402f8df30c0e0c9c195819f0192109416980ab1732060c60c408d80c20084764860706560b4c4fa82b680430184139808d010203b405580a5015e01840108ec90c12181c5d68bb3015a2ec4193832b045a0cb415a803305760f3a056c0ed00422ecc5d6820d011a2ef405580b1014a02bc030815300aa17242e08f0b185a154c3a2894f127a38e4700865d1bbe0e7c5e0408d827203b405580a5015e01840108ec900aa181c5d68bb3041a023403f8de1045a08bc193832b03623832046c20d00422efc05580611d92181c0468bb106560ad405686b30b46167c395841f0a6a1c0c5e0813d177902ae03080ab0246049418a81419e161afa091c12300c1049609c80ab01da018401080550b9217045d68bbd176608341348249185a154c20b85471d5e1eec70540ab80c202ac091c1e91bea0eda055c061024a3b24303832b05a60c9c4fa805f0c12048c05982b700fa37cc74a8159062a1afc704819f1c0203240a383170156099c3d48b8102820ee413e812f110502ae055802102a62e0c5fb8b671822305c01c812f043a0e7c49043179732099c5cb42b78c0e02341de85a2824701840928ec90c0e0c9c02f80550c120adc03e8df302ae3a54072819f0192101409180b500ee01e418b412380c23b24303832b058e0ad402a86810e921a3c18c89b102450c660308ec90c0e0cac163802117390c566fa8060856f01840928ec90c0e0cac1638021176d049603085cd0b8204940f48c0b076e1b5c5bd833905bd07a60698061004221a2092c061024a07a4139cc0b1ccd07a60308ec90c0e0c9c0108bad04d23af45d94125824a04e66058e6700c104960768061060600845d98bbf175a04942028413078904961068021177e01e40308ec900aa181c05a8e0b0d022ec43a486af1af20caa076c06100423b242e685c10c0e0c9c19583391d720b7a030c0211d920154304806101da2ee475f807d1816055c1db802f00620394079812518660f3c1e68c31080a108c20d842107a207a41168ee3186e01dc0c183c10169049601080ed1d7e2ee4304807d1d92055c0798b89025e0394011802f00c20edc0a98079024a2fa44fa8bfd06a615cc2da82730272060c7518c368273015409c80b484e7103c618413980aa1652092c079004203b475f8bb90c1201f4764815701e62e240978df302b201841db8ead181a39a433587590cee04940c18c370d0e38245b583d90111049603080ed181a008475f8bb90c1201f4764815701e62e2409783b71cd219a43ab868b01ca015409240ed80c2008409c80ed13ea0d4c78583150c1202040108ec90b82172c13982b7177909ce30480811d9217042e5835b04e60c621e0c0550cfa1a043ab87490e1a1a3c1e0842717490f061cf84328633008402a831886b7008402a8c0b06332ecc7128bc501a6105c05a867d0d021d5c3a4870d0dfe0c642fd8b5e863300845e284171766034c20d8491178103b609c802101da0c560dd8421079503b60308a6d0c1204e404080211d9203b46088bbd17da034c6058157041a03cc24640ed80c204e430480811d9217042e580ed056f302c139c15700620f3c210848081db29b4124802100aa2f145d98bad0e8a105c069820d01da2d7c1ae8bbb073635ec32e800b03e503b6010841b084203b45e0424980423b2402a860708463c145af803106ba1b4c5dd8bb3177a2eb45d8803d0736034c106806d0cd21d5c355859c827300840a98273027227d40468c0b0ae20adc6218273027227d4046860900fa3b240ab80f301ca01841db8c0b17a2015403c82491c9e02d2124c02102a627d418c80550d021d2434782490ae60d6a124c6810e921a3c02a854082730adc1e08c0b027206045d0413980c209cc15b8eab0782182403e8ec902ae03cc1db8c0b027213cc608413984e63aac03082b707820c5412484110826101c09c8c5284933ad411780790c1201f4764815701e603946f98159076e302c02a80b50cfa1a043ab87490cea19a434785010a7e37345ca8b7f010e04bc5b0806904923a6229fc07900aa02d433e87570d7a08bc6f2450180aa2e645c1856d17c50c562808c48856f09cc030802102a60adc4fa808d18160edc2b88bd1011a182403e8ec902ae03cc0728c0b1c9e00840a98055062a01e405a86810e921a3c18c853f0ae6150676d8b908a7f01541adcedb17010c6629f8ba8862b01546018ba3171a01dc0978dea856f09cc03080211d560adc18a81bb07960c641ad431580c209cc75582b70c1201f4764815701e603940178c0b076e181c18a8bcd04e601847558543056d0c561168574856f17042e485531c9e00843038bc5177e2eb42a382b714d60c5458342b780f200845d980d3056d144e3198972891b2e842468b8a89e72fbc5d18b8d041a123615c812f13350f2e0108ec90c12181c5e681ba876f3b247048f0084e709cc74b43539ba2))) (q (q (ReplayFast.packedGroup 6 0x14962ec8524828701d40a141f180b207c2045c0730115051603a8144829301d40a4438f80b60e3a043c073010d0e3602d838c8727016c1c9439180b60e420fac05903e907e602c81f883e701640f941f780b207da093c057024d0eee03c83ba811301cc04442b18bba0ac2157c5dd055d0ace2ee82b288d7176c23544698bb611a2233c5db08cd0ab62ee82ac8adb17fc31a42f38c0a0bca24dc60309351266301849885f3181417c42f78c0a0bda17ac60505e911962ed84648a8b17fc31b45438ea21a5a213c75f084d15063af86a48a7f1d5c761453d8dea1bca299c6f50dc114c637a86ce8a5f1bd434d452d8e6a1cca295c7350e49140639a871a89e71cd435444db8e861cf226cc7430e6d135e3b5873a894b1ba439644a38dd21c4a250c6e90df1127e395874089231cac39c448f8e7e1ca200ac759002912363ac86f688eb1d9c306444b8eca1832213c75d0c190fe63b1860c87ab1d8430640158caa0052111c05904450f3e2ee8eb6879b01346d3422780fe089a1e3c081078d028e03d80a2813f01ec04f43cb8bbe14b20fec05f03f90f2604083c8878b02041e6420180be08020ffc05f03fd080e02f8202878301fc6bb422b80fe08aa1dec6070c8d0ee63038644876f181c320435b8c0e18fa1a9c6070c850c6e30484a08633182425143178c12129218ac609093d04b602e812c813b01ec04e409b80f6026a050c07b01410bbe2ef852a8577177c29942b78bbe14ba146c5df0a610a1e2f0847482a301f40a8414f80fa053a0aac07d02a908b603f822c840b017c102402180422d3a141c021169109f60108b2884e7192431542498b1618aa123c05d1bcd08a633687490d820a3a112c0d31cd1088606c807b013a026c0d382210b1e0bec12e422181b201ec04e809b0352069c2c782570c9a35d210ec05d089506d62c783f8827338bc09384d70d2604e418d419f831a140c0d4415788e2047a0a9c0e1088904e639586e6826f186c3148350824b03b40308607067222dc19340ef8cea02d63ab869c815b01cc067823b0082021a030c0ad00c200845a58b4500f2061c6f9816302b2382460580210c12181c59f8b2f1d0a2ca4596826b00ae060401f80ef010e19dc3ac867f036a02d45a784111b0e2d42077c021045e08cc75a8b3a815b02b402f8061181601f430483d4815b018403e8609030e055c017822d00c2302c2e685c105c600845a281871c1204d41238c0b015a03b60108b42815b0d2407780210c26184459c8b4b165e2cec15c83b50ae602b45a98ea707fd02b60a98a0880c30494076821d05e202b403089f5004218543048611167e04e409b8221129a28f4140898b168609740de819e84430084751893a826f018430a860f06a2067c00e8136827300845a5813916a504de4fa813701b201ec0108b3f00be18543048611033e06f459a825d0462026c4c581991b2a24ea0cfc05f0b82172c0fe82cb1d4904de0108b3f1696185430986090c0e18441308b29026e08cc6c3898d13160ffc0cf421d80c227d404640ad81be02b414d415d83120322056c02106922d0a055c1bd03c9018609280ed00422d2c03a817d00c229b405686090c0e02ac6c38221028e104c0ae81e9043a18243038d87044a03640c68503035908960108b4f0c26181c3088b2907fe0f6452883091595054e3038153061228620aec0ad02b9088630486071b0e29b40be8075065a051c209815d03d2087603f80211672388c02c80b5051a19f4117875704561af40df8e83051d05760a381398042151459d40ab80422d2c03080ad004202ac59c814703d2016409c802112762d4431986090c0e259c5148e828273104c0f48a6d02fa01d4010893b16a23a1405a86830e7e1ca477040ab815a02ac046412380fe18543088dfd045102b66f786110c2a0184056807f045208b40df826501b20094536817d00ea2154064841f084a38fc0f4807f045a06fc0108607167224ec7118e831e0e0572056c6071cd600845a58061027202340f482f10c12181c6c3806114da05f403a80211672048c49d8b5100b206dc20880ad0eb219fc35686e3016a08740778a3d056a0a1c6ec421d80ba0bc40be80750c120cb46fc82b5025a03940a486a10e7e1aec1108283129904de0108609127604dc59441e980422cfa0ddc683016904e60308138836b101c73b419f876a262209cca6d02fa01d40108b39169e2cec59f805901ae101c17881b7016a19fc3ac869f0d6e0884117823304622ca459a807b0092373c06c8b2d013603a40ac814280c300845a28061031a04e20a9c609140628041da89fc828f00845a9406180c204960108b3080c30184076c0211689018603a817d024a393c71f806100fe08b40128229045e28fc4e5813901da0506071813f883a032209cc1250b8217242a980210c12181c59c8b53169224ec0da8b50824b00845988021168a01d40928ea700c201fc114822f147e272c71f8a7701db00845a5802116722d3c59a8b2904ea01041ec80d11466022a030c5c90b82018409280ed02fa30cc5f48bfd0b6a15cc2a98c3105de151c09f8a68824b04945dc8ea3037504967518bd6824717342e082e30042182459c8b2f168a24ec2474061811a018405580ed9dae1fd2055c0210b92170459c8b4516962d4c17885730aa613645a440619d2e008459884250042) (ReplayFast.packedGroup 6 0x8dc17483130f4e0ecc420821f0b0a0a9403d8029003201fc25c82f919a2056c08c8cf0876720f411b83130f4e181425c85e90bae280438943798a021192189c1a310b508de3e487cf076608dc3bf85d70c0a0c4c3d184a91ada1d3421385850f490c4e3bf84f50bae181403d807d05fa13340bb810109fa12a418984cd018202dc040807b0afe16243eb840106f20ffa27ec5d70fb21f146b64237876608dc27e84a7096212a44cc883889fb175c302808100f61fc429684fd085235bc3a684270afe16243eb823f899e0ffa11bc2e9076617a42eb860500f601fc3d084b10f3636cc3a686c7084e0f3c11f823719a11e762c487d6876713d43ce82fd07651f3e0ac84f50f9d1fc62eb86050ea6112c6b787f68fdf04ec17a47eb897a20c23e7c0bf016e06a23e2c74d0d8e363a1bcc37908911e1e39d82ae8f07160c3e2473b8a621d546d946cb80f601fc130825b0b1a280a26cc4d90d95195e14f82ae876718142eb87f70f9e1fc43c187871b1e1cec29887eb08ea1dfc25487ee87630ec41d986568387070c1e74a3f8efe214250cc74d0d8e0f3a418c08100fa138418c473b8962175c22583d50a021cea3ebc58510611e1e03d807d020204340bb84cd0fd51dfe040807d097e28623bbc7770fae1dfc08787868faf042408387d68eef1ddc3cd810d0f4128f62268466945f119c514c2af144714c438e4a1988a20c5a341c64b06a50be6302807f00fa0be45d78682941f0bec03d801900fe00ac6d08a0d8dea098a504c261016e0a6a501c01900560792395c21f0e5615ca500c8670b0a1f224fec5630f7d27ce30281cc84a31a2c12882988fef16143fb49cb88920ffa4d8c2a11b69269e26984989333020403e8457062d263601480bf02591d063a083d48ebf1d7c232498b838a07fa4c4c04b013d07362c2821f0eb639cc17941cb839607342ea429581be0a524bbc41306b2151c1c949678a8e0e424b1c191029d25862f5854492af037c4a8c18b0191253e06f894d831a03224a1c56115551da62ad8555154d14963b4874a8a2b1454292493d87b20f4c65d493b8bae0c4e1898d6e926b038406c8cc0924300dc1ec808891a7124c1dd48b78cea021a458c52d089522a607380eb1959221e1fa84469107005433548698dda0cc2431c0571bd5215e028803490ab19241ad484d85260bec2c7809104c1206620b8537071d1fd60c88322870f120c24383868fe709543ddc0db013d1dae6d586ee8ecf05bc31546c9862235bc6b986c88ecb27dc4a2856313d51d8e0f68d3e8ec31794172411b823e006c08d475f8a02112a3aec4a909ed15d62c085748eb31144143475787020a1a3a8c5f909010b762fc82dc8e930e0414647478db636ac6c7474589a20c6a3a1c7190db51c8e39187418e32119a39fc5e51b651cf639787310e2e1cee3a784670b5a36ca39cc735055d1cde28e851b00691cd62d78db28e67115c18d470b89561c2a390c72106611cb60d0819b01911cae26d83f88e530c0c198472788ea16a46d9472585420be238dc1bf045515d603c80770ae91c4e1898db28e1b1d3c6d945758a2a15d2385c44d09351c2602c87031c863774725800b03e51c1e03d8efe8dff006c0f046fb809602720d7c70516360d740d746f99cc61bf237bc38f077e01b209fc18d01c204fa2d3c0570b4e366c09346f58bbe0792379c03d01a608641d3806c8dd303e410e44e789ce1b9e22b83148dcb063c07c814e8dc7163c20046e1817a168a36bc5370b2d1b4e22b84bd09be0c52367c0f3030e058c0a746bf81a2010c1f1808a8d7b053c6f880fd06291aee06f86b71c411ae60c4833f0359094e35b8dcf02d6011c12a82530356047c2f0850c8d6f037c6e7816b008e095404e811f0996178434546b3899a18aa357ca910719196e03b82710cb51ab60b9829b0d170d3c1a3862a8c8b095432241f58d1607d214ac34905291aae28281ac8d5300bc08b4343868618aa352c5f10c92138c1a946a1806e0e941f1806b0d3f237c044469d8ce6128c21b4651832a0ce4328415d80ba057234dc33f11411a5e32583b68d27132c315414385e205f40a14197832e3652348c35507191a3e0ca805d1d3d19fe212867e85ab0b5416785d48d1739041c8468785420bca342c3e301110fce02e81950191096606c81a684af096412b862a82eb03740ba83f301391a0e739875a867b0cf41764681867a18aa33fc63d0b4919f629f8ee70cd22a440368677800a0e32336c53f1dc918ee31d862a8ccf18f4195465d9bc6088a32cc5110c55195631e83268ca30b24191464786aa0e3a322c3f5013d190e2f8835a84bf05ec0758e7a84b7097c313825a8c8311d41b0c53d06610d7e1b0835f0ba918fe024825907ee027a31cc33b03160c8a31bc6490be2138c1ad46358cd218ce70f8e7a8c631ac4317cd99024d0b860788e2a8443011c0b5822085b717e416d42d985b2171c170461583ee39041c7460f81d6049a09cc1850271001e03c80068c1b01646ed45fd80f23c422fdc05b0cb9172e03b88868b6b0354317441988323b8211ec2750479169e2088e148b3b17fc7304595881219422bec073103115ee3028ea88af317fc6dd406d80aa01b2034c05500d101be02a806e80d70154035407180aa01c22bbc6010af915d6300857a8ae718042bc45718c0215da24bc603092d)) (q (ReplayFast.packedGroup 6 0x1742e785c30901295e29882b294a70e54527c50f0e51218e2e985c7090101a6069820d04d214fc4318669000201a2526c0c5004e2d7c523cded00c129060db860c947f09bc72b43ef818a02e41f74a3d83022c624c6c023002e05b408b484d829e31da41ec027002e17842ef838887df0fbc22247b999520f7462f4551895628f2217c5510f1610ba39dc73b1b1d1ede239883c8f17120c41e442f885e21622a8c7b70aa231b4217878a8f6f15442818d068aa30e842a8478b8f16019c3db45518aa231c2398c44918dd1546281884d131a31ba217c4f5085d150e43085670f7113ee1cc8ca2885f154421784fb0e62150c09987798ef2159c3c94a2f8a320f2a2a8c551085e0e541d083a7018a02e476f84491ac915461d0855094431b1c1594551885e0e5406280b9144115362a885c30a9928862248d0494230e6c6ac484d872a1ca2217c395073a10bc64b8909109a3b7c67b484d873a10bc64b805d109a345a217c3a9085d1d5e22784cb0ead1df62fa877c941b17942b6442f873a017c643805d18e610ac21780c3017206a40d6833b1936060415c8275047a31dc0b2816318b631b403980e71c5d280e2c78099080528063a686c7055926864848c9693230e7464b498d873a31b237bc01300061bda494c05d073a31ca1b7c36f091a19aa489c913073e0e9467f491398da0e5c6354909873e0e946aa48b18cd237ec1c646f98df20222456c58d1b4121a60f288658b1a18aa0f7ce1b0cd207bc29f44d989b20ab2426c12f0f1d18c631881f8907b008c00b811c9067030c05c81ad05fa06a2418c4cf03511e6602f83a10422353214dc0b905351dd63cc87748ff7130c31547f99446363a3f7c20d041234ca3e3c01307251e7e06180b903591df602f877e8e53031405c84488d0b188c506466f8cde1c041cf838d000a01aa2fdc5fb03e503be068817f02b6124c34280ef0aed1b7e13b81f28dbb0fac307c35d078d15de074815b028915ce2f983b68a57071c0fe43db892605221d7c17b0c1d0de60278473071507360c081268123179c2f485ad0d4a18dc2718303012207342418a6b1022203c5208a570b361cb448488ad0972042419884670e321bba0e6c683140902462f381cd16061a942f48637039a28c419080910ae60c0c2d785ad0b52175c2cd8aef06f224c409d82f50db61b7c29987190a5611d424d83af0afe219443380c90b5a120c56f83db158e10fc3838d9287b70f6c23243798c6e166c43288670e59073635286370bce17a40e68a2d0ff61fe42cd818b0efa0c8a0e6c0910ae618dc2c885d7039a131426384c90e521e7a0e6c6a506420c742d785d70b520c0c2b981cd012218dc2c885e706f202f420f859b084626845758831034e2b1404c858f1b250de62f184830d4a0c8418e85af0bae16a41818573039a024431b859109c6192430385ad0b4215dc36e8019005a01ec3e48851108220c441a83790dc6163c21e83670712177c315846505fe1c543d38e730fdd1b762f186070c921a94271863701220c842d0857709060c742d785d70b520c0c2b981cd0b221b743cf87c70e5a1ca23e3c8331062213a3cfcacf10622ae2394c5d70c6e164441e86a50606179c2f485af0b5a1f1c084872908ce1d0c3cf483d919e20c446047298bae1ca443447c7925220c448f47298b5a16a438b842708ce160c084891e8dbb143c1bcc5e30b5a16a436e8d9307f615fc2c7836708960de44cb46dd8e0e036402e87c7034e3604240457781022c6c38280270a3e116424080c9059e10fc2ea861f0e0e06ba048c5730d4a18dc2c8830309c617a42d785ad0b5216ac2eb84bd13321ccc3698483026a06441d7842305ea1b6c36e85330db21c6426d84750dda15fc39481cd0aee160c10d883d063a143c198881b14fe264453d80c908ca02446e0483d86461fe44c28a17109a0322394c4e30bd21ca4547868314611ca639486a48ae718dc352830309c6179c2f485af0b56182c2538483107a1ccc09a82f50dba1b6426d86ed066215ca41ec83d095612bc420883f15b6248c2cd872c907b2bac4278acf10a2166c25c872d125120c62d485ab076a160c1fc84db0ae11e7e35284e306061e7c41886831442281425e8733026a0bd2418c6a50606138c54284bd0e6604d417a8a408f3f1a9431b83030f3e206c546881d0b36290417a813b0e5a244a3cfc6a50c6e138c3cf45738d4a18dc27185730f3f1a0c18f8a2d0ff61fe42cd877d834a03222b9c77d0d4a18dc2c8881b151a2074508859b064203245478a410ae215cc1da83af043e29ec4c884c7087e02442c783fe8efb18dc2c886a50f3e0c7454286d30efa2a3a3cfc6370b2228843698a310efb0ebc2b847758eea1e14087877c8f3320c43cc810d0f3d20c608481070fa91fde22785f90ba91fc63268d9e8fb316b42d78a2e8d0717cc18e86828faf115c24047cf8a320bba3e2c2ff0b1e026413047a586e20dfc01a47a38096028a3d0c5dd03851e6e6418d410736350a3bfc5190a9d13f61ea8dab05590ece6898d3d0572354211bc23710210c4e25885db054a0c444f94237846e21aa17cc2f919960f4c66342f987b20f746904239916213da11bc7fb131a0ba43e4823706260be43d38a3f0bae01ec03f802b00fa12bc09d82a50c0a34a46668d0b047211d429982f5057207f469342f98f92) (ReplayFast.packedGroup 6 0x27a2d7c5af096612a455a45af956e12b456642ad8e4e14c415685b10b5e1c4a4cbc44d134d221e56f8585132d0256267858b012a221a551c9690ace2a8a5b1c281065d272e03d8081016e03044e5470b89561c2a5b0c9450ace27525aec55d13dd2d4e05b80bf03592d4603e807b02ed2d3e2ee8db4958b1c145628480969705dc06c81ac8e4f1d543934b4986ba0f225a2c5e50f0d16262c485830b0a26525a1cb090b0a269259fc59f1ac12cee0ea82ac950b162c5424aef8bd22bba58fc603163d268e21386ed06651626563858913452ce61ae83c4925324a42d485b10f0d2cd62598aee82bf12d40af4b2983aa2ca2598c1070cc514862fb85210ba92cbe0ed81d9128124a62eb8928965b0a7c3c34b2b8bae1c4a594c5e515d10afe15f8db292532bbc1ea85af125128866d981cf14412c9613d83329647161c2134b21821a119a2f5c5930bd615b258fc44d0ebd2af625584b709622af258ec10d1099026e06c809a963312e45884b178212227a58ac5dd09f9295e2d982b0940317fc2f28aee8ebf176c3af4571940235ba28bc0490145136e52b847487f30fe426d85170b2615c2589c42301912c46087884c961b012404e4b0b84f60972426c7d91099198e18586629607106c1e44aef8bba1c4a500c29f14012bb628c8aeb8bea1752386c6070e1925ae2b3855b12d52ba65108db28653031c194470d8be2175236dc6db0bca1c32413c053104d2b3e1858990958b031c0964aa9805e08b2392c1350e492a96018801f02390b962f282e493d327a46d942e5821a0b92547c64b06b52a362fa8552877b17cc1de4a898c0a26c62ee89b086c70d8c1ae82ee950b0dec3e74151831e03e40a8484d9b661d343638717109929fe2d9846694ef038422446638cc6195a536c593155529a6087810d110129960968480944328843a64a5f88b61752385c44d0e1636c42324a5388b604a43a84a4f8252293622d80fe947b1dac199466d81ae19b2501c025045914962928db286c30d8438e49918e4235ba4c6c1df0519259e499810f15c1250e36d89299b560aba489c5d70bb6277a443c38308051f4e02987d2909b119c2d982ae907b17fc2f287128d9317b4364465b82fa196a342c61f0d0919be06a866e8daf035c14745a78306169a35cc4170dad022e06f86b88083010404543db82fe0f6a3fbc5e10fed20ee06e88869067105c4b347b78aaa250a350c0d10d41172e13885ca8833061420c43bb880e0eea3ccc4cf140514562c08514832b06545ff4783861615e2322c0dd0c8915f6066857c804f01740138609018a2c6c02f8e6700c115ce32585728efb16243c14175808e05d23b4c3ed049a1da43be809e8f171c141e4845106ba0a1a3bec01d04551de62a385fa8ed302f41158033079115ce18e85728d2f17c434b47318ba2153a394c2ad0b66119236fc0d30bf51aee2e982de8cbf108c2d045fb8dee17ea32cc4e90e6518d62fb85190a9118be55487691549150e228831a89f712bc6df44358a4200d21ddc35707a60eea217c5f50a910fbe2e185bb0b92173c1c4c1c703fd03be0d487f1034d039e2a386de80a7017402980ef072a0e84527892918e9014e21780e700a60e2428780ef01ce13ea1f4c16501390e260808395018602e4244844f050e13340d440e78cb210d407780530ef204bc073839500be293c644853b0a85039e09783950712039c29a86350cbe0fbc1f48ca9081e0d64241805f19121e7c19d8393193a1c040c082b90c5d18d628886348cbf0e5441e812f071211bc526862b090620ca1c4c027002e0e243be805f0cbe14ec5278c888cbf20ec08687da8cb30e740774635869a1e7a1f4c0c5004e0fa41e4434386860bb22dec5bd0b6e1202284c2b50fe911b62e982e2886b10bc5298991193110be1d080ee8537039c73d4225830639ea077c0ef044a0e5406280b907523bd46ad4225872a014c0778a4f0536017c217812f01ce10d419d879f0a060ea46a68d531ace08940c18634886b10bc02f83a90f3235346a98d6304d2034c51e442f80ba0ea4691442b899a10ba1d3c3a70f6d0a6e1a4829a81df014c64b805d18e6039c1ca843501de1ca465240ef8f3e0174639833b1936060402f8c870692323c13482b901de035c2158e2f047a01cc63b816518b510ae2158858886b03bc0d182ec81df017c643805d18e6030c05c8023033e069c0d48ca706920cec2878c8f1936329406b840b047a2132022c04501dd08862e7828680a70e5406280b900a61124110442f889e0a1a110c98d0cbe088464b8c95072e32621d1c4fb193e0e8c6524221885e134402e898d0cbe244c0298395091211b43984053931a197c21780c300ba014c27a878b14ca297c28486bb0506327c6398c6d0a1e19640c18ca50442102c62d807301a20f8c6c68c8f04d210d235dc50f09f5088635d8dcf049a0882532c98d0cbe325c64a83970a1e3262530c5f50a9d142601180170a1213142648119122513ee1ce84fa9227244c6374a5f8046005c2f0811d16551e2e4c6805f0f16318a4c6c3a714bd19664c68658811708ec0454a5f8742197c52987b787523592398c4810bf20ba232fc023002e37143db8a5f0cbe0e842878c6e8cbf297c3db83950742197a1a1c34b0685197e06280b90e6110d632f843494bf0e743dbca530f6e34141d48c6c94bb))))) (q (q (q (ReplayFast.packedGroup 6 0x1f441e89290472040408684d10b621a0c26688468f5f1ebc41784a910591ebe25684b310911e761508a288f2f1e742eb89a28ef70064014811700f61ebc3cb87b50ef61eac0838085196d1e76241882a8efb1e743be899490572c7c41c84ad105527f64fe886a933302fc05b899900fa07a40d4499989862662601c08100f60dec1fd4c01863a1a925ffc58f1afd2ff60978cf496d70a845b543a787420e9a5fdc1e504b52fde0978cec97eb084410c82171a552fce33c8e431045272e2c589cb06f61002398c5c70e612fc606085a497df39cc3b14bed8f92219c10f881097d700cc01882aa9407162c177422189960e041108748902f098c501881697d32fa425784ab12092fa648384b914a909ce3038272931b16341c2898c8c8713a43214105854604141574be382b21be2342c02b00fe006403d8685046d0efe1df8822888b0f9c06e841b08892f7e1df806e97bb0fc437d46f981a2208c1ec86f8964703545914bdb924a04344794bd98d062f4c2b94b0b860a35a4197821b16151ace2f082ff0d652f5e2c68db697ab16341e54b8b971600d25e9c425129d13c62f884f106a50a3e0698219051d0bce18882a505e52f462c582ba979b133414341f784ea07da30ac53b04ea18523bcc4170ef10dbe01e835707ba0dbc57fc0cd00d915662cf85a1084a0d4a2aac5550ab225e24a3c96f128e076c4a049ed83aa075c4f6455595fe25b42aa897095ff15742b18afe8ab32c042ac8b048acb15945804bc9806e021a07bc0f7022d2f1e07581448c1f122c210860e851337a41444bc5806e01aa5e1c2a505e907260e482f483cf014401a837703cd2f0603b826704623752147c267051d2efe0e281fc977b06245a5460d801a004c30645978b0a165a5ddc4b91655079e02881e6878f10841e3496180a22bca36fc2690dbd21862c1895a829f061c0a7484f80aa3be2411c40f06b20e32407c341066e18aa3edc183024d1e063c086ec8a8712fc2a1471386061c4a3e8c0d300d913660ec84d88f9b12c442647ad85422d123c0c6d90ec70a8417a4657826a15ea2f1c05f00ba347468885471a3511ee23d8053090a208a15fc4b1057d11ee2f885f50bf211ec43087e11086008c00b8793023a04343fe886f0186017c409832b1b1e0c443628ced19fa35c42a3896088f717c42fa85f90186017c23d87cd0fca1f6c19587d106221eb4174876288f721642fc847b0fd212c458e878088f7178c6d9874d0db21b1c32b847b109e1d3438b883f156a1e3a23dc47b0be2130c3998135101e363c2bd8845021a1e5232bc7750cad2ee62f8805d08ae13a4240446b897211aa5cec05f00ba17442e182de9107220c03641cb839608b2337c4090cdd1b5e13686d68dc7026437147498b161d22020c0cf008107a625e81e8829b130c0a64a738b1a2e723b3c5ff14e507be02c81ee876301e41d8413980ae04e2356c2fd0ecd0ff606e86ac87f70ff431283fa96470e9401e806a947b28f46c745d98bb22c8a5dbc29301912ece0878d8e9763038474f44fb89f636b46c741a5834a0c7a5d7c1070f0d2eb6257844d02121a9e23386a709f50c7e18f80c896d72dac5b14bab8ace25d25d4cb090b062b225d3c22d04c5100603d808108012e9609482de97172e045c542dd8ba60b725d1c5c50b8e03fa5d0c51b06ee0bba58fc4ab096e20b2273c4c309cd2b0e2558b1e89cf2b0c18b84e7032603225cfc5f70a9d2e7628e81dd07952e460c3866496cf2e4454a427d8bf22d9a0f4c4df0e6502360f4808d04f92e6615087a88ed707543b54b9784620cba539c6050c0229ca5cac37708a60a1a52fc5f514bd2bce0408b948f530c2417a414d829a2bca046cde10f5208cc04646ff805e1bfa5cac35d00692e4e5af80609227177448946a384e20bc43514b9194f20c1451c4b6386120cc23b5cb630ed60f3a5c1c4c308be05345c18abd062d2e0e2618ac306360f240a68d968297052c18d47b380a61fbc3d945d58bee2e042ea4b7796ee2e0a5bdc03900d51fbe5bd8c7d0fde34b25c7c1d5079d0c9e05d8326971b0e741d48c96971717e452f4b81854e2e2a23fc47f08f217525bdcb8116f52e2e15480348a8b17942a2406980b201a25c4c18d16952e0e521831114252e06109820719052dfe2fc845b055217525bec099047d2dee69e87ef19192de6027811c96ef0c2c1848a0696eb04ac3a840f781ea03dc2ea4b73817a031c0d64ac5958a34f41088c8c8dc7133c3714ac389860c5255ccac309622ae2579c45f06352b161078219190528de2f285e9146d155e2ab8b04958315842b1895891571794579454b8bee152a387c8ab0e1d2aee56084ab095a2aea560cad1096e2b0221fc43f08720322351c0e90d451c163828ac489fb176427e451f8bea175421ac51f086914961b982868a2b179429244d989b21452219c0d7086529fe2e8842e88d3288c234449989321b1238cc10d07aa2d3c38c8a7e96df12c408684da96db36c42a84b6b8ed60aba27ec1db09f915166d98d730a892da60298822907b175c41e470588421c125b3c4590ba9126638f849895bf16c4025817694530434514855095ab1e941774acd86fe0ada561cad5096e2b0a55ec42107912ae62598ab8956f14642174ab5821a15424d3c29f169d1c9e28c82b68e2713441a945af957a16ba2d8c17701b2) (q (ReplayFast.packedGroup 6 0xbc3bd40e785522932032c7c701cd016665e8059198a0b4c014802300260194064826f1962065406589350ad21de462b405980b201942d140598052008c00980650192032c0a48cb904de32c402c80f9195a01d407d8195006218b431e8cc302fe0f2465f8411092606ec24784dc80cb0194169c26f1962052465c8c57041a32dc3288cb480cb32f420c8cc104de32c41ed8aa91966101402c80f9195a01d40ca82d3198a10942118cc3197e05fc2b4806485a706dc20280f9195a065407385470d6a127c548817f05a6330c1ac8421197d10661ed8aa91966101405e8149197209bc65880f9195a0654014868f083a32f46628cc30a8e05fc24f43db829232e400986151982315c0698cb5067e39c2169c59518ad052607c8cad01ca00bc16984191c2e0524212842307b6330a0a4c4191c2e0b4c16b80f9195a09bc658802f0b3a14d465e86c1071e05f40ca80e500620bc424f8149081e122c3cbcb1b197d1b061088c568b3b168416943db997e0f6c178838e87932c6c1e484c10635106616982d701f232b40be826f1962016403a819503761b0416980f9195a05f403a819504de32c402c82d7037600a40118013080a167466186b1005e33040a08cb518ae08342d08535147e0e3a16bc0230052004c06586150192107c66042d381f232b41378cb1004600a40098cc505a6032c30a80c91982107420d8cbd198632fc24982d6871f08b465942d792ee1e5c20c42d3998a03e4656817d04de32c402c8075032a0e3c7258e43197a20cc1d08c5684df135c137428b805e07fa137c02f03f90656137802f03fa09bc0ca8cc504f20a52093c2d7024d065613780e5005e0a2c20f84250846330465e8cc3197e065410082b50ad20b4c65587db05af366c41142d3805e09bc0ca820116b62d5c07d82d705a632e40e5879c832b0a2c2cd8535084632fc2128cc3197a09bc072802f002608b4659827119720cac0ca82b50b4e32aa145c26f004600a40178013019208b4659827119720a2c2cc426f996209bc5548cb28593061410e82c919711e761388cb28f23103413c8e4a8d2b08343e84575997215d4450465f8a6a0e4230ac0d518ad172e32f8cbe84630e5c34840138026315a0fac56b1969004e1188cb10b960624655818b197232f415c82110a760e8430a801303e9172e0c68cc30b3b105465e44d581a6315a118c18904610a5626a8cb8846332ac11881fd056a315c65b8187031a062c65688a9198632e414a87da846306f40e28cb30f2202ec0c3818b195a32e465b82f11b1632cc6578cb504b608c449c42958d1a1a5472c8a910b3a06c40de81c5195e32cc2e5822f04620a5465a459d83fe14d465e84150b391e4662b80bb04321e4465b4797891e1c023c8cd8b19691df65df80771965090612082988ef70ad40fe476d81aa213a36bc0df196907e60c08057057218c47258e2f1d16003c0fc46318012002c318467199560b4c65c428b98ae32f4065803b0742085c036867101be1b0c65a826704620a2a360c40919791ae60968caa8bb3060c0bf8cab0dd232b2102cdfb09aa081465e85350b3b0e841c84599996e2704657435f86be215a165ccb7059632aa2cbc93518ae15a4109803b086d15d619c8cb68ad722841a48cb6886f035403640d781ae10da2b4c39f18ad135e1658cb689ab0b1c65b449f80ee2902248c20d18ad10ce62b827781ae09dc106839f0ef10e3e20b8cbc801b1b04006838f0dad0036006838f8432315a006c6c10a6e0e7413680d70812016c5aa8b59051600341c787031c86124424f87110ad215ac35c85990b2e10cc21b84b30bb21d6c3b684d70aea392c18784d51b71003613680d70d820a2c29b839d0812016c00683910e06390c248849f0e22392c2b585990b2e10cc21b830f09aa12cc2ce46c18a6e0e7420486c11c860e4210ec21d01f21dce656817f0e8f11f466147238e8e1d8a365cb7716cd19065408915021e2732264c3451199052e261814a88cf24f4681443d887a34241ee8cc0887b0f8c1e98cbe88030d5440c40ab8bbe02aa1d8c0110719082e1d88211041631f21d8cd2d042e320a1a2ca69162e23d219bc20b042231fa142c44d0e46125a13fc28517ea09fc1428bf518f50c1e50e8a5b060a2a0a142c215042e082c640427f841e31e211cc44f15d5074e152830513e502fe2c580be838711340848466821735bc6d78d688207041c49440bf89960e04200402b90d600ac3ce80bf104a159c3df40bf8b1602fc05b8c0306f610f4418840080571f7c11c899910d602fc05b802b034e132419b810116a20bfc3be87b50bae020403d807f0ee620743c88851106a20443e487970216040c25681c304fe0a1432082310476074c18383b119a50cde4cc8851106a12b4433886b0b0624a2015c239034600ac3c881070f4d00ae00c80290472068c08b807b00fe00ac19b834506921b2c0f08bed19de338c6598c65043208ec3d54337803200a411c81a3022e266463487af066e0cfc3658cf304321dea3d7c08119f201fc678807d19be33d4178880910020ed4406423984721e764fe885c847302fc05b81ad04721f7c4cc81a905fa020403d807f0b1a09841a781250d6620443c888510f3a210211cc77d13321ebc43580bf016e06a40d682370fbe1ed411c885a8f6b180c302880884731e4417e85d70032) (ReplayFast.packedGroup 6 0x32d409386691c3e0732093c127000103fe00086d7024201dc6598001126a04f46fd80ff131504f662b86690de504860028cab030200040658c5700aa14fc72586691c8604f42b58121196a32ec0068213195e370c07fccbd0a6a03fa09ec935000104860028cab0302315c02a8001019614fc33480b9016e01645ad8b570ad632d465b82c3059a048465781278b2e32f2090c1bd06bd03ee0008005195607ac65c81810196016400985f9047a0b8c65685d30cca315c00080df196a083449a8005019632f43a8839f027a127407d40058002037c65e80050cd2049c658853b08fa0484661400580b2004c0968cb5024e32c415a874704d2315c1068001082a24d42b4828b04de001435786b481cf000406580e6824f016400984d70259048620a8dfb0002315c1c8839f1269003601e83a5086d000665e800d01620002036c2b500b2004c09086b8801b315c0fa84d5001a32c4134820d0a7606ea000c00100ba049c207806d197d049e0fa800d196209a462b820d09aa039e29d80e680db01b466080131c3100060368cc103ea0034658826918ae083426a8cab196e049c29a8149198a00ac1d081bb082a330c28280011972065c19d879e8003083415c81f70d62381c6cc8669039a000434a414983ea0034658826909aa0522093c1f5001a32c413484d5024e33140a4c41705a5049e0fa800d196209a462b853b0bfa172a036c1f5001a32c41348c57041a1354009827700da0e7c2048cc50bf614d40938cb300fe032402e8cab02921dc409e41498302065465c4127801a32c462b81f5041a09a420484d5073e17ec29a8277198a01b40938cb90292065465583f300fa1dca0cac1830cfe330a0a4c00d196201dc2048c57073e07d4134820d09aa04f602a867c824f003465881b700ee102462b839f03ea09a410684d500aa19f42048c57073e07d40068cb104d2083409381f10d6a381c3348695000a1aba093c1810439003602f8013001a330470c8cbf197a0034660805f0026049c661841d00560322093c00d1982017c0fa8c57002600ac064841f198a14dc13685fd059232da006c05f03ea315c009802b04320ea4064813d197a00346628195084a108c1008cc3197e0ad40a482cb024e208c0008a910ce60a2a09eccbd0a6a101462b83a903ea086426a8013001a33142118cbf027a1c0c72186c30e22035c27a81ad065a0a3c1488cb3045e0f02164c2c9030632aa10ec2b5043a32aa14acbbf1b92098a145c39f086d07e634e843683770e842fd40ff88120e5c323406d997a32c4134805b0c2a10142198cc50846109465f8cc300f20d642b48df700b2004c0c18cab18ae208c3818a911bba19cc07f806c832b33142118cbf084a330c2b4835900f2016c30a8405038a32cc1338df70bb205260c181850ce103fe15a812c81f701e465f40e387422062032c0e31d3d01660188cbd00ca32b402c8405082a103c6618cbf093a2c6a02cc0230052004c07d8cc303f2331421280c9126a32f40a48cb10ad200a401181f9198a03ec6618bd3196a0a2c62b86df0a6a0164655819500ae03fc0dd867d030219fc65c428b83f233140a48cb101f6330c011802917a6315c1068cb483f303ec661828b196a01646558149196203fc0ca8cbd0a8e07e2145ccbd029232c407d8cc3004600a409f8c5704ee33020a4c149197a016465580e5005e315c1cf828b0a6a0e443808d9903fa0ad40e68294829303ec6618023005204fc66040ff804600a400980cb0c2a032420e8cc081f700bc07f8cb10ef603fc65880591956060c0ca80e501f638bc03b89f5196503ee01780fb0a6a07fa07fc0591956052415c80ff1971052665e8149198a151c02c8cab0306065407280fb0c6238ba07fc0ff196a0ad465b833905d507e60fc8574829303fc65a80591956060c0ca80e500260b5c0dd8e2f056a05220ddc02f03750b4e2a3849101cd03fe26a802f01fe06ee03b838e81ff01646558195030632dc0728e2f056a0ae431c8cb881cf1c24306839280cb039c0328cc5004600a400982d71b8e01946628059195605ec03a8cbd00ae06542028423083e3b9c65f8cc1152203fa073c065198a0164655817b00ea32f402b8195196a13540dd8ee71522039c211841f197e330407fc3590ad20e32073ccb509aa0164655817b032a01d402b81bb1dce12940738cb101fe0ae465c82b500ca3314009866719860cac02c8cab02f600c431684dd0916124c3cb41bb80b232ac0738cb101fe0ae465c82b500ca331465e8013082a199c66140ff997a008c014801301fe32d426a81ba80cb32f40738cb10a8e01646558013075e019426a80fb196a052615c8cb9029232da032ccbd082e039c658854700b232ac0bd807500ae06547608ee71bba2a441698cb509220192169c0591956039c65882d3196e0ae465c83af00260522169c2d319790ebe65e841701ce32c42a38059195605ec03a819501ca0ad471780fb997a016465580e5004600a400980cb0c2a0324660841d0836330c2d38cbe81cf04d407d8059005e039c10042d3882e06ee02c8cab00ea05ec07281951c5d03ee65e80230052004c07d80ff880a102449a80c881f7016409a80ff05ae32ac0bd807500ae06540dd8d9901f60eba07fcba314fe15242e780fe82930ce4191406d829201b2137c20d0d2a052600181f081f7))) (q (q (ReplayFast.packedGroup 6 0x27fa173c2ff093e120c0f486e509be0bec0c881b108ae0af43a882e6864b13545ed8109020e277a173c11b064a0b9c5bb8cf509221356465887f021e2272248ccf50dca34540978c928867041c2644307860e290a20cc22311d10c1e3208d8f13990af649b89f914f22b9430282ae844f36bc6b741918c52187427486590be20d4c1138190855f12e408789b083630bfc21981b1037f115c31482ff037e1cca134c6db1731089e22b862909d219640dfc6e50ea106c617d86290c3a06c427481bf0cb106c6248860b05fe0bec15e82690832089c182830912020c1c087884d0361089e17d82ff09220af420c82a104d2182c22b862906621bb437886c70db214b41578763026a07a418d84d109ee1354087892d044e23f226acad7044e286a20cc26905f60bfc24882bd064a13544db830911ce26bc08d82e70832222a26ac26905f60bfc24882bd060a264413482fb05fe124415e8305064a046c44e88f309aa277a134c2fb04d2273417d82691356273c17f8491057a17b418886290a2a36cc268874d0e661b6432b44d585ce10660848cf484d30bec17f8491057a182c22b8629083209a447c8b111415106617d82ff09220af426a8a9516ee106226ac2ff08670bec26f81aa88330bec24882ff0c82284c15086290e6604d44a18bc284d317a46d9873b0e9a1d2c13486d91ae20c442bd84330af10af6314846b057a29144fd85ed1372240c14f88a5175e290a15ec60b064a0b9c15e89a913fe281c185c27510990af615e89c5159e270a15ec11b053e09d466e8cf5057a0c2c20c8a7884eb09d4482810d10e509d60878107114d089e1138782837f17c41a98191832206fa138c27504e234ea252c2ff0355127e17f82fb0355124617f82fb091f120c0d542b194460ac2235c47d0dca1cca219c1350e8910762e385bf0b9a174c0e544198f0e2712161c0e10585070e25581c2850b12ac14242398bc208e2200c18d0d55006e017801a8463102411843f3831239c21f4c4cb0a490236700808c87b703345e243c9806e2bfa0f7c64903dd02760b5809c8783181c2e085c90a9e167a06ec0dd17b90ebe22b84e687270bec5d342ad8bba0ab200dc01b17050e3e255899686d70a9c290435f81b20fa219bc04d1b790c9e1198bc885e7171435d42d79342356a169c1ff1b8614741e542cd8a323a842a44273898e09ca165c4b7107903fe2ed80fe8593177c43242c3883e254215cc4230c6d0a46087846a851f2c142c98b0884ef107c224426f85b604b2134ca83021e245a125c4eb029508f606f81ac84570e2416f42298bb61d02111c73f04461d52113c76f044714f45b1421d8bba2dba102ca190e7d07de25885dd0e31065602d819483eb34b469b82b91a1907ce3a1876283e3041c086890e83df17bc272859b06b507ae1bd8bd0839b328c1ec8ca0838b0be468f40a181b202820dfc32306a5029e37e866b071a029c03541bb8822234a0dbc28b081222c20d9c04d009205da04ec0d9008e02720d8cb771471065e21186dc800b00140cb856112d5065e2ab8b00832b100420b8e2683071cdc15b4149866e322c10b8d2e827b0dac26c41278a322b32090c5ad0b5212e43a040fb81f622aa07fc4b902121d0207dc09115cd039e018801f022d032e0658109021a23c2065c923020e2772059c109021a23ba054c08100be2c4a036c6d5113101a604084211299016630c862706a1004e68c8cfb025e3262007c29f175d003610f82f28017163c5be40098816061429f40058c5e1edc558400380962bca000c0030002037c65a826b1972099c6598269196202cc62b8005040a19a2002c00101be32d465e800304d632e41348cb10b2e1662001c003197a000420489348007000c6588009196e0b1c31c4003801232dc19d8c57000632bc0d9800101960024360800f0cd2381c0f882b5001607cc0028cab001a1fd40f7817b1959002e0018caf03661b0400786691c0e07c465b80090002032c62b805500da14fc19d800a801f000c6578c5700761b0400080591269000e36080130cd2000c35a8a9118ae000449a8cbd073e19dc14540038d8200040078935002619a400181f100da039c65e400398ae000c02cc28b1979004e0048c57000a32ac0078cb706761b0400080cb00aa01645ad8b571c0e002c29f806d02f6060c0f88223195a330c0d88cb312c608ac1138167049618ec193400b80ea002c656850903e1003e3608001019615ac65a800f065a08a43608068801f15ac65a86c100120014655800118ae004c006800f0306330c49a8cbd04ee19546624069800224d40658c5700e215a465e400f8ad632d40028cab00d2315a006c005195600040658c5700ea02a465685091335002600086d70012315c0068213041a03fc65781bd1961003600080cb18ae01540028cab197206040068e4b1d1638d407d8cb10572048400781cc81f700240028cab1972060462b80550002032c006853f0cd237240938cae801b002465c80051956000405c805900ee01e40058cb3197e03ec65781bf12c232ec07f800d0cd2381c0908dc91961048615c81f081ff315c10681fd196100360008c57001a24d207dc009000a32ac65c8c57042603ec65882b90f6103ee3be8009997203ec658812101fe32ec02c80771966071403c8cbf000202e44b08caf00120ad40028cab0ad6) (ReplayFast.packedGroup 6 0x1b3c52e873305e5008e15a82e8802f014c0138349069a210c3c98023002e047417387e1021a081a013c02500a6017c02e80270ffa0b6419f834105ce1fba013c81310de014c01380c30172017c02e82b506220cac60e8d3f1926082410681f504a20eca012c48710b2009442182f500a61e4c258864b0be22ee442982f7067e03141a942f780be2b1217ac025090e216442184b100a61e4c325833b0be22ee41a98853018b134427b872f0e2e2ad43f0402580a60bf424382f506920cec17b88590962014c32582fd004e0314061805f0046005c01285f117720d4c33284d1057e13dc2d6872f0e7a1c5c080846502ee0d9c13f83ad0dea20ec31542f78bae014c3258859004e017c02e88030c0a0be43f485f305c616fc5dc82f70c5620dc296857f0952112a17cc8591ade1d4c29682f780a6192c2f88bb906a620dc268875c85eb014c325805f04160b9e00b802505ce0782179c05f0aba298442542e580ba12042fa855d0f19081e02f82e505e6318c1038c6685e708241098ce885cf014c17d8027002e009437a886885cb017c6708c61041a339215ec19f0d050a8e25f875880a70bb402942918b1a1aca147c4df0fad0a161828b971ad1099617f80990b1e0992140c0a500d5014e02984870f3d09d602f805d05e61d42029c8271036014c14082750fcd0a0602f805d05b22e74181805300be0cc4377874f173e36cc2f3882084eb1f4c6b787550a7a15c419981cf04f609d213ec47316f109d602f87b284d314740de83ca84cf0f642be4223844609665608aa7044f159c4b64223956215944bc41f38522043c15841f1850226920f4c27d1715079602d84171c89072622f845d0069071651a8a93060a29d20e1c2f9038a33241f18d24837f01240f2419397fa324a0b0c07f1b29055605d80c7089105462f08692827312ec25b891a8267032c43e810f113504c6206866c82430edc5e98352820b0e6c082407780ee099c7254109851e2c3a082c691007a2f7a081c0e70f1502ce09a80b281ff041c27d40fd82aa054407e848081f7064c6f840cf831613c2059c7810661018e17d8063094901b65398ad480cf04ec24c8d8e80c7048417f848301fe019c03188f100da24ac19289250322242a036c22317d20c2c482406380ce03fc241848702420bfc031806d111a088c44e406d80da02cc4e181bf137d02ce5d6822313c501b64ef82231379018e036810716d602cc5988be9061a0c3c0318a59100a29542f28db3168a27a43a6874b0ea616cc15185410cc235c434c81610262033c09c8e2f141a104c24b4063861e0c34598810716d621343ec88151496298c2a887150e3a35c42978531026604c40828063027238bc2b68413050902ce083810301f60cc453186ed0e2e1542036c06d064a043c13a826902762312036c06d11961eb4453406d8972213446888af0aa20a8409d87151ce61ea2033c0ff0906121c09082ff05f618a430e8627016601b408484b9021e21340e185f109c60d4c181806711a222bc2a8813b03e5019e08784b9109a04840e48aa114c6363c36686990266019c4b241c9821e0d842a841c391c629e45d68af48213042418186a50866296c27d8ad282132324081c10701f6296427d8ad081f70cc437686ef0d8e1d3c39c406d93ba12e407d8775064a0d1408487770be2138c1a98897111a2244181813b00da040c190888b044e2f0a036c44d0c061d7c232870b0e2a39cc17b856f00d9040e1b38369112610fc12c840281f703ec4e2888d137e17c4271835303860c0c1b040fb89ea040c2f884e306a60c0c07d89e3175a2272081c9e5175a227a07dc10301f61c846d941038aa204ec38a85011ce61d4c39a82f481670bfc47882ff090604840598927120a249408180cb10ed040e048873a816713d4081892b10f2241c07d80b30e75040e25581030616242a081c19102060c920c8c7f90aa1040e255884d021a21f207fc48302420bfc17d810301fe2444487891511d621d42558b1c81ff120c30e80ff03222c6453e88b3150628ec08385f109c60d4c150813b1b1e0c0c0e440ff890627244e789c71372223c30184ab089a17c427183530276070c07f83030e2a1c7c739849b05ee15bc4f84191890618745438a81064a2a5452185510be2138c1a9813b0e2a0c0c5f7410385f60bfc0c881031392271c4e6888f037f04243b041038322040c5438a8114862eb445c4103832218b42f28103116a22cc45281b18956113408786a68207041c081873b0c16213451d41919222243c48a88eb05ca21d2090c2ff05f606c40c8849f090604840df8917122a240c4758875054207c45a241bf89060644081c103037e12e445989c714762a0408387ac837f17fc48983d51b5620f4183410395060af445d89cf0972040a090c49f090607a409a82fb05fe06440d882e7024206fc20c8491099209a413a44198212041c26a89e0837f135c20c8275021a09a4493412185ce127c241891305fe07a437282fb032206c409081bf0833106447a41bf85fe0bec0c8849f03d204d417381b10dca120c489812109be1364486873b0bd206fc48044d9968a09a414f88f70bf21f5a26bc88110e209a44394491913e225425c883c8243120c24884d5138a27843028121177513562ff82230bca2eec4de44918906137c22b892909722b8c11186630ea2)) (q (ReplayFast.packedGroup 6 0x12a455f402383ce01742f9860706c2177c015851916fe008c227836b06020ddc04643018a321c9c1778bd7064109ce1c08a02804700ac02e836108260c0408687cd109a2a8c25b8c0103de0244011827314a1104e4af856715390c064428567117909ce2ef858b04e6018c152830087af18045d580b8878313a4373437f8c9a36a21b6c58d0fe107a646d85851111017602e848303d215741b68adb160e17942ae89ef11b2008c535436d83d2159c02e836106fe16341e0856700ba0d841b68a9d117a2acc4c9810d16510dfe0f483610ace01741bf83c186da27521bfc3610a3207a42b3805d06fe0db61b686350876168a1bfca9d117a2acc08685e514420f2a102c10d15d107a60f481e7090e01720f4c1e9039e08120f4c361005628bc393861106fe049c1b882e70a3217dc2ef802b03d207ec3bf437f86c228bc2c5857f16c2256c4bd895f096e280215bc033082d01b62c6806c80bb01740f38485056d08164a2897b040a254a15bc05d062201744ba81e706c20adc1bd886106fe017421f81cf08650ade02e83c100ba25d4300837f039e0adc21f836100560f5c17785d10b860b8c21a81df02520c321e0c30307810dfe15b805d06fe0bb42098303067209fc1e0441386c201740f382b7087e00ac3b383d707960aec2e885c30a3a0b8c09482e487af15fc22c8454878325ec1eb854486ff0adc02e81e706c210fc105844b06fe07ac213858d14e62f5420981290781109e2c4842688970d8402e82bb0afe109e2eb8767084e1d346d9883d08950ade02e8dc3056d105e018801f1b6e163420942b7856e0d9c1b0805d03ce07ac21f841714e607fa20bc7670b12105a22cc55d107a2c1a20bc83d082d0ade02e81e7056e0eb222ac83d1656112e2f38972856f01746e182b6887f112c2ae8adb09622be221ac43f08690ade02e81e706c20eac15b43118aba23644f78adb06222be2225c9690962257a21fc55d14d627bc1028b06886b10cc6b5893e856f0adc28e81fe83cf079c4ac855d1555079e2b3855b12e101761b0805d06da079a219c2ad107a25221b6c5f700561dfc0fd83ad05ca0b3452941e783ce0d84244851917aa077c015858d1742113c5398035025217dc166875083cf0d8428c85f70bbe00ac21986ff1b6e122422783210a5201440f3830f04d20db2190c5df00560bbc308862506410cd619a868088670d8428c802b07961c9c308848906ee08e4153808c883316bc156408d8a320e1413a405d86c2023402e84190a32163417784410702122202ec361011a017420cca85088e1b8431a427781c2111a046c41f0c690176220858b145e1464501805103c20174370827680c302340304417965616b42f3875f15b9104e01582e5061a0bba1fccb0d04c10f6617387f6878317442e182d305bd0ece2c183b507f108a608782288497115c12541259926085c69b408d824a023213ac5e104ea0c3a1bcc37907590b462e982d109010ebe12e81bf04c10c86190828686c30d84243822286db0f0402e436186c2158c1118969090a257c3b2831111090d86111848706c1019e257806686c32bdc4f5822311ae0c442428ad8862312c458e425188b20c4209cc25102722a5a1a2c4ab089a11a46c7410382062af21a0c4ad15310cee2ac83b6866f02f406381a686670ccc19b83d907a6335219bcd5707c63362029c0530f720f4c1f18c5c8667336c6af83dd1ab10cc65c88176865f2c9413240c585fe03120b0c6e91779005e00b81608393005c0e441e9802e07a2190c017066d048600b812080db005c03642c3802e0b0a0c1c017030501a600b8068863f005c21a4311802e147a001c0170005019600b8064861f005c2ea430d802e1cda185c01717b1079e00b81e6860f005c5db4305802e0c7a0d2c01703490be600b8bb085ef005c5e942f5802e0eba179c01715e50b9e00b8b8085cb005c3d242c1802e253a15fc01712ad0ac600b8706854b005c396413f802e04fa0a0c0170281032600b80c8806b005c01a4275802e1152128c4b9096e2462106c14d14c9082635e8318840f163c6d041f5865e086c13d87c4839b1d7c2d68b2a832713a4341411d8956113408682b1164103162c7809904c5028e05187a3008e0a1a061c4e110a902e63028a4880bf061c0b181a680bb07ec2a54053839a3162013c35506d9005e00b87bc8047043439d401796d21e3c3ee8023090a005c253883f021a2134409819110a5008e00b84870986008a00bc485002d00966cc866e802f005c24380238172030c0d44017890e2164012801700461e143ca802709a2134c3c4845705c9009e2f282be8047005c012848710b2014c02f805d004e2114401873f0e9a1d4c363852d0046145436484f706061fa425982d910520d241a682e70faa09941508b3b0f85008e0138025108a047401187e8804f121c42c8017004a017406281930bca0afc26884d3023a009c3f6419390b212c43ff811d09ee1cf408687e4823b014c02f805d09a209d42fc8751067611b2062c48710b2005c01285e9057e21b4011c48710b2134402e84d300460c44403802788ae11ec2404023890e216426984d10186009415a832b002e017c2a285910046201c3998a5d0d9e2a3440581ed0bc62fdc6424023890e216400b84d31ade1d2c36884d10186009415a832b0bd20a9416080230326) (ReplayFast.packedGroup 6 0x8920d9c257036510fe5b98a76884b10942a9443d9a8610546a4443b88760b921c9c5df0b9e172428d841285f70bec19f800e812f163400e81df012e0e4a209c5f905ce104c01a443b83fe10ca00dc58d03be0e1415d400f801e006a219c5f9086510d61548a4e87332c145878af115920e64584438f821e2db41c7438387022f42124c4cf04910dd61ba838305cd0d4657e84b115c1076e61e835083af075c70e893e83af075c0ed894488670aa45d242dd8256063416e875081cf039c106442d95fa12cc56442d195fa0b44558431f8bf20c7c0fd839e884f01fc03d8260874f01a41d343b39cd60194786800a871f04ec1c743998c020eca081c421020506561cc8194883317c454744178406082a1bfc2cb06fd104e094822a88031724146428f8bf212f4235828e849f173c1278bcc8603192c180429f870a0ddc14f439f873e09421fcca7304590fa61be872683e307c44bc43b591a20ed446143d991ca2574042894083e307c454941b3836616c209cc5f109d204e20f7c04903dd0d0630381ca86770ce419d433186620d0456f43d79612160458043a788460d6a193c6050c0229c20a5c4ed02950a2e19388bc807700ec145434180960e9a0e1caaf15360ed455040538682014c09781c2874f0cc404f80bb0cc90c162e98304874718243fd439f8ba612021cbc1cb04b50dfe040807b0666207a1b2c5f5063e154a1b0c70500620f12128ca5f04a200d21a0c43d08ce3402193c32711a90b5e16b8c8285e70bcc5564327885a2302190c76d109e033466d4313862614e429d8d5c8627350c29b8d4a85af350c1cf8d46846b34b466782351a75000601c803700010b2e16b82cb14223262188c38108810c162e8836485e729b455942d1885a2b22165c909072e325214fc30d07b1030e2f980c284e7072c062426d80fe01ec504426380fe01ec13142398a3208e212cc8a104c908861108749049f0454089830c817f08843a48115022602fc18641338f320bcc00540cb8266032c464424b8b8e0b42114c0cd064d089e0708400843f146c190420d88a60fa2102c16f08e2046a0fec055110504c61368130836f0e7c0db41e78c0a1e82046c04f0715017634b84ef06090036006848500ba089c1028229053e1d9202ec023001a017454281fd1572079c10681f3165607cc01185d70b5617a45188985140a023455b41ef849e1eea02ec05d03de087c14f8310845322142b188d6844f2b642b1895e843f23642ae8884841b2a140f3858883df008c0f7894a840b008c5158563129507f6243800c83df157451641e794e607360fe80b88273092c22b820c817317d43bf400d801a079a046c5910e55006e1fc825c801b003409c82230a322f540e7842716c1003e06c8260801b07bc09c8023001e003411181cd0172023422886090446073428c85e10bea08e45f5801b0556071c398408d811a0d0454f400f801a04e411181cd0172003c4e884bb11d9003e09c800d0172081411181cd001e247205cc2050272275409c80b905962bba102c139040905462c7815083df120c0064139801a120c09c400f8bd212ec00788c0839b146413941398ace003401181390a3209cc4a5897507ae2a8c4ad8b610bd2218459a41398ac2089a085c3a7074502465c68c990742356a006c2590a3200345b08091004614645ea81cf045102465ea81cf0046159c2b8894a801b003454e800d0ace257a006cb6104b204e40488023142a264c00681d50ae1024609c8b610ace0964006c023001a073425884b7021602446d9874d0eaa1b6429e894b0ae2073c517858b14f626541428a5082172bec5458a27133a042c53341cd83e607bc2f48a31130a16140e682ac83e718143008a6e801b008c51b876703de182c0f98571165a073c2318a2f0b1600320f9c023129507be6d9874d0e2e1b1c28c8b2b0afe0bbc5178367039e1ca209cc13913aa04e44c98023142a15c40ea8958839b073c0e683670e4d04e60f98139005612240f782a483e7096401181f2834b069435241f383e627c44d988f112fe180410f41f38a3207cc0e78a2f0afe0c4a0f9c571083207cc3008a30862728bc2c58413163a228c2f48aef165a1804087893085972ab42c28992840b008c50a4139882e073c12c85190bbe008c1028361027210cc4f889d7135a161416583670a522b0c4e9860909860dfc4f3831313750b2e50182cb13a110ce0e78427804608a62b88a148273008c0e7813906ce2d8405c81f28273280c2c48139045220f44eb42298172175c23a85310ae223ec0878a57045108160118a370ace105c0e78945040a15c4451441986ce0da45018a170ae227620f9c1f30ae216cc518898511fe161425c8228882f09640118a2f0b1615fc3938367001b1d9c51b81cd1b6612dc3a68a171596265456386d9001a29420f9c57103e623fa209c4b9096e247a1b0c9830ae225f210fc585097224ea085c21f02150a7e2f4829f021a1e1a190c375140501764af855d15b5008e011805d06232d744a243018be60cea02ec30100ba17cc30383610bbe00ac28c8a85090e2dfc31a877f0b3607ec172827707590c065b08023804612140118487060210fc188895f163a2212180c02300ba17cc30383610bbe00ac28c8a85090e2dfc3bf81fb05ca1c9c3e783ad039e105c2bf862516060f0420c408d8966)))) (q (q (ReplayFast.packedGroup 6 0x1dc0d38041014a02bc326832d17ce2f940048d43045e03bc12b82551a7a1fbc144803a80ef0624687802f190604bc67580698906046a020c05709ea00bc6a18409001210a464182d701aa0104030c0a101360f4402584311a820724388404197ce2f9405d8009005e015c0ce8c8301aa19341968d430812016c12b80ef1a5a093412a804080af350c05d802f0352062468781871a4e01d40c58d3f02f236740d5840900b600242148be517ce320c16b80d5025e33ac04e8dcf0d6e0f441038d3d026209ac6a58e4b0b4a390c32f402f9a86102402d8009085202ec0ac816b02ca05cc6758d2701d2320c16b80d5025e00e46878189005e06b402f80571a820d5423e8d4900c234fc1c680750dfa390c7018791028a352c24982b108463512030c03901162b140db405f82fe11f46a44057865a320c06a807517ca2f9c02b880f0d1634fc69e826b158a1db202bc04b017618fc1fb8d2d13121fcc12680419a7a1fbc5e08d3a805f002464180d502ca349c0b881731a86102402d80bb17ca2f9c28185111a9218ac0bf802f1a82012c31f83f70fe6027c01d8d3d049a39fc03b8d3a805f00240b28d2702d633ac64185031a92144427a803908520b5c6a1802f0082351424983ba80832f9c004817317ca05c43158c8301aa05ac67581651a4e03a40ac8d430812016c1f68769036634ec3f7865b0d3634fa017c0d5081207e2014cd4310460e446a281970625005e6e7804702d602740ab81b48013005c0148d0f00123504641812f19d611cc020811b0332228200bc0410052343c02b8ccf01a202ec5f28be7190604bc675869b1a7e005c0d3823d00be05640b6816f0a061444693862b1a9203ac0174017801235040148d0f190604bc6758473009e005c0d1811e802f01041a780291a1e2f9405d8c83025e33ac34d8d3f0302015c66780d117ce06a40ac81630d5a349c07580171a9200be205865b1a7609146f0401781a201cc05d8d430812196c69d801700d2352c6a2827914662482014cccf031201841238ceb007e1ba4693815b008204b4014821f01a210a46a1805b005e351416b86f8805f06241238ceb0dd2349c0ad812d01ca00bc05d807d1a7e196c070407d831204b4014833f057e022c19485f10c920e9a030cccf00123504020807d010e0564675803f01a201cc2148c8300aa11e423e8d4305ae352421e86f91a8a02041ae80ad0d3634fc030818504e2014429f8235116d02b62fc8be517ce072a043cceb08660ad40c480bb034e0cb419f8d3f04de053c1538d2702b61a8c070407f990600dc027842906ba35146a182d717c6369203ec009008a3502020c42905ae01040ac8ccf190600dc69e807d1a5a1fbc05688df086d01f60208159199e00246a08c83006e34f40688051043619ac7318229010e34ec1178a24808b03c413e4041990601041d4844a80830e5469e8ccf00e610a405d8c83158a00dc21b8673033e128c21e80d709ea06a40bc818b064209ac69f4009999e0f8c1b384290082002434d807c8013087c641805507c603440398be517ce1a6c69f807f045e1afc33d8e63094616d427a88a1069e0d1c0048c3d02f2062450f8d0f04e204bc1228ceb040a18aa004c347069e08bc35f86751a7e087c5f28be703320c1c004827104f209146a5862b0d5a0bdc211816719d635246a280451a4d002669f80d100e602ec29f8009030205f46a48d0f1a4e108407c82f5172101fe05d829880fb34fc03e807f0102349c69d83fb05e22002020cc831a7a333c11883e30cf215f4020822f035d08c672182278462350a10fc40d0816352c17b8d488393390c34840e1845a34ea05dcd43017602f40708d470562333c1198d45043e02ec05e82b1199e037c69e8227017602f41588ccf1906037c69e81c90afa19e473f821a846703846a380df1a7a02ec05e82b1199e320c0e4822717e6099a113c22f047606be11981af1a59087e1e883e31692350201dcc830fde00ec696421b84320f220fac3a51905072607082d6835f1c6c69d41a19a92066e23e8d0e829701a409f800a828f05dc10d8724826700341a8412384ca09ec51e40958292105413f406185ce0b6a019c5c90b1a087c177837b00660fc4010844b073a0a0a019c6090b921704303806107ca2c6c141802108460e742a482f3028d00c604a8123006600c400f850f0265048e04a809905fe16342ef8123087214347028b92824702642c6823f012a133c1ff814b0bbe0bfc1d98f230f8a048c2888248829706840cd82ff0b1a177c0d783a30a0e05340ee8816812b0ecc26789cb16e607d41fc821f1636089c04a8a730392052c11e822d0f89089e1d984cf1396089c0a6825887f30ecc5b981f50bbe193c5ff821f16bd07d600580e103e909660ee825887670ecc04080b70182068c0fa43b3899e177c103858d07f21f1434583b30b8217240a3854908b907d600586e306f61122059c0b30202363c36286c71ce61bb40fa86868167133c04c82ff016605da1e3c49d078d007600e86a888bb00340844459801a28d2229c453128d115613f897888a7114c4f68b2f1301114e4b789ed133d112e0068ab0882b3c8c2d041dd83be077401a4001800201aa06cc0d91619101e028804b174d0ffe03d808107fd0f4e2ee84da87770f4c38783ba87a7101c1e985b48763387c6fd84150762) (q (ReplayFast.packedGroup 6 0x960128219042a31fa013c64b04060c742ac40259922085c69a4011852e15cc19c841680130a5c16986970672082a001c00d005629cc0318bd50b1a170c28c81ff0012004412e80db12f2082c00a85910212000c17640158416052404a859f06960cea008c24308a900262c68a7300c62e9a003c43b0401000e02e84188003350c64183a1004a33ac01c8003002205640008d451a860d6402d8079000e2f945f380091046029c6678a910d1205943398d2700de2dec07480d3002a044469e81d107fa34b4024864480070b5c6a38003000235146a18823152219cc0128ceb000e2dec64140119a8600046a2802519d6001c0088d4719060b5c01c80d5004d00462878011031202ec0d440119a1e350c0008d45004a33ac0038c83007200a400888228053320c1d08d4280231c045488d990ce60a0414d400381aa320a000c0bb0002333c001841b07ce143c22340039a8e000c6a08007002219a401b4011800601d46a040018106320c0668c83000635040128ceb000e350c3cd80010cd237ec70f8691016210f414d819a8007000c0088cce804f0efc035400387d6012c1ae8007070e000c222805e8007350c02583eb01761bec4c4835d004a33ac0038395075612146418d47071600e406a840914e601ac02280030cd21c440728dfb007600a4687847d029900461ae8081000e02ec01383950756350c6418d4701aa0f6c20480450cd21c446fd838d07220044189803b084605746874027804e351c20d83e502a5009e64180d1004e350c204802519d600fc1ae80070cde01ac70b86690cd619cc6fd8e6309460e34008803b1a1e11f46a4803d1a4e05fc0ad85770112122c1e88b38807b0d746a1802701a2001c0128ceb007e01ac33984a3081219a46fd838d002200ec687818f010202ec01e8423019100f66a18409000e0094675803f01a201ac3348dfb06260e4201dc0070cde3664204825f044a349c6a48653078d009e21482d6804b0094034802702d6333a01bcb231905009e6418037004e35040278159004a001c0b18d270076343c2878d4700fe0b5c02a83d1070d00ee003817b007614146a4825f0d1a380c5e3848b0926360c6a2403b81d605ec00386331a8e320c01b80cd0cea24840448d4507a20d741c34027804a05640038c830d4200ea012c041004a001c1ca807302b200f41e8802707ce333c0308d410086320c02ac3db019a1a7a01ec02500ae009e0308d4100820e540138d4500aa03c4641803d0232011c0268071199d00f60308d41190600f46a28041072a001c0ac8077199e0f6c06683dd0d3d01de02a847d1a923514012800702ea05a469383190926233a02acd0f00aa3512038cd2d0416148c1b7405580c235040208395000e320c6a1840f0012208c0828ccf0e022b141058d9900aa21ea030c0250756010202ac16900a9011664180071cfe0f6c0388ccf158a16e410540259a8e01041ca8027000e02ec0308d41009e320c6a18045033e04646c88d4901ca343c0128224808b351c64180d51a86001c0ac816b02c6333c693803707b619a433580b51cc6022449083d11a8a09f402280e51a1e05ec1d881450c1e3522030cc83004e046c003815902d6018203acdfb044d01ce013811a80c31a84667405f8516351a020c489004f12140208d4700be01046a384731a8207d42308007190600f4591866b091a009c6a1405f88e63504080800707be0f8464183a5112224a445f40418082121422040578176106c223405584be349a020c3d108c2001c5f384731906350401e8d430f36009c250867307b601ac66780d304a634f2004c359081e22c41ed4007800e333c64180cd00aa01cc0048d470176143c02081a9033e05e40c58d3f00ae0e541d58d43087a35041aa838d1c862a44725867304d609c41e48d3d0482082a02bc0bb0012351c287804102aa06a2020c0091a8e143c0038ccf190600dc06680bb02b2010422484410836107c1e88d431a8a352c04483590cf2390c07140418012351c1d58d411a860d54015839502b2143c0038ccf1906033403980bb00ae086c1e48d3d0416228434d80410482066469f8d2704e201940b18d4b19d6065409781850341015e0038ccf190600dc06680091a8e02ec334866b1bf6398c40c80891a960f4420f8446808300ac6a18007199e320c06680730012351c450869b033234fc032817d1a960c4c13c81e4805f10ac2444007990600246a3804107ce35141fa83d1005e0594693816b19d603a40b9815917ca2f9c0978d0f07e6017c23e880f0d16352469f8d3d0822124c13580d3000d010602080091a8e1104017816b19d6320c0978d0f0012351c1f9847d1a92062403d805700ca0cfc1a781ef1a960ee4189854d1a7e082c28940578012351c017816b19d6320c6a183ab1a820d541ca812f1a1e11f421e81651a4e062401c807501d201ec69e8ac501a607f437b82f906250106004803b8a1e351a017c0091a8e02ec017850f035100be64180550012351c06e8d4117ce05e40c3818d031606246938d491a7e343c03a812f19d6094c04e8d3d07a20f9c069826b1a8a0d5c208849503750026641803b005e02ec004850b0351002601d802f00122f9c0c5818900ee343c0d5812f026e1adc675403b805e350c2048009085202ec02b84f500ee069c02082d7014a018405d802f00ae) (ReplayFast.packedGroup 6 0x3940bb814304862fe2027c8a10d0a0c1c17481990077188431186170bc2187c08d803a8097177c1114045801a2c3a021c5df0aa900ee065805e806b177c0f182e9179e0034229400982020022017cb8f00b100b60068af080130024375832e80530404004401b93b623cc04289808033046c2f080f68027075402c4011890a120c002801108820ba40344011890a00c4111400f801a00140078139001e133424185f1090a0014031844f00220bac5b9843f00320b441b080291abe070c1658473099a058400940198b1e026411f879906e62c6a008c00f099a121401d8222801f181c031848f0c96054424185f1090a113c2f08341001e1634111400f80c6033c61e800e800b12141118019003616340318263000a04a414f82ba800b018c00280190fee004428e844f004e17e4016846f059207fc19e82e2805b006c2c682ba8037001400c87f70a4e120c0ef84850022146c28e8063005a006c3ab82a3005e07746cb80b7088601aa017c5f9008610d2016c5270b1a1784266824f0686109a00dc01105da001400c844f004e16342fc85e105c211c419a8dc305c50046242800500321fdc28d851d089e009c03185e100221314265802d0036104a016c58d016e030413184430a4e0dfa008c01900c61784002844f004e1fdc28e851b0b1a006c0168413002209b2016c5e10bf200142278019004e08ac09487f70a3a146c2c6801b0826013c01a8a0f10be2fc41894029878200a46af4019803200cc304858d06c60f1200cca4701d9001615385f900c600b400c8483000a00bc028804b080e186411680cf04b6048419f823c805f0014016848509060114023808f01260af40174045800a00b424180190b9a17e422785e1008a013408a81ab06160e5a022c005005a121424185d1131a0064227802f050e0c2c3128056800b00b402285d1131a121400240458e6229fc750824a805b120c016805500da00ac2428b730b1a113c2f0806f008a168c00282a904960d92022c2a70ba217342fc835b06a6168416a804480df01b42c682a7083a01540158b73031a0ac41608bfa80db01542e6802d0d6606aa02ac05500cf12141114057854e17342fc8063089e17840e583ae80ab17442c6802b0552173414f828d00c600b40a8829101b217846ff80df09fe01b4431402d89061864031802d05ce109c1a78b52805b186c30c85cd00c61784016868b00aa039c20e800e80ab173430d86190bc200b43458055172a18641538063045a0eba02ac5e10c3618642e6802d0d1617e4031844f02d6072c130402d854e00b403886190ba2173403185e10356015c02a816b00ce04ac0c6818b05b201146e140558c3606ac038861900c6113c106806f00aa0d7c033c23d00cd015e30d82a7035618642e685f900c6113c2f08ba704e6027402b806e80e30d34176406f97122dd45a5406d82560b3c16281da80d7042c225403596a600d2034c0910895019e20e8260800700ac001400788ea2d3c29882a1056625540ea898e8007000c033831d000d019e24280670a320c040e78069009204cc035806d110e2c740f4406d82660ab2035c133064e2b845a181e714ce087445740698a3214740ef82ed0725019e24280070d06064c2ef84770e1a0a740248023039e2384570811d15e1001e176800680c30f5c5d480311685017e5c28b870c5501760de81be80af015c0b2833680b7076402cc00d12f1015e0c382b080ab062c16e404f8a320fba024c00d13ed01162fa839e808703ec07e4041821e113409d80670e261c8a01fc369089500f6083815e8077177c456402f805e06aa01ccb0f06122a4a01bc7eb006e00e4152828e807300dc06184230da500de352818b06461fac0d280c709c212f40d182b9041100a61da88dc804f177c576402588a62f3a00ac2e9000100462ef836c800307b40004009899e0bfc04c81470189001e00380b9000200440118b050a760054012800919ad009600380010172008c582853b0422325a00ac0070866000c01582b703ba1c6a004c0070172008c0008b050a76325c00380010172008c582853b056a0e540048d4e802303b40038003005610cc2fc85df00920c340368db705ce11fc16f40098cba0f22003c02b0bbe001c28c8003037a07340768b7f150a2adc1728487075a107c13b40079b86000e00689790056177c00385f50e4e049c517851901720dc4308800908ae001c05c8a2f0c22049c2ef851903d6003401585f5156e1c9c1b880090ba609440fd80030c4e189430c83e90022166c00a80df08b609f4174802506620c92012cce719e6084c6344015819e0322008c0070e4e177c006802b0bea049c28c80b9156e0dc451786110012116c00182cd0b4639ac0dc8479063e0cac00886cb05d60492008c2e900b10026187852a800f000c0f5800d0012001c2428aba8013177c3048457001200442cf8149040617e41c4401188ae18242f884e900220a5c00a8027151d00461c4827e8013164408486430c320f2c004851d03fe09fa003c003001a00942c88109000e0a5c0088696800f003401281090be21644001827f000e0edc10182c7063a07c464682171a65001e00681090056186432582bb04d20bb40034025805209fc01282030b3e17e42d08027017a031c24381ac805307ac0068003052e06e42d08149040615cc24289130731))) (q (q (ReplayFast.packedGroup 6 0x8c0364007826612ac01b400580e6024c0248061011201d400281b100f5001604a8063006600140308025059201ec043808900ea002c01c864f00ae02ac05d4005812a0124030808900ea00142f880070c96010403d4005808a00cc025807d009201840448075005601bc007807b012e2ecc1c786c50d9a00940438d7109e6001405085eb09a200b409a803d014d00160438519000a01441ba80ad0609003e019804b001e2a14244400f8142116402c82030029002e00580a700ea01ec0868191006d002e053813300ea002c08680610189002e03d80a700ea04340998003032201c404a80070355000e037807b00920a8400080750116003c2f880030c96181c02c813d001a16340538a29010e01e4008800b05f60d4a007c04900f6181400784f5000204cc0398913002f0f546d5802f00d9000e007807b0c0a01cc024800300ea07dc0534003801e13d4024807b014a01cc30285dd00061344242809b09f1000e001800f09ea012403d80a500e618141508b4f020201a403585dd0eb639cc02f8065026a2d243b1842306060ef404c4003801e13d4024807b014a01cc30282a10bba11d429e875b1ce6023c58a808b000201d4063800300b60032001c01700da018c03d8049054201cc007860509ea029458a81cf0b1a000c5858458802f01ec02482a100e6003c30284f5014a2c5400b8285001a000c22c400f80f6022c024807d006e000403a8487001e00fc1a2401185fa02a401a400f821a029a003c02500a9001604380268003019c00282e9090a000424187570136110464c80b71ab500060008381090a030c5014001820200140008589090607cc22c80a5134e0122000c001090a00142278011079a0ba40768027003500061c18483090a007c2388005089e110404d8007185234e400e80270142006400785f10092010c0518001013e032200ec01f003a001407a82aa803f02fc2428011000a01bc0308483003e0bac22080bf0136040461380cb00ed007e0088005046e121424182210882026c23980070171006622e8b3e800f0ba4002c067000a113c003801909060e041bb837d017a026c010801b0a32013c6f0827503c2024403f8bed01020754698401b816a028200cc01b000e019c2fc8005089e007c01d80470c4a162c2428287022e006409480f30a32033406080ae808f019c22780050bf2001c00d801f057500ee3088400803f1bfc0f081170076184c143401b890600140f98061089e2f3408080070bf2006c0e781e10076021402483d3095201f200dc067089e2f34089802b0305001e033844f070a01742428067070a007c0268bd10906020c00280950202011c03786010882026c00d80070091007e002848300ce0e1400f80a7089e1d5c14384410c4a184c04680b10182146411c828d0116145c19982c500a5033622781030ea102e66ac8c990172356a065c0a50189032604d844119b5031e01f8ac2818b2a2403d40c3816a088c28c80a0818302d44f788d9125e03fc5354065811a019205ec37d062102d605a8058817704d401640b98736112a05bc3a1089502d62af844a8163122c1e2402d863600b2057c317005902b61e1802c8157137c01640a9898600b2046c4bf0059021e22b802c810b1824016401b8bba006c5b84083810a120c041408580ea12e4044408380fa12d404440438c0e010c1004077811a279c041808500ee021c25981d280f313a4016400183aa000403c400d801a2c0200dc00d0035029e00688e0800f00340034039801a00e2052c00d085902860068b04813f00341ec409d801a259a04dc00d05a1026600681c4812b00345a14093801a0f5a048c00d0fc5023e0068a92811b00344ed408b801a2b22044c00d1265021e00689cc810b00344e14083801a26d2040c00d0f8101fe00687ca80fb003457e407b801a29d203cc00d130d01de006898080eb00345704073801a2ea2038c10d15110186006806080df0034584406d801a2692035c451005901a6151802c80cb0c54016405f8a8600b202ec115179900260f381cf0011015e08787228097163c263804a80530f3c6c781cf005100de01b802c8017002c1a040558016081a028c00b061d013e005836a8097002c3f840438016071a01dc00b038100d6005862a804b130401640238ed60162004c0090245005e2c384fc8017005c0058059004600945f0402380b2086402c8017004a2cda00bc035001618842ef86230c3e005c60a8043037a00ec02e81e3181e100c5b28023075d010e0058017167a2f2c10b8058807701440554017802e00d45a6800b0c42177c311861f00b2085459981bd015601740f1805108062c9c1d78b4700472efc1f18023159100d601d841f0b4600ec01a802b0b6e185c16183528077177c2dd85b70a92155201ac02b027d00960058211041e2cf200bc21900b1002e45085b70b7e005c005869b118d002e45083490086005c45086210bbe16ec31186170bc2187c0158023004a0a4c3b2822315c210bc470810d00be046c5528199015201940058378804b177c0f18024802f00d40278405018e010c0258395001a228414986850a6a18842ef85bb0b6e188c30b85e10c3e0ba44708c21168200ec1c886fd1c060cfc60e8055173616f40978141084a10840a5805f052a2a94046801680ab00ec0ac86210c461ba40968247176a) (ReplayFast.packedGroup 2 0xc430280170091000e00181a30106001c03a400980ea022c25b8007800a0124007807a80070124001809d010600140624003800a01d4047800b008a000c003804900f600240058045009201d4003800503ce0124009806c80170124047862d00ea001403d80390016022c25b800f80e2029a005c07b0166)) (q (ReplayFast.packedGroup 1 0x1ec30280030266002403a85db000a11d42988533000e00a402440078006001c006807b0266001402481d703cd001e00280750bb6002403d80030266) (ReplayFast.packedGroup 0 0x1009201ec03a80030112181400282ae8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26393 : (runProg 6 (evenMask 217) (s26393,get4 s26393 0) p26393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3962 := (m.poolC true [55] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h52 h56 h64 h68 h76 h80 h84 h87 h90 h93 h99 h107 h108 h117 h120 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s26393 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4380 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z967 u84 84),(R Z5423 u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1975,(R Z6468 u99 99),Z1975,Z1975⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4750 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1193,(R Z5615 u124 124),Z1193,Z1193⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z6807 u68 68),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,Z3385⟩,⟨⟨Z440,Z4965,Z440,Z440⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R (R Z5860 u56 56) u120 120) u124 124),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u108 Z2485 108),Z7146,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3647⟩,⟨⟨(R u7 Z722 7),(R (R Z5206 u90 90) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1755,Z6124,Z1755,Z1755⟩,(R u62 Z2777 62),(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4494,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1044,(R (R Z5485 u56 56) u120 120),Z1044,Z1044⟩,⟨(R u71 Z2018 71),(R (R Z6542 u28 28) u99 99),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3205 126)⟩,⟨⟨Z297,(R (R Z4809 u76 76) u117 117),Z297,Z297⟩,⟨(R u57 Z1242 57),(R Z5685 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2344,(R Z6857 u68 68),Z2344,Z2344⟩,Z3446⟩,⟨⟨Z499,(R Z5017 u117 117),Z499,Z499⟩,⟨Z1598,Z5934,Z1598,Z1598⟩,⟨(R u121 Z2548 121),Z7267,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3735⟩,⟨⟨(R u80 Z799 80),(R (R Z5304 u56 56) u120 120),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u52 Z1828 52),(R Z6208 u99 99),(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R (R (R Z2874 u87 87) u117 117) u120 120),Z4084⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4580 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1103,(R (R (R Z5518 u56 56) u93 93) u120 120),Z1103,Z1103⟩,⟨(R Z2077 u120 120),Z6628,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3259⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4856 u56 56) u76 76) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1364 u28 28),(R Z5730 u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2382 126),Z6896,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3547⟩,⟨⟨Z618,(R (R Z5071 u84 84) u124 124),Z618,Z618⟩,⟨(R u80 Z1642 80),(R (R Z5990 u28 28) u68 68),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2629,(R Z7589 u28 28),Z2629,Z2629⟩,Z3824⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1897,Z6276,Z1897,Z1897⟩,(R u121 Z2954 121),(R (R Z4184 u84 84) u124 124)⟩⟩,⟨⟨⟨Z158,(R Z4702 u124 124),Z158,Z158⟩,⟨Z1126,(R (R (R Z5563 u56 56) u93 93) u120 120),Z1126,Z1126⟩,⟨Z2136,(R Z6734 u68 68),Z2136,Z2136⟩,Z3331⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R (R (R Z4901 u56 56) u76 76) u120 120) u124 124),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1392,(R (R (R Z5786 u56 56) u120 120) u124 124),Z1392,Z1392⟩,⟨Z2430,Z7082,Z2430,Z2430⟩,Z3596⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z5167 u84 84),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u65 Z1695 65),Z6052,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2680 52),(R Z7762 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3876⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5381 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1936,Z6406,Z1936,Z1936⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4306 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4392 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z973,Z5432,Z973,Z973⟩,⟨(R u7 Z1984 7),Z6492,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z269,(R (R (R Z4781 u56 56) u76 76) u120 120),Z269,Z269⟩,⟨Z1203,Z5631,Z1203,Z1203⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),(R Z6813 u68 68),(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,Z3413⟩,⟨⟨Z453,(R (R (R Z4976 u56 56) u93 93) u120 120),Z453,Z453⟩,⟨Z1557,(R (R (R (R Z5869 u56 56) u117 117) u120 120) u124 124),Z1557,Z1557⟩,⟨(R u108 Z2491 108),Z7158,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3665⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5224 u93 93),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1762,Z6136,Z1762,Z1762⟩,(R u62 Z2792 62),(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4514,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5495 u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2030,(R Z6552 u28 28),Z2030,Z2030⟩,(R u126 Z3209 126)⟩,⟨⟨(R u7 Z308 7),(R (R Z4818 u76 76) u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1277 121),(R Z5696 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2351 62),(R Z6869 u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3456⟩,⟨⟨(R u107 Z535 107),(R (R Z5033 u56 56) u120 120),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1604 u87 87),(R Z5956 u68 68),(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨Z2605,(R Z7333 u28 28),Z2605,Z2605⟩,Z3754⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R Z5313 u90 90) u93 93),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R u52 Z1837 52),Z6232,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u57 Z2938 57),(R Z4121 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4624,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1108,(R (R (R Z5529 u56 56) u93 93) u120 120),Z1108,Z1108⟩,⟨(R Z2081 u120 120),(R Z6652 u99 99),(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u126 Z3293 126)⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R (R Z4865 u56 56) u76 76) u120 120),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1373,(R (R (R Z5750 u56 56) u120 120) u124 124),Z1373,Z1373⟩,⟨(R u126 Z2390 126),Z6911,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3566⟩,⟨⟨Z625,(R (R Z5087 u84 84) u90 90),Z625,Z625⟩,⟨(R u80 Z1649 80),(R (R Z6004 u68 68) u99 99),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z7594 u28 28),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3854⟩,⟨⟨(R u65 Z853 65),(R Z5344 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1920 u117 117),Z6356,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 Z2958 121),(R (R Z4244 u56 56) u120 120)⟩⟩,⟨⟨⟨Z162,(R Z4718 u117 117),Z162,Z162⟩,⟨(R u7 Z1135 7),(R (R Z5577 u93 93) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2161,(R (R Z6738 u28 28) u68 68),Z2161,Z2161⟩,Z3351⟩,⟨⟨(R u1 Z392 1),(R (R Z4938 u90 90) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R Z5828 u117 117),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u107 Z2439 107),Z7096,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3613⟩,⟨⟨Z683,(R (R (R Z5175 u56 56) u84 84) u120 120),Z683,Z683⟩,⟨Z1723,(R Z6064 u28 28),Z1723,Z1723⟩,(R (R u52 Z2689 52) u56 56),Z3880⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5404 u90 90) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1956,Z6416,Z1956,Z1956⟩,(R u57 Z3022 57),Z4330⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4412 u56 56) u93 93) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u52 Z980 52),(R (R Z5440 u56 56) u120 120),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u7 Z1992 7),(R Z6508 u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3197 126)⟩,⟨⟨Z289,(R (R Z4787 u76 76) u90 90),Z289,Z289⟩,⟨(R Z1208 u56 56),(R Z5649 u117 117),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2308,(R Z6838 u68 68),Z2308,Z2308⟩,Z3427⟩,⟨⟨Z461,Z4983,Z461,Z461⟩,⟨Z1566,(R Z5874 u68 68),Z1566,Z1566⟩,⟨(R u108 (R u80 Z2499 80) 108),Z7218,(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩,Z3691⟩,⟨⟨(R u71 Z745 71),(R (R Z5244 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1790 u43 43),Z6168,(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z2825,(R (R (R Z4040 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4540 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,(R (R (R Z5503 u56 56) u117 117) u120 120),Z1077,Z1077⟩,⟨Z2052,(R Z6576 u99 99),Z2052,Z2052⟩,Z3230⟩,⟨⟨(R u7 Z315 7),(R (R Z4825 u76 76) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1312 u28 28),(R (R (R Z5705 u56 56) u120 120) u124 124),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2360 62),Z6888,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3503⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z5051 u56 56) u117 117) u120 120),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5968 u68 68),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2611,Z7507,Z2611,Z2611⟩,Z3760⟩,⟨⟨Z811,(R (R Z5323 u90 90) u117 117),Z811,Z811⟩,⟨Z1873,Z6248,Z1873,Z1873⟩,(R u57 Z2944 57),(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4640 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1115,(R (R (R Z5539 u56 56) u93 93) u120 120),Z1115,Z1115⟩,⟨(R u121 Z2115 121),Z6680,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3317⟩,⟨⟨(R u7 Z338 7),(R (R Z4881 u76 76) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1381,(R Z5766 u124 124),Z1381,Z1381⟩,⟨Z2401,(R Z6972 u28 28),Z2401,Z2401⟩,Z3572⟩,⟨⟨Z647,(R (R (R Z5111 u84 84) u93 93) u117 117),Z647,Z647⟩,⟨Z1654,(R Z6020 u68 68),Z1654,Z1654⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z7688 u28 28),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3861⟩,⟨⟨Z866,(R Z5352 u90 90),Z866,Z866⟩,⟨Z1924,(R Z6364 u28 28),Z1924,Z1924⟩,(R u121 Z2962 121),(R (R Z4258 u90 90) u93 93)⟩⟩,⟨⟨⟨Z166,(R (R Z4735 u76 76) u90 90),Z166,Z166⟩,⟨(R u7 Z1143 7),(R (R (R Z5582 u93 93) u117 117) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 Z2175 108),(R Z6745 u68 68),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3357⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,(R (R (R Z5835 u56 56) u120 120) u124 124),Z1461,Z1461⟩,⟨(R u107 Z2446 107),(R Z7108 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3618⟩,⟨⟨(R u80 Z692 80),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1741,Z6081,Z1741,Z1741⟩,Z2732,(R Z3903 u84 84)⟩,⟨⟨Z938,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z938,Z938⟩,⟨Z1963,Z6432,Z1963,Z1963⟩,(R u121 (R u107 Z3056 107) 121),Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4420 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u52 Z989 52),Z5463,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u7 Z1997 7),Z6524,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3201 126)⟩,⟨⟨Z293,(R (R (R Z4795 u76 76) u90 90) u117 117),Z293,Z293⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z5656,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2318,(R (R Z6843 u28 28) u68 68),Z2318,Z2318⟩,Z3437⟩,⟨⟨(R Z488 u76 76),Z4991,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1577,Z5906,Z1577,Z1577⟩,⟨(R u121 Z2535 121),(R Z7252 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3710⟩,⟨⟨(R u80 Z787 80),Z5287,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u52 Z1821 52),Z6192,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R Z2850 u56 56),(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4560,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1086,(R Z5508 u124 124),Z1086,Z1086⟩,⟨Z2058,Z6600,Z2058,Z2058⟩,(R Z3234 u64 64)⟩,⟨⟨(R u71 Z319 71),(R (R Z4836 u76 76) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1358,(R (R Z5714 u56 56) u120 120),Z1358,Z1358⟩,⟨(R u62 Z2367 62),Z6892,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3521⟩,⟨⟨Z606,(R (R Z5059 u84 84) u93 93),Z606,Z606⟩,⟨Z1637,(R Z5980 u68 68),Z1637,Z1637⟩,⟨(R u52 Z2620 52),(R Z7526 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3799⟩,⟨⟨(R u1 Z828 1),(R (R Z5327 u90 90) u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1888,Z6260,Z1888,Z1888⟩,(R u121 Z2950 121),(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4662 u56 56) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1121,(R (R Z5549 u93 93) u124 124),Z1121,Z1121⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6723 u68 68),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3322⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1388,(R (R Z5776 u56 56) u120 120),Z1388,Z1388⟩,⟨Z2417,(R Z6995 u28 28),Z2417,Z2417⟩,Z3591⟩,⟨⟨Z652,(R (R (R Z5135 u56 56) u84 84) u120 120),Z652,Z652⟩,⟨(R u1 Z1672 1),Z6031,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 Z2670 52),(R Z7743 u28 28),(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3868⟩,⟨⟨Z879,(R (R (R Z5370 u56 56) u90 90) u120 120),Z879,Z879⟩,⟨Z1928,Z6384,Z1928,Z1928⟩,(R u62 (R u57 Z2970 57) 62),(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4743 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5586 u93 93) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6793 u68 68),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3375⟩,⟨⟨(R u65 Z424 65),Z4953,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1472 u30 30),(R (R Z5844 u56 56) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z7131 u28 28),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3641⟩,⟨⟨Z705,(R (R (R (R Z5190 u56 56) u84 84) u120 120) u124 124),Z705,Z705⟩,⟨Z1749,Z6104,Z1749,Z1749⟩,Z2741,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨Z943,(R (R Z5417 u90 90) u124 124),Z943,Z943⟩,⟨Z1971,(R Z6454 u28 28),Z1971,Z1971⟩,(R u121 (R u107 Z3060 107) 121),(R (R Z4358 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4382 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5427 u93 93) u117 117),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1976,Z6472,Z1976,Z1976⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z247,(R (R Z4760 u76 76) u84 84),Z247,Z247⟩,⟨Z1194,Z5616,Z1194,Z1194⟩,⟨(R u108 (R u107 Z2269 107) 108),(R (R Z6808 u28 28) u68 68),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3386⟩,⟨⟨Z443,(R Z4966 u93 93),Z443,Z443⟩,⟨Z1553,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1553,Z1553⟩,⟨(R u108 (R u80 Z2487 80) 108),Z7147,(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,Z3649⟩,⟨⟨(R u7 Z723 7),Z5210,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1757,Z6128,Z1757,Z1757⟩,(R u62 Z2780 62),(R Z3992 u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4502 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1047,Z5487,Z1047,Z1047⟩,⟨(R u71 Z2019 71),(R (R Z6544 u28 28) u99 99),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3206 126)⟩,⟨⟨Z298,(R (R (R Z4810 u56 56) u76 76) u120 120),Z298,Z298⟩,⟨(R u57 Z1245 57),(R (R Z5690 u56 56) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2345,(R Z6858 u68 68),Z2345,Z2345⟩,Z3447⟩,⟨⟨Z514,(R (R Z5018 u56 56) u120 120),Z514,Z514⟩,⟨(R (R Z1600 u87 87) u93 93),Z5942,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u52 Z2576 52),(R Z7273 u99 99),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3737⟩,⟨⟨(R u80 Z800 80),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u52 Z1830 52),Z6212,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R (R (R Z2875 u87 87) u117 117) u120 120),Z4092⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4582 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1105,(R (R Z5519 u93 93) u124 124),Z1105,Z1105⟩,⟨Z2078,(R Z6632 u99 99),Z2078,Z2078⟩,Z3260⟩,⟨⟨(R u71 Z327 71),(R (R Z4857 u76 76) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1369,(R (R Z5735 u56 56) u120 120),Z1369,Z1369⟩,⟨(R u126 Z2384 126),Z6898,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3550⟩,⟨⟨Z620,(R Z5072 u84 84),Z620,Z620⟩,⟨Z1643,(R (R Z5992 u28 28) u68 68),Z1643,Z1643⟩,⟨Z2630,(R (R Z7590 u28 28) u99 99),Z2630,Z2630⟩,Z3830⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5338 u90 90) u93 93) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1902,Z6284,Z1902,Z1902⟩,(R u121 Z2955 121),Z4214⟩⟩,⟨⟨⟨Z159,Z4707,Z159,Z159⟩,⟨Z1127,(R (R Z5564 u93 93) u124 124),Z1127,Z1127⟩,⟨Z2154,(R Z6735 u68 68),Z2154,Z2154⟩,Z3333⟩,⟨⟨(R u71 Z370 71),(R (R Z4903 u76 76) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1393,(R (R Z5787 u56 56) u120 120),Z1393,Z1393⟩,⟨(R u107 Z2433 107),Z7083,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3608⟩,⟨⟨(R u80 Z679 80),(R (R Z5168 u84 84) u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1704 65),Z6056,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2681 52),(R Z7777 u99 99),(R u52 Z2681 52),(R u52 Z2681 52)⟩,Z3877⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5395 u90 90) u124 124),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1937,Z6408,Z1937,Z1937⟩,Z3018,(R (R Z4308 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4402 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u52 Z974 52),Z5433,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u7 Z1986 7),(R Z6496 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 Z3191 62)⟩,⟨⟨Z270,(R (R Z4784 u76 76) u90 90),Z270,Z270⟩,⟨(R Z1205 u56 56),(R (R Z5635 u56 56) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2295,(R Z6817 u68 68),Z2295,Z2295⟩,Z3422⟩,⟨⟨Z454,(R (R Z4977 u93 93) u124 124),Z454,Z454⟩,⟨Z1560,(R (R (R Z5870 u56 56) u117 117) u120 120),Z1560,Z1560⟩,⟨(R u108 (R u80 Z2493 80) 108),(R Z7178 u28 28),(R u108 (R u80 Z2493 80) 108),(R u108 (R u80 Z2493 80) 108)⟩,Z3666⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5227 u93 93),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1763,(R Z6144 u99 99),Z1763,Z1763⟩,(R u126 Z2815 126),(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4516,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5496 u56 56) u120 120),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2035,(R Z6560 u28 28),Z2035,Z2035⟩,(R u126 Z3210 126)⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5699 u56 56) u120 120),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u62 Z2354 62),Z6884,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3498⟩,⟨⟨(R u107 Z538 107),(R Z5034 u124 124),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1605 u87 87) u93 93),(R Z5958 u68 68),(R (R Z1605 u87 87) u93 93),(R (R Z1605 u87 87) u93 93)⟩,⟨(R Z2607 u116 116),Z7490,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3756⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z5314 u90 90),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R u108 Z1855 108),Z6240,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u57 Z2939 57),(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4630,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1109,(R (R Z5530 u93 93) u124 124),Z1109,Z1109⟩,⟨(R Z2082 u120 120),Z6656,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u126 Z3294 126)⟩,⟨⟨Z334,(R (R Z4866 u76 76) u124 124),Z334,Z334⟩,⟨Z1375,(R (R Z5751 u56 56) u120 120),Z1375,Z1375⟩,⟨(R u126 Z2391 126),Z6912,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3568⟩,⟨⟨Z629,(R (R (R Z5099 u56 56) u84 84) u120 120),Z629,Z629⟩,⟨Z1650,(R Z6008 u68 68),Z1650,Z1650⟩,⟨(R Z2661 u116 116),(R Z7596 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3858⟩,⟨⟨(R u65 Z854 65),(R (R Z5348 u90 90) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1921 u117 117),Z6358,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u121 Z2959 121),(R Z4248 u124 124)⟩⟩,⟨⟨⟨Z163,(R (R (R Z4724 u56 56) u120 120) u124 124),Z163,Z163⟩,⟨(R u7 Z1137 7),(R (R (R Z5578 u56 56) u93 93) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2162 u44 44),(R Z6740 u68 68),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3352⟩,⟨⟨(R u1 Z398 1),(R Z4939 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R Z5829 u56 56) u120 120),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u107 Z2440 107),(R Z7097 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3614⟩,⟨⟨(R u80 Z689 80),(R Z5178 u84 84),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1729,Z6068,Z1729,Z1729⟩,(R (R u52 Z2691 52) u56 56),Z3881⟩,⟨⟨Z917,(R (R (R Z5405 u56 56) u90 90) u120 120),Z917,Z917⟩,⟨Z1957,Z6420,Z1957,Z1957⟩,(R u57 Z3029 57),Z4332⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4414 u93 93) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z982,(R Z5441 u124 124),Z982,Z982⟩,⟨(R u7 Z1993 7),Z6512,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3198 126)⟩,⟨⟨Z290,(R (R Z4788 u76 76) u90 90),Z290,Z290⟩,⟨Z1222,(R (R (R Z5650 u56 56) u120 120) u124 124),Z1222,Z1222⟩,⟨Z2310,(R (R Z6839 u28 28) u68 68),Z2310,Z2310⟩,Z3428⟩,⟨⟨Z473,(R (R Z4988 u56 56) u120 120),Z473,Z473⟩,⟨Z1568,Z5878,Z1568,Z1568⟩,⟨(R u80 Z2500 80),(R Z7238 u28 28),(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3696⟩,⟨⟨(R u71 Z746 71),(R (R Z5255 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1791 u43 43),Z6180,(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2836,(R (R Z4042 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4542 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1079,(R Z5505 u117 117),Z1079,Z1079⟩,⟨(R Z2053 u56 56),Z6580,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3231⟩,⟨⟨(R u7 Z316 7),(R Z4828 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5706 u56 56) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2362 62),Z6889,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3505⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z5054 u56 56) u120 120) u124 124),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5974 u68 68),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2612 u116 116),(R Z7512 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3762⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5324 u56 56) u90 90) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1876,Z6252,Z1876,Z1876⟩,(R u57 Z2947 57),(R Z4142 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4642 u124 124),Z88,Z88⟩,⟨Z1116,(R Z5541 u93 93),Z1116,Z1116⟩,⟨(R u121 Z2117 121),Z6688,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3318⟩,⟨⟨(R u7 Z340 7),(R Z4882 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1384,Z5767,Z1384,Z1384⟩,⟨Z2404,Z6976,Z2404,Z2404⟩,Z3574⟩,⟨⟨(R Z649 u93 93),(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1659,(R Z6028 u68 68),Z1659,Z1659⟩,⟨(R Z2665 u99 99),(R Z7713 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3863⟩,⟨⟨Z869,(R Z5355 u90 90),Z869,Z869⟩,⟨Z1925,Z6368,Z1925,Z1925⟩,(R u121 Z2963 121),(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4737 u76 76) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5583 u93 93) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2177 108),(R (R Z6757 u68 68) u99 99),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3359⟩,⟨⟨(R u65 Z418 65),(R (R Z4950 u90 90) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1469 u30 30),(R (R Z5836 u56 56) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2451,(R Z7118 u28 28),Z2451,Z2451⟩,Z3619⟩,⟨⟨(R u80 Z693 80),(R Z5186 u84 84),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1743,Z6084,Z1743,Z1743⟩,Z2735,(R (R Z3962 u56 56) u120 120)⟩,⟨⟨Z940,(R (R (R Z5413 u90 90) u117 117) u124 124),Z940,Z940⟩,⟨Z1965,Z6440,Z1965,Z1965⟩,(R u121 Z3057 121),(R Z4354 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4458 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,Z5466,Z1023,Z1023⟩,⟨(R u71 Z2007 71),Z6532,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3202 126)⟩,⟨⟨Z294,(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),Z294,Z294⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5661 u124 124),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2320,(R (R Z6849 u68 68) u99 99),Z2320,Z2320⟩,Z3439⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4992,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1579,Z5918,Z1579,Z1579⟩,⟨(R u121 Z2541 121),(R Z7258 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3713⟩,⟨⟨(R u80 Z788 80),(R (R Z5289 u56 56) u120 120),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1822,(R Z6194 u28 28),Z1822,Z1822⟩,Z2868,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4570,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1088,(R Z5511 u93 93),Z1088,Z1088⟩,⟨Z2061,(R Z6604 u99 99),Z2061,Z2061⟩,Z3247⟩,⟨⟨(R u71 Z320 71),(R Z4837 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1359,(R Z5715 u124 124),Z1359,Z1359⟩,⟨(R u62 Z2368 62),Z6893,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3522⟩,⟨⟨Z609,(R Z5065 u84 84),Z609,Z609⟩,⟨(R u80 Z1638 80),(R Z5984 u68 68),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u52 Z2623 52),(R Z7568 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3801⟩,⟨⟨(R u1 Z830 1),(R (R Z5328 u90 90) u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1893,Z6264,Z1893,Z1893⟩,(R u121 Z2951 121),(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4664 u56 56) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1123,(R Z5550 u93 93),Z1123,Z1123⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z6724 u68 68) u99 99),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3324⟩,⟨⟨(R u71 Z363 71),(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1389,(R (R Z5780 u56 56) u120 120),Z1389,Z1389⟩,⟨(R Z2423 u43 43),(R Z6996 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3593⟩,⟨⟨Z657,(R (R (R Z5145 u56 56) u84 84) u120 120),Z657,Z657⟩,⟨(R u1 Z1674 1),Z6032,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u52 Z2674 52),(R (R Z7749 u28 28) u99 99),(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3873⟩,⟨⟨Z882,(R (R Z5371 u90 90) u124 124),Z882,Z882⟩,⟨Z1930,Z6392,Z1930,Z1930⟩,(R u62 (R u57 Z2971 57) 62),(R Z4294 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4747 u76 76) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1182,(R (R Z5605 u56 56) u120 120),Z1182,Z1182⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6795 u68 68),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3380⟩,⟨⟨(R u65 Z428 65),Z4954,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1541 126),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R Z7132 u28 28),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,Z3642⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1750,Z6108,Z1750,Z1750⟩,Z2744,(R (R Z3980 u76 76) u84 84)⟩,⟨⟨Z958,(R Z5418 u93 93),Z958,Z958⟩,⟨Z1972,(R Z6456 u28 28),Z1972,Z1972⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z4360 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4383 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z969 u87 87),(R (R (R Z5428 u56 56) u93 93) u120 120),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1977,Z6476,Z1977,Z1977⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z267,(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),Z267,Z267⟩,⟨Z1196,(R (R Z5629 u56 56) u120 120),Z1196,Z1196⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z6809 u68 68),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3388⟩,⟨⟨Z446,(R Z4969 u93 93),Z446,Z446⟩,⟨Z1554,(R (R (R Z5866 u56 56) u120 120) u124 124),Z1554,Z1554⟩,⟨(R u80 Z2489 80),(R Z7153 u99 99),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3651⟩,⟨⟨(R u7 Z725 7),(R (R Z5219 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1758,(R Z6130 u28 28),Z1758,Z1758⟩,(R u62 Z2781 62),(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4504 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1049,(R Z5490 u117 117),Z1049,Z1049⟩,⟨(R u71 Z2023 71),(R Z6548 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z304 7),(R (R Z4813 u76 76) u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1248 57),Z5693,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2346,(R (R Z6864 u68 68) u99 99),Z2346,Z2346⟩,Z3452⟩,⟨⟨(R Z515 u43 43),(R Z5019 u124 124),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1601 u87 87) u93 93),Z5950,(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨Z2585,Z7278,Z2585,Z2585⟩,Z3739⟩,⟨⟨(R u80 Z804 80),(R (R (R Z5310 u56 56) u120 120) u124 124),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1831,Z6216,Z1831,Z1831⟩,(R (R Z2876 u87 87) u120 120),(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4586,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1106,(R Z5520 u93 93),Z1106,Z1106⟩,⟨(R Z2079 u120 120),(R Z6636 u99 99),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3261⟩,⟨⟨(R u71 Z329 71),(R Z4860 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1370,(R (R Z5744 u56 56) u120 120),Z1370,Z1370⟩,⟨(R u126 Z2386 126),Z6900,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3563⟩,⟨⟨Z621,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z621,Z621⟩,⟨(R u80 Z1644 80),(R Z5996 u68 68),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2631,(R Z7591 u28 28),Z2631,Z2631⟩,Z3833⟩,⟨⟨(R u65 Z849 65),(R (R Z5339 u90 90) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1918 u117 117),Z6292,(R Z1918 u117 117),(R Z1918 u117 117)⟩,(R u121 Z2956 121),(R Z4240 u117 117)⟩⟩,⟨⟨⟨Z160,(R (R (R Z4710 u56 56) u117 117) u120 120),Z160,Z160⟩,⟨Z1128,(R Z5565 u93 93),Z1128,Z1128⟩,⟨(R Z2157 u44 44),(R Z6736 u68 68),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3337⟩,⟨⟨Z387,(R (R Z4919 u84 84) u124 124),Z387,Z387⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5788 u124 124),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2435,Z7084,Z2435,Z2435⟩,Z3610⟩,⟨⟨(R u80 Z680 80),(R (R Z5170 u84 84) u124 124),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1706 u99 99),Z6058,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u52 Z2682 52),(R Z7798 u99 99),(R u52 Z2682 52),(R u52 Z2682 52)⟩,Z3878⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5396 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1951,(R Z6410 u28 28),Z1951,Z1951⟩,(R u57 Z3019 57),(R Z4310 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4408 u93 93) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z976,Z5435,Z976,Z976⟩,⟨(R u7 Z1987 7),Z6500,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨Z271,(R (R (R Z4785 u76 76) u90 90) u93 93),Z271,Z271⟩,⟨(R Z1206 u56 56),(R (R Z5644 u56 56) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2299,(R (R Z6829 u28 28) u68 68),Z2299,Z2299⟩,Z3424⟩,⟨⟨Z456,(R Z4978 u93 93),Z456,Z456⟩,⟨Z1562,(R (R Z5871 u117 117) u124 124),Z1562,Z1562⟩,⟨(R u80 Z2495 80),(R Z7205 u28 28),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3689⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5231 u93 93) u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1787 u43 43),Z6148,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u126 Z2816 126),(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4524,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z5500 u56 56) u120 120),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2041,(R Z6568 u28 28),Z2041,Z2041⟩,Z3211⟩,⟨⟨(R u7 Z311 7),(R (R (R (R Z4823 u56 56) u76 76) u93 93) u120 120),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5702 u56 56) u117 117) u120 120),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2356 62),Z6885,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3500⟩,⟨⟨(R Z540 u76 76),Z5041,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1606,(R Z5960 u68 68),Z1606,Z1606⟩,⟨(R Z2608 u116 116),(R Z7491 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3757⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z5315 u90 90),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R (R (R Z1867 u68 68) u99 99) u116 116),Z6244,(R (R (R Z1867 u68 68) u99 99) u116 116),(R (R (R Z1867 u68 68) u99 99) u116 116)⟩,(R u57 Z2940 57),(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4636 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1112,(R Z5537 u93 93),Z1112,Z1112⟩,⟨(R u57 Z2089 57),Z6664,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z335 7),(R Z4867 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1376,Z5761,Z1376,Z1376⟩,⟨(R u126 Z2393 126),(R Z6922 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3569⟩,⟨⟨Z632,(R (R Z5107 u84 84) u93 93),Z632,Z632⟩,⟨(R u80 Z1651 80),(R Z6010 u68 68),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z7613 u99 99),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3859⟩,⟨⟨(R u65 Z856 65),(R (R Z5350 u90 90) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1922 u117 117),Z6360,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u121 Z2960 121),(R Z4254 u90 90)⟩⟩,⟨⟨⟨Z164,(R (R Z4726 u56 56) u120 120),Z164,Z164⟩,⟨(R u7 Z1139 7),(R Z5580 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z2166 108),(R (R Z6741 u68 68) u99 99),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3353⟩,⟨⟨(R u1 Z404 1),(R Z4940 u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),Z5831,(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2443,Z7098,Z2443,Z2443⟩,Z3615⟩,⟨⟨(R u80 Z690 80),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1734,(R Z6076 u99 99),Z1734,Z1734⟩,Z2723,Z3882⟩,⟨⟨Z926,(R (R Z5406 u90 90) u124 124),Z926,Z926⟩,⟨Z1960,(R Z6424 u99 99),Z1960,Z1960⟩,(R u57 Z3031 57),Z4338⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4415 u93 93) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u52 Z983 52),(R (R Z5451 u56 56) u120 120),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u7 Z1995 7),Z6514,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3199 126)⟩,⟨⟨Z291,(R (R Z4789 u76 76) u90 90),Z291,Z291⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5652 u124 124),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2313,(R (R Z6840 u28 28) u68 68),Z2313,Z2313⟩,Z3430⟩,⟨⟨Z484,(R Z4989 u124 124),Z484,Z484⟩,⟨Z1569,Z5898,Z1569,Z1569⟩,⟨(R u57 Z2512 57),(R Z7248 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3707⟩,⟨⟨(R u71 Z748 71),(R (R Z5265 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1818,Z6184,Z1818,Z1818⟩,Z2842,(R Z4046 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4544 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1082,(R (R (R Z5506 u56 56) u120 120) u124 124),Z1082,Z1082⟩,⟨(R Z2054 u56 56),Z6584,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u7 Z317 7),(R Z4830 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1341,Z5709,Z1341,Z1341⟩,⟨(R u62 Z2364 62),Z6890,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3506⟩,⟨⟨Z599,(R (R Z5055 u56 56) u120 120),Z599,Z599⟩,⟨Z1633,(R Z5976 u68 68),Z1633,Z1633⟩,⟨Z2613,Z7521,Z2613,Z2613⟩,Z3763⟩,⟨⟨(R u1 Z817 1),(R (R Z5325 u90 90) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1879,(R Z6254 u28 28),Z1879,Z1879⟩,(R u57 Z2948 57),(R Z4148 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4646,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1118,(R Z5543 u93 93),Z1118,Z1118⟩,⟨(R u121 Z2119 121),Z6708,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3319⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4886 u56 56) u76 76) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1386,(R (R Z5771 u56 56) u120 120),Z1386,Z1386⟩,⟨Z2411,(R Z6993 u28 28),Z2411,Z2411⟩,Z3575⟩,⟨⟨(R Z650 u93 93),(R (R (R Z5113 u84 84) u93 93) u124 124),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u1 Z1663 1),Z6029,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 Z2668 52),(R (R Z7741 u28 28) u99 99),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3864⟩,⟨⟨Z875,(R (R (R Z5360 u56 56) u90 90) u120 120),Z875,Z875⟩,⟨Z1926,(R Z6376 u99 99),Z1926,Z1926⟩,(R u121 Z2964 121),(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4738 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),(R (R (R (R Z5584 u56 56) u93 93) u120 120) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2187,(R Z6759 u68 68),Z2187,Z2187⟩,Z3372⟩,⟨⟨(R u65 Z421 65),(R Z4951 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1470 u30 30),(R Z5837 u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2454,(R Z7128 u28 28),Z2454,Z2454⟩,Z3620⟩,⟨⟨Z696,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z696,Z696⟩,⟨Z1744,Z6092,Z1744,Z1744⟩,Z2738,(R Z3974 u76 76)⟩,⟨⟨Z941,(R (R Z5414 u90 90) u117 117),Z941,Z941⟩,⟨Z1966,Z6448,Z1966,Z1966⟩,(R u121 (R u107 Z3058 107) 121),(R Z4355 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4460 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1027,Z5472,Z1027,Z1027⟩,⟨(R u71 Z2012 71),(R Z6534 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3203 126)⟩,⟨⟨Z295,(R (R (R Z4797 u76 76) u90 90) u124 124),Z295,Z295⟩,⟨Z1235,(R (R Z5669 u56 56) u120 120),Z1235,Z1235⟩,⟨Z2336,(R Z6851 u68 68),Z2336,Z2336⟩,Z3441⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4999 u56 56) u120 120),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1586,(R Z5926 u99 99),Z1586,Z1586⟩,⟨(R u121 Z2542 121),Z7264,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3715⟩,⟨⟨(R u80 Z794 80),(R (R Z5295 u56 56) u120 120),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u52 Z1824 52),(R Z6196 u28 28),(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R (R Z2872 u117 117) u120 120),Z4064⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4576 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1089,(R Z5513 u93 93),Z1089,Z1089⟩,⟨Z2067,Z6612,Z2067,Z2067⟩,Z3257⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4846 u56 56) u76 76) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1360,Z5725,Z1360,Z1360⟩,⟨(R u126 Z2377 126),(R Z6894 u99 99),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3545⟩,⟨⟨Z612,(R Z5068 u84 84),Z612,Z612⟩,⟨Z1639,(R Z5986 u68 68),Z1639,Z1639⟩,⟨Z2625,(R Z7578 u28 28),Z2625,Z2625⟩,Z3806⟩,⟨⟨(R u65 Z840 65),(R (R Z5330 u90 90) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1894,(R Z6268 u99 99),Z1894,Z1894⟩,(R u121 Z2952 121),(R (R (R Z4178 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4684 u56 56) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1124,(R Z5561 u93 93),Z1124,Z1124⟩,⟨(R u121 Z2126 121),(R Z6725 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3326⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4899 u76 76) u117 117) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1390,Z5782,Z1390,Z1390⟩,⟨(R Z2427 u43 43),(R Z7043 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3594⟩,⟨⟨Z661,(R (R Z5146 u84 84) u124 124),Z661,Z661⟩,⟨(R u65 Z1692 65),Z6040,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2675 52),(R (R Z7753 u28 28) u99 99),(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z3874⟩,⟨⟨Z897,(R (R (R Z5379 u56 56) u90 90) u120 120),Z897,Z897⟩,⟨Z1931,Z6400,Z1931,Z1931⟩,(R u62 (R u57 Z2972 57) 62),(R (R (R Z4302 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4748 u56 56) u76 76) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1183,Z5609,Z1183,Z1183⟩,⟨(R u108 (R u107 Z2222 107) 108),(R (R Z6796 u28 28) u68 68),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3382⟩,⟨⟨(R u65 Z431 65),Z4959,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1542 126),(R (R (R Z5850 u56 56) u120 120) u124 124),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2480 u16 16) u44 44) u64 64),(R Z7138 u99 99),(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R (R Z2480 u16 16) u44 44) u64 64)⟩,Z3644⟩,⟨⟨(R u7 Z719 7),(R Z5196 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1752,Z6116,Z1752,Z1752⟩,Z2745,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z5420 u93 93),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1973,Z6460,Z1973,Z1973⟩,Z3124,(R Z4362 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4390 u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z971,(R (R Z5429 u93 93) u124 124),Z971,Z971⟩,⟨(R u7 Z1981 7),Z6484,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R u121 Z3151 121) 126)⟩,⟨⟨Z268,(R (R Z4780 u76 76) u117 117),Z268,Z268⟩,⟨Z1199,(R Z5630 u124 124),Z1199,Z1199⟩,⟨(R u108 (R u107 Z2273 107) 108),(R (R Z6811 u68 68) u99 99),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3390⟩,⟨⟨Z452,(R Z4971 u93 93),Z452,Z452⟩,⟨Z1556,(R (R Z5867 u56 56) u120 120),Z1556,Z1556⟩,⟨(R u80 Z2490 80),(R Z7155 u99 99),(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3663⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5220 u124 124),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1760,(R Z6132 u28 28),Z1760,Z1760⟩,(R u62 Z2790 62),(R Z4012 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4506 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R Z5491 u56 56) u120 120),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R Z2024 u99 99),(R Z6549 u28 28),(R Z2024 u99 99),(R Z2024 u99 99)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u7 Z306 7),(R (R Z4816 u76 76) u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1276 121),(R (R Z5695 u56 56) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2348,(R (R Z6866 u68 68) u99 99),Z2348,Z2348⟩,Z3454⟩,⟨⟨(R Z519 u43 43),Z5020,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1603 u87 87) u93 93),(R Z5954 u68 68),(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,⟨Z2596,(R Z7322 u28 28),Z2596,Z2596⟩,Z3752⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z5311 u56 56) u120 120),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R u52 Z1834 52),Z6224,(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R (R Z2877 u87 87) u117 117),(R (R Z4112 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4588,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1107,(R Z5524 u93 93),Z1107,Z1107⟩,⟨(R Z2080 u120 120),(R Z6644 u99 99),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3263⟩,⟨⟨(R u71 Z331 71),(R (R Z4864 u76 76) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1372,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1372,Z1372⟩,⟨(R u126 Z2388 126),Z6909,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3564⟩,⟨⟨Z623,(R (R (R Z5086 u84 84) u90 90) u124 124),Z623,Z623⟩,⟨(R u80 Z1646 80),(R Z5998 u68 68),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2632,(R Z7592 u28 28),Z2632,Z2632⟩,Z3839⟩,⟨⟨(R u65 Z851 65),(R Z5342 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1919,Z6352,Z1919,Z1919⟩,(R u121 Z2957 121),(R (R Z4242 u56 56) u120 120)⟩⟩,⟨⟨⟨Z161,(R (R (R Z4712 u56 56) u117 117) u120 120),Z161,Z161⟩,⟨(R u7 Z1132 7),(R (R (R Z5569 u56 56) u93 93) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2159 u44 44),(R Z6737 u68 68),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3341⟩,⟨⟨(R u1 Z389 1),(R Z4937 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z5820 u56 56) u120 120),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u107 Z2438 107),(R Z7085 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3611⟩,⟨⟨(R u80 Z682 80),(R Z5171 u84 84),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1712,Z6060,Z1712,Z1712⟩,⟨(R u52 Z2686 52),(R Z7824 u99 99),(R u52 Z2686 52),(R u52 Z2686 52)⟩,Z3879⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5400 u56 56) u90 90) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1954,(R Z6412 u28 28),Z1954,Z1954⟩,(R u57 Z3020 57),Z4322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4410 u56 56) u93 93) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u52 Z977 52),(R Z5439 u117 117),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u7 Z1990 7),Z6502,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3195 126)⟩,⟨⟨Z285,(R (R Z4786 u76 76) u90 90),Z285,Z285⟩,⟨(R Z1207 u56 56),(R (R (R Z5647 u56 56) u117 117) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2304,(R (R Z6832 u68 68) u99 99),Z2304,Z2304⟩,Z3425⟩,⟨⟨Z459,Z4981,Z459,Z459⟩,⟨Z1563,(R (R (R Z5872 u56 56) u120 120) u124 124),Z1563,Z1563⟩,⟨(R u108 (R u80 Z2498 80) 108),(R Z7217 u28 28),(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,Z3690⟩,⟨⟨(R u71 Z742 71),(R (R Z5233 u93 93) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1788,Z6152,Z1788,Z1788⟩,(R u126 Z2818 126),(R (R (R Z4038 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4528,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,Z5502,Z1076,Z1076⟩,⟨Z2048,Z6572,Z2048,Z2048⟩,Z3229⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4824 u76 76) u93 93) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5703 u117 117) u124 124),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2358 62),Z6887,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3501⟩,⟨⟨Z548,(R (R Z5048 u56 56) u120 120),Z548,Z548⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5964 u68 68),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2610 u116 116),Z7500,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3759⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z5317 u90 90),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1871,Z6245,Z1871,Z1871⟩,(R u57 Z2941 57),(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4638 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,(R (R Z5538 u93 93) u117 117),Z1114,Z1114⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6672,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R (R Z3315 u120 120) u124 124)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4880 u56 56) u76 76) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1379,(R (R Z5765 u56 56) u120 120),Z1379,Z1379⟩,⟨(R u126 Z2394 126),(R Z6961 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3570⟩,⟨⟨(R Z646 u93 93),(R (R Z5110 u84 84) u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u80 Z1652 80),(R Z6012 u68 68),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R (R Z2663 u99 99) u116 116),(R (R Z7645 u28 28) u99 99),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3860⟩,⟨⟨Z864,(R Z5351 u90 90),Z864,Z864⟩,⟨(R Z1923 u117 117),(R Z6362 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u121 Z2961 121),(R Z4256 u90 90)⟩⟩,⟨⟨⟨Z165,(R Z4730 u124 124),Z165,Z165⟩,⟨(R u7 Z1141 7),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2173 108),(R Z6743 u68 68),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3355⟩,⟨⟨(R u1 Z405 1),(R Z4944 u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1459,(R (R (R Z5832 u56 56) u117 117) u120 120),Z1459,Z1459⟩,⟨(R u107 Z2444 107),Z7107,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3616⟩,⟨⟨(R u80 Z691 80),(R (R Z5181 u84 84) u124 124),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1735,Z6080,Z1735,Z1735⟩,Z2729,Z3886⟩,⟨⟨Z935,(R (R (R Z5409 u56 56) u90 90) u120 120),Z935,Z935⟩,⟨Z1962,Z6428,Z1962,Z1962⟩,(R u121 Z3055 121),Z4340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4418 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u52 Z986 52),(R (R Z5461 u56 56) u120 120),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u7 Z1996 7),Z6516,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3200 126)⟩,⟨⟨Z292,(R (R Z4791 u76 76) u90 90),Z292,Z292⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z5653,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2316,(R (R (R Z6841 u28 28) u68 68) u99 99),Z2316,Z2316⟩,Z3434⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4990,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1574,Z5902,Z1574,Z1574⟩,⟨(R u57 Z2518 57),(R (R Z7250 u28 28) u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3708⟩,⟨⟨(R u71 Z751 71),(R (R Z5274 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1819,Z6188,Z1819,Z1819⟩,(R Z2848 u56 56),(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4558,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1083,(R (R Z5507 u56 56) u120 120),Z1083,Z1083⟩,⟨(R Z2055 u56 56),Z6592,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u71 Z318 71),(R (R Z4834 u76 76) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1352,Z5710,Z1352,Z1352⟩,⟨(R u62 Z2365 62),(R Z6891 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3519⟩,⟨⟨Z602,(R Z5056 u124 124),Z602,Z602⟩,⟨(R u80 Z1635 80),(R Z5978 u68 68),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u52 Z2619 52),(R Z7522 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3780⟩,⟨⟨(R u1 Z823 1),(R Z5326 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1885,(R Z6256 u28 28),Z1885,Z1885⟩,(R u121 Z2949 121),(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4648,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1119,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1119,Z1119⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6713 u68 68),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3320⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1387,Z5773,Z1387,Z1387⟩,⟨Z2415,(R (R Z6994 u28 28) u99 99),Z2415,Z2415⟩,Z3589⟩,⟨⟨(R Z651 u93 93),(R (R Z5114 u84 84) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1666 1),Z6030,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 Z2669 52),(R Z7742 u28 28),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3866⟩,⟨⟨Z877,(R Z5362 u90 90),Z877,Z877⟩,⟨Z1927,Z6380,Z1927,Z1927⟩,(R u62 (R u57 Z2966 57) 62),(R Z4276 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4741 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5585 u56 56) u93 93) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R (R Z6772 u68 68) u99 99),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3373⟩,⟨⟨(R u65 Z422 65),(R Z4952 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1471 u30 30),(R (R Z5840 u56 56) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R Z7130 u28 28) u99 99),(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,Z3633⟩,⟨⟨Z703,(R (R Z5189 u84 84) u117 117),Z703,Z703⟩,⟨Z1746,Z6100,Z1746,Z1746⟩,Z2740,(R Z3976 u76 76)⟩,⟨⟨Z942,(R (R (R (R Z5415 u56 56) u90 90) u120 120) u124 124),Z942,Z942⟩,⟨Z1969,Z6452,Z1969,Z1969⟩,(R u121 Z3059 121),(R Z4356 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4472,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1032,(R Z5484 u117 117),Z1032,Z1032⟩,⟨(R u71 Z2013 71),(R Z6536 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3204 126)⟩,⟨⟨Z296,(R (R Z4798 u76 76) u90 90),Z296,Z296⟩,⟨(R u57 Z1239 57),Z5680,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2342,(R (R Z6856 u68 68) u99 99),Z2342,Z2342⟩,Z3443⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5009 u56 56) u120 120),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1589,Z5930,Z1589,Z1589⟩,⟨(R u121 Z2547 121),Z7266,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3733⟩,⟨⟨(R u80 Z798 80),(R Z5301 u124 124),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1825,Z6200,Z1825,Z1825⟩,(R (R (R Z2873 u87 87) u117 117) u120 120),Z4082⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4578 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1095,(R (R Z5517 u93 93) u117 117),Z1095,Z1095⟩,⟨Z2071,Z6620,Z2071,Z2071⟩,Z3258⟩,⟨⟨(R u71 Z324 71),(R (R Z4847 u76 76) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1363 u28 28),(R (R Z5729 u56 56) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2380 126),Z6895,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3546⟩,⟨⟨Z615,(R (R (R Z5070 u56 56) u84 84) u120 120),Z615,Z615⟩,⟨(R u80 Z1640 80),(R Z5988 u68 68),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2626,(R Z7588 u28 28),Z2626,Z2626⟩,Z3823⟩,⟨⟨(R u65 Z843 65),(R (R Z5332 u90 90) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1895,Z6272,Z1895,Z1895⟩,(R u121 Z2953 121),(R (R (R Z4180 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4700 u56 56) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1125,(R (R Z5562 u93 93) u117 117),Z1125,Z1125⟩,⟨(R u121 Z2128 121),(R Z6726 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3328⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4900 u76 76) u117 117),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1391,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1391,Z1391⟩,⟨(R u107 Z2428 107),(R Z7058 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3595⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R (R Z5154 u56 56) u84 84) u120 120),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R u65 Z1694 65),Z6048,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2676 52),(R Z7754 u28 28),(R u52 Z2676 52),(R u52 Z2676 52)⟩,Z3875⟩,⟨⟨Z909,(R (R Z5380 u90 90) u124 124),Z909,Z909⟩,⟨Z1935,Z6404,Z1935,Z1935⟩,(R u126 (R u121 Z2996 121) 126),(R (R (R Z4304 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4749 u76 76) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1184,(R (R Z5614 u56 56) u120 120),Z1184,Z1184⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z6805 u68 68),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3384⟩,⟨⟨Z436,(R (R Z4963 u56 56) u120 120),Z436,Z436⟩,⟨(R u126 Z1546 126),(R (R Z5854 u56 56) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u80 Z2484 80),(R Z7145 u99 99),(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3645⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1754,Z6120,Z1754,Z1754⟩,Z2772,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z5421 u93 93),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1974,Z6464,Z1974,Z1974⟩,(R u62 (R u57 Z3125 57) 62),Z4366⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26393 ok26393)
