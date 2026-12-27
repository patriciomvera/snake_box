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
private def s27485 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 900814493943660572) (lf 90117) (lf 90117)) (node (lf 125905692565667) (lf 139650862661696) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966989007) (lf 134705745166440) (lf 14966989007) (lf 14966989007)) (lf 9445881521099733975230)) (node (node (lf 95118293049477) (lf 11543412776) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751766673) (lf 1117012562409111638) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101305051) (lf 1071953475719790600) (lf 15101305051) (lf 15101305051)) (lf 3391797)) (node (node (lf 10256777031044682629126) (lf 12483657786) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11732696719620923834398) (lf 1130485979237498892) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1892455) (lf 118759605059606) (lf 1892455) (lf 1892455)) (lf 3408241)) (node (node (lf 8117414157133615890572) (lf 125358956036148) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 56630687883331) (lf 134702523744288) (lf 56630687883331) (lf 56630687883331)) (node (lf 2023635) (lf 107764488126532) (lf 2023635) (lf 2023635)) (lf 139646432870411))) (node (node (node (lf 1335443) (lf 1026922980091314204) (lf 1335443) (lf 1335443)) (node (lf 10920940892388331913224) (lf 8486484168583169130568) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 114912724066449) (lf 1130525565414785092) (lf 114912724066449) (lf 114912724066449)) (lf 3318163)) (node (node (lf 1302667) (lf 125356808290344) (lf 1302667) (lf 1302667)) (node (lf 1387137825643986964) (lf 139652607492186) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123710025195727) (lf 14496088072) (lf 123710025195727) (lf 123710025195727)) (lf 3408193)) (node (node (lf 1269787) (lf 11543429204) (lf 1269787) (lf 1269787)) (node (lf 9371810785588751483038) (lf 1130525561656688652) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7047028777) (lf 828752502127362080) (lf 7047028777) (lf 7047028777)) (lf 3416479)) (node (node (lf 10671579287) (lf 900822185693216826) (lf 10671579287) (lf 10671579287)) (node (lf 57729796874249) (lf 1103486373316771876) (lf 57729796874249) (lf 57729796874249)) (node (lf 8523800663) (lf 999913478834339920) (lf 8523800663) (lf 8523800663)) (lf 981890277923356683))) (node (node (node (lf 11074117765) (lf 112160655720476) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292621) (lf 123158993305686) (lf 97318390292621) (lf 97318390292621)) (node (lf 119860928987282) (lf 1130525565817438282) (lf 119860928987282) (lf 119860928987282)) (lf 3162383)) (node (node (lf 5436088337) (lf 5772050472) (lf 5436088337) (lf 5436088337)) (node (lf 1581241) (lf 9372063008604333998182) (lf 1581241) (lf 1581241)) (node (lf 1585320401457250336) (lf 7231790286609372577804) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3244363)) (node (node (lf 6862900449933387776138) (lf 15033794656) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 7121298999747529801888) (lf 1130493676490096662) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8523735087) (lf 7674638258362913259556) (lf 8523735087) (lf 8523735087)) (lf 85767678558219)) (node (node (lf 106113677910173) (lf 1008908577555529786) (lf 106113677910173) (lf 106113677910173)) (node (lf 120410416455883) (lf 138003206193194) (lf 120410416455883) (lf 120410416455883)) (node (lf 141303956185273) (lf 8560226106682844512324) (lf 141303956185273) (lf 141303956185273)) (lf 136347495596043))) (node (node (node (lf 106507) (lf 8486484144393913319452) (lf 106507) (lf 106507)) (node (lf 7449600047) (lf 139646433149012) (lf 7449600047) (lf 7449600047)) (node (lf 1558297154224275482) (lf 101165002031112) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3440925)) (node (node (lf 10403111059) (lf 139653278580776) (lf 10403111059) (lf 10403111059)) (node (lf 9224218816401005428890) (lf 134703328296968) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1859683) (lf 1071957875780075532) (lf 1859683) (lf 1859683)) (lf 3391835)) (node (node (lf 103914654638235) (lf 13422362676) (lf 103914654638235) (lf 103914654638235)) (node (lf 1017928978064244931) (lf 1130534358420930582) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 663601) (lf 118759605223466) (lf 663601) (lf 663601)) (lf 15302230023)) (node (node (lf 1335331) (lf 109964048269376) (lf 1335331) (lf 1335331)) (node (lf 936861435992506508) (lf 138003206242352) (lf 936861435992506508) (lf 936861435992506508)) (lf 2105533) (lf 1117015860944044043)))) (node (node (node (node (lf 548875) (lf 1008900885000749084) (lf 548875) (lf 548875)) (node (lf 125355399856260) (lf 13691846728) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040845519) (lf 1130514569895690302) (lf 16040845519) (lf 16040845519)) (lf 17249067201)) (node (node (lf 6346382602072256233604) (lf 15302230056) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105564995960976) (lf 136354743648342) (lf 105564995960976) (lf 105564995960976)) (node (lf 15101304989) (lf 111063023042568) (lf 15101304989) (lf 15101304989)) (lf 3522869)) (node (node (lf 12416458903) (lf 105564659695680) (lf 12416458903) (lf 12416458903)) (node (lf 12953575599) (lf 1130496974353940492) (lf 12953575599) (lf 12953575599)) (node (lf 15638257891) (lf 828750302701420570) (lf 15638257891) (lf 15638257891)) (lf 3359091)) (node (node (lf 4228128799) (lf 15033172020) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821735768226848774) (lf 1130511269347491872) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2056371) (lf 999906881764573252) (lf 2056371) (lf 2056371)) (lf 102260219002891))) (node (node (node (lf 1089541) (lf 1026926278626246684) (lf 1089541) (lf 1089541)) (node (lf 1342097980609806346) (lf 123158724870216) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 8265082710607389065360) (lf 138002265882694) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3514795)) (node (node (lf 1695903) (lf 125357210992680) (lf 1695903) (lf 1695903)) (node (lf 1564857) (lf 1117018066946818144) (lf 1564857) (lf 1564857)) (node (lf 140202699612367) (lf 122060286967816) (lf 140202699612367) (lf 140202699612367)) (lf 3547567)) (node (node (lf 50031738740763) (lf 136350985551956) (lf 50031738740763) (lf 50031738740763)) (node (lf 175926223028256) (lf 1130488178797658132) (lf 175926223028256) (lf 175926223028256)) (node (lf 136904835915977) (lf 936849888300892192) (lf 136904835915977) (lf 136904835915977)) (lf 3441023)) (node (node (lf 14966579351) (lf 109963645616186) (lf 14966579351) (lf 14966579351)) (node (lf 128107132035269) (lf 1103496268921569316) (lf 128107132035269) (lf 128107132035269)) (node (lf 2040055) (lf 127557845844072) (lf 2040055) (lf 2040055)) (lf 1035937874786959432))) (node (node (node (lf 13221798021) (lf 1117004868243882012) (lf 13221798021) (lf 13221798021)) (node (lf 103915460010125) (lf 1117012568046501978) (lf 103915460010125) (lf 103915460010125)) (node (lf 186922681532436) (lf 1130525566220091472) (lf 186922681532436) (lf 186922681532436)) (lf 3293455)) (node (node (lf 14026940557) (lf 688168) (lf 14026940557) (lf 14026940557)) (node (lf 1531963) (lf 137998641561608) (lf 1531963) (lf 1531963)) (node (lf 123710025179297) (lf 972858892767887372) (lf 123710025179297) (lf 123710025179297)) (lf 3342673)) (node (node (lf 8043618172539877081226) (lf 15436447846) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9445602264933327044768) (lf 138001058545686) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 139654017630382) (lf 882806693040783396) (lf 139654017630382) (lf 139654017630382)) (lf 125354794778635)) (node (node (lf 123708011454623) (lf 1026940574290886714) (lf 123708011454623) (lf 123708011454623)) (node (lf 981897982156300426) (lf 134702523875376) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 9445854497302812360888) (lf 1044949469739221062) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 704523))) (node (node (node (lf 1155211) (lf 1026943870812553244) (lf 1155211) (lf 1155211)) (node (lf 16040468655) (lf 14630469716) (lf 16040468655) (lf 16040468655)) (node (lf 122610379350227) (lf 101165807435784) (lf 122610379350227) (lf 122610379350227)) (lf 3211553)) (node (node (lf 7748434236364146507923) (lf 17046683688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685107357) (lf 138002265882632) (lf 12685107357) (lf 12685107357)) (node (lf 15369789635) (lf 8191120062033862934548) (lf 15369789635) (lf 15369789635)) (lf 3318163)) (node (node (lf 103914386186381) (lf 15302492212) (lf 103914386186381) (lf 103914386186381)) (node (lf 125907840311491) (lf 1130500273828397082) (lf 125907840311491) (lf 125907840311491)) (node (lf 974899) (lf 936849889374634032) (lf 974899) (lf 974899)) (lf 1409163)) (node (node (lf 11476967587) (lf 13691781184) (lf 11476967587) (lf 11476967587)) (node (lf 1695823) (lf 1103512762401538096) (lf 1695823) (lf 1695823)) (lf 1153058959936684220) (lf 15435874315)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116987276057837596) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1892527) (lf 13422461000) (lf 1892527) (lf 1892527)) (node (lf 6510223439) (lf 138003206357054) (lf 6510223439) (lf 6510223439)) (lf 1157564758855778496)) (node (node (lf 385041) (lf 109955995041832) (lf 385041) (lf 385041)) (node (lf 1532083) (lf 17046683734) (lf 1532083) (lf 1532083)) (node (lf 69825498701915) (lf 127555697704968) (lf 69825498701915) (lf 69825498701915)) (lf 3506491)) (node (node (lf 14563942549) (lf 1035933478955040832) (lf 14563942549) (lf 14563942549)) (node (lf 140200686117023) (lf 138001058463756) (lf 140200686117023) (lf 140200686117023)) (node (lf 16577847527) (lf 8191120065332397817882) (lf 16577847527) (lf 16577847527)) (lf 3408249)) (node (node (lf 6375596059) (lf 139653278580788) (lf 6375596059) (lf 6375596059)) (node (lf 57729259987013) (lf 1130525562998865952) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224480056518695862450) (lf 114361557975110) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 125356808290315))) (node (node (node (lf 4630585349) (lf 918844285615931420) (lf 4630585349) (lf 4630585349)) (node (lf 102815948431523) (lf 126457259802696) (lf 102815948431523) (lf 102815948431523)) (node (lf 1008921229187940496) (lf 16846094406) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3227913)) (node (node (lf 1140957193) (lf 109956800512040) (lf 1140957193) (lf 1140957193)) (node (lf 2023609) (lf 139653010145376) (lf 2023609) (lf 2023609)) (node (lf 1144037465621479582) (lf 5534689831825006821388) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3162439)) (node (node (lf 85232590957989897410068490) (lf 1409110) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691389089) (lf 1130496974890811412) (lf 106115691389089) (lf 106115691389089)) (node (lf 128108541542600) (lf 936836688792567840) (lf 128108541542600) (lf 128108541542600)) (lf 94568469200907)) (node (node (lf 53330676293663) (lf 13691732026) (lf 53330676293663) (lf 53330676293663)) (node (lf 118761216090308) (lf 1103512761596231716) (lf 118761216090308) (lf 118761216090308)) (node (lf 2039929) (lf 1071984267011932264) (lf 2039929) (lf 2039929)) (lf 123158993657952))) (node (node (node (lf 581639) (lf 1144000075715477532) (lf 581639) (lf 581639)) (node (lf 846771849111306380) (lf 136354744336504) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12618104419007622332438) (lf 134705074339934) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3211543)) (node (node (lf 936845490254913676) (lf 125358956036136) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1414164371814563866) (lf 134701180551176) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123709622460577) (lf 6272586616372495335436) (lf 123709622460577) (lf 123709622460577)) (lf 3473749)) (node (node (lf 15944730714125) (lf 981886979388424244) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 137998776188950) (lf 5033730115) (lf 5033730115)) (node (lf 1144045712428351662) (lf 1044936279626416164) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 102263909990440)) (node (node (lf 106113677893777) (lf 123157785346106) (lf 106113677893777) (lf 106113677893777)) (node (lf 121510062301387) (lf 1103489672657010736) (lf 121510062301387) (lf 121510062301387)) (node (lf 2089211) (lf 1071984262045827142) (lf 2089211) (lf 2089211)) (lf 125358956036107))) (node (node (node (lf 1155085) (lf 1117018062383415324) (lf 1155085) (lf 1155085)) (node (lf 1564847) (lf 136354743648340) (lf 1564847) (lf 1564847)) (node (lf 122610245066907) (lf 118757993480200) (lf 122610245066907) (lf 122610245066907)) (lf 3457321)) (node (node (lf 10182836931262867980292) (lf 15302230068) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 864795044787617948) (lf 16846094344) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 128108474425541) (lf 101165002440724) (lf 128108474425541) (lf 128108474425541)) (lf 3440993)) (node (node (lf 121506840682637) (lf 139651667968052) (lf 121506840682637) (lf 121506840682637)) (node (lf 125907840311429) (lf 138003206062106) (lf 125907840311429) (lf 125907840311429)) (node (lf 1666396739890462770) (lf 1071957878195994672) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 5637570571)) (node (node (lf 1466531) (lf 12885606464) (lf 1466531) (lf 1466531)) (node (lf 7449747535) (lf 16443179078) (lf 7449747535) (lf 7449747535)) (lf 1720444884563640382) (lf 1144050653250650123)))) (node (node (node (node (lf 1597573) (lf 10469408796) (lf 1597573) (lf 1597573)) (node (lf 57727112224777) (lf 1008916274136924232) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912858317001) (lf 1130534361105285182) (lf 114912858317001) (lf 114912858317001)) (lf 3227907)) (node (node (lf 1187979) (lf 426024) (lf 1187979) (lf 1187979)) (node (lf 12550824083) (lf 123159932829786) (lf 12550824083) (lf 12550824083)) (node (lf 69825364451359) (lf 936856480001851400) (lf 69825364451359) (lf 69825364451359)) (lf 3277119)) (node (node (lf 118757994446996) (lf 13423181896) (lf 118757994446996) (lf 118757994446996)) (node (lf 140200551866543) (lf 137998105100300) (lf 140200551866543) (lf 140200551866543)) (node (lf 7047274569) (lf 936849887898239002) (lf 7047274569) (lf 7047274569)) (lf 3506553)) (node (node (lf 10805829787) (lf 7379562422871689527354) (lf 10805829787) (lf 10805829787)) (node (lf 57729259986953) (lf 1130496975964553252) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523817079) (lf 130854232637510) (lf 8523817079) (lf 8523817079)) (lf 1116994970222805003))) (node (node (node (lf 2483200005) (lf 8265042150715703230492) (lf 2483200005) (lf 2483200005)) (node (lf 837765199746654346) (lf 15302492244) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5704933443) (lf 134706147213382) (lf 5704933443) (lf 5704933443)) (lf 3178765)) (node (node (lf 2214731785) (lf 119860458373160) (lf 2214731785) (lf 2214731785)) (node (lf 1564823) (lf 16644866168) (lf 1564823) (lf 1564823)) (node (lf 1843297) (lf 6272559594774731063308) (lf 1843297) (lf 1843297)) (lf 3342663)) (node (node (lf 120407060603027) (lf 125358956707930) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115557105825) (lf 1130531059751780372) (lf 106115557105825) (lf 106115557105825)) (node (lf 8523735143) (lf 828755800930730020) (lf 8523735143) (lf 8523735143)) (lf 900805692213133323)) (node (node (lf 10625612834976808796176) (lf 125356808503354) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1663051) (lf 1130511270018580522) (lf 1663051) (lf 1663051)) (node (lf 25233924200) (lf 936856480001867844) (lf 25233924200) (lf 25233924200)) (lf 119852807913483))) (node (node (node (lf 79791760605864921497911300) (lf 10469687324) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228259887) (lf 119852807929940) (lf 4228259887) (lf 4228259887)) (node (lf 136354476007624) (lf 1130534363252768862) (lf 136354476007624) (lf 136354476007624)) (lf 3326231)) (node (node (lf 1812127763) (lf 15033172008) (lf 1812127763) (lf 1812127763)) (node (lf 102816351084699) (lf 16443179016) (lf 102816351084699) (lf 102816351084699)) (node (lf 9445746397716005191840) (lf 882806691430170636) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3408215)) (node (node (lf 1279038238836817932) (lf 12885426228) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161584323) (lf 134704671146006) (lf 14161584323) (lf 14161584323)) (node (lf 7449944113) (lf 8560081977201117233194) (lf 7449944113) (lf 7449944113)) (lf 102266124582923)) (node (node (lf 15100813457) (lf 139650460008506) (lf 15100813457) (lf 15100813457)) (node (lf 114912724033677) (lf 1130514568956166192) (lf 114912724033677) (lf 114912724033677)) (lf 2056413) (lf 1117012562409111563))) (node (node (node (lf 112709673787525) (lf 139648446742556) (lf 112709673787525) (lf 112709673787525)) (node (lf 4362477615) (lf 17046683732) (lf 4362477615) (lf 4362477615)) (node (lf 9224371956933029675162) (lf 1071946878649925640) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3211569)) (node (node (lf 1237015) (lf 864793394579767354) (lf 1237015) (lf 1237015)) (node (lf 69823350956079) (lf 134706147213320) (lf 69823350956079) (lf 69823350956079)) (node (lf 1099005867797004484) (lf 8781695095570539806740) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3309923)) (node (node (lf 8117288054694580748428) (lf 15301525556) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1026930679425286276) (lf 1130493677161185312) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2007251) (lf 882809992917844030) (lf 2007251) (lf 2007251)) (lf 425991)) (node (node (lf 1351717) (lf 123158187999296) (lf 1351717) (lf 1351717)) (node (lf 6375989319) (lf 138002669437008) (lf 6375989319) (lf 6375989319)) (lf 141304358756543) (lf 981870486713860124))))) (node (node (node (node (node (lf 155653) (lf 112161730035740) (lf 155653) (lf 155653)) (node (lf 125905692565637) (lf 112163608494152) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040730831) (lf 138004682702958) (lf 16040730831) (lf 16040730831)) (lf 9408965512754617893054)) (node (node (lf 112710479093893) (lf 11543429160) (lf 112710479093893) (lf 112710479093893)) (node (lf 864788446912544912) (lf 1144034160575987798) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832853197) (lf 104465953177608) (lf 14832853197) (lf 14832853197)) (lf 3424565)) (node (node (lf 1237139) (lf 900825490133680192) (lf 1237139) (lf 1237139)) (node (lf 11732696719070832476190) (lf 1130488178260787212) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 61029942616135) (lf 1071957876451164182) (lf 61029942616135) (lf 61029942616135)) (lf 3457393)) (node (node (lf 1302559) (lf 14630469684) (lf 1302559) (lf 1302559)) (node (lf 98530627489893313900199942) (lf 138001058627616) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023603) (lf 909834889216999492) (lf 2023603) (lf 2023603)) (lf 864793387331960843))) (node (node (node (lf 1597587) (lf 102265050841116) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 119860189937736) (lf 1400875) (lf 1400875)) (node (lf 123709085556881) (lf 1103509465208782916) (lf 123709085556881) (lf 123709085556881)) (lf 3350935)) (node (node (lf 1433739) (lf 12482723880) (lf 1433739) (lf 1433739)) (node (lf 169328347742228) (lf 9372063002007264231514) (lf 169328347742228) (lf 169328347742228)) (node (lf 140202833862875) (lf 127550328717320) (lf 140202833862875) (lf 140202833862875)) (lf 3440961)) (node (node (lf 32437539397651) (lf 15302230100) (lf 32437539397651) (lf 32437539397651)) (node (lf 1581121) (lf 1103509461450686476) (lf 1581121) (lf 1581121)) (node (lf 66527500509225) (lf 828759099197227040) (lf 66527500509225) (lf 66527500509225)) (lf 3359103)) (node (node (lf 12819095707) (lf 8043681238323460374586) (lf 12819095707) (lf 12819095707)) (node (lf 12101532530700077023300) (lf 1130507971080994852) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7986798679) (lf 1044949475108126800) (lf 7986798679) (lf 7986798679)) (lf 12885426187))) (node (node (node (lf 13221601413) (lf 125358017052700) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 1671254) (lf 95119232770189) (lf 95119232770189)) (node (lf 186922681647172) (lf 1103509465611436106) (lf 186922681647172) (lf 186922681647172)) (lf 3211535)) (node (node (lf 5436219409) (lf 119852807913512) (lf 5436219409) (lf 5436219409)) (node (lf 16711688377) (lf 139654620758136) (lf 16711688377) (lf 16711688377)) (node (lf 193520556703776) (lf 666609715362562060) (lf 193520556703776) (lf 193520556703776)) (lf 3342667)) (node (node (lf 8043492070650799079562) (lf 1867948) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9445602264933595545776) (lf 1130496975025029142) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140203773452495) (lf 972874287541518372) (lf 140203773452495) (lf 140203773452495)) (lf 85771235803164)) (node (node (lf 123705863954589) (lf 12482953274) (lf 123705863954589) (lf 123705863954589)) (node (lf 120410282221763) (lf 1130525563669954602) (lf 120410282221763) (lf 120410282221763)) (node (lf 141303956054201) (lf 999917877686157380) (lf 141303956054201) (lf 141303956054201)) (lf 139646433132555))) (node (node (node (lf 221195) (lf 119857237147676) (lf 221195) (lf 221195)) (node (lf 11879702699) (lf 1008926169741606996) (lf 11879702699) (lf 11879702699)) (node (lf 1558297154224209946) (lf 101165136265224) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3490077)) (node (node (lf 14161207443) (lf 15435874344) (lf 14161207443) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 138001863180296) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6913024035) (lf 828747003763834900) (lf 6913024035) (lf 6913024035)) (lf 3440987)) (node (node (lf 121506840682651) (lf 1117002666804314164) (lf 121506840682651) (lf 121506840682651)) (node (lf 1613893) (lf 1130491477735243802) (lf 1613893) (lf 1613893)) (node (lf 7047094321) (lf 999900283755282474) (lf 7047094321) (lf 7047094321)) (lf 15302230027)) (node (node (lf 2885984291) (lf 112163071623232) (lf 2885984291) (lf 2885984291)) (node (lf 990906280989769868) (lf 1130525564072607792) (lf 990906280989769868) (lf 990906280989769868)) (lf 2007261) (lf 1144037459110920203)))) (node (node (node (node (lf 286739) (lf 125355869569052) (lf 286739) (lf 286739)) (node (lf 125355869642884) (lf 1117004871196672072) (lf 125355869642884) (lf 125355869642884)) (node (lf 1071978771065200842) (lf 1103496270666399806) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 17249018081)) (node (node (lf 7526974222789667537028) (lf 126455380754472) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105564995944592) (lf 15435874390) (lf 105564995944592) (lf 105564995944592)) (node (lf 14832738461) (lf 114361557975048) (lf 14832738461) (lf 14832738461)) (lf 3359035)) (node (node (lf 14563942551) (lf 981890283426496576) (lf 14563942551) (lf 14563942551)) (node (lf 12953575583) (lf 1103478675124649996) (lf 12953575583) (lf 12953575583)) (node (lf 16040927463) (lf 828755800259641370) (lf 16040927463) (lf 16040927463)) (lf 3391859)) (node (node (lf 6375612447) (lf 1144037459110920244) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821735768159698950) (lf 137999447277600) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859795) (lf 1044942878038360132) (lf 1859795) (lf 1859795)) (lf 102260353220619))) (node (node (node (lf 872488965) (lf 8486367050803601473564) (lf 872488965) (lf 872488965)) (node (lf 1342104577880973322) (lf 9371954905720602493000) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 941365585509941392) (lf 134704133701702) (lf 941365585509941392) (lf 941365585509941392)) (lf 3383707)) (node (node (lf 1695919) (lf 1035933474257109032) (lf 1695919) (lf 1695919)) (node (lf 12819308695) (lf 126458870415456) (lf 12819308695) (lf 12819308695)) (node (lf 140202699612319) (lf 127557845188616) (lf 140202699612319) (lf 140202699612319)) (lf 3178821)) (node (node (lf 50031738707987) (lf 139649520484436) (lf 50031738707987) (lf 50031738707987)) (node (lf 175926222913568) (lf 1103469879568367636) (lf 175926222913568) (lf 175926222913568)) (node (lf 136904835899593) (lf 1044936279357980704) (lf 136904835899593) (lf 136904835899593)) (lf 3473791)) (node (node (lf 14966841503) (lf 9371846811632964010042) (lf 14966841503) (lf 14966841503)) (node (lf 128107668906181) (lf 134704671260708) (lf 128107668906181) (lf 128107668906181)) (node (lf 17114783975) (lf 130856380727406) (lf 17114783975) (lf 17114783975)) (lf 1144024264971190283))) (node (node (node (lf 882795696851353733) (lf 85767679016988) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 846773498580123812) (lf 15034056800) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 52232641372183) (lf 1103509466014089296) (lf 52232641372183) (lf 52232641372183)) (lf 3326223)) (node (node (lf 11879587985) (lf 15301525544) (lf 11879587985) (lf 11879587985)) (node (lf 34638576050203) (lf 137998775795720) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025113761) (lf 8191020978444014092300) (lf 123710025113761) (lf 123710025113761)) (lf 3375445)) (node (node (lf 1286173) (lf 16644407416) (lf 1286173) (lf 1286173)) (node (lf 9445602263833815416992) (lf 1103486372377247766) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 131407076245678) (lf 101166076182564) (lf 131407076245678) (lf 131407076245678)) (lf 10469212171)) (node (node (lf 10805813393) (lf 119859250413626) (lf 10805813393) (lf 10805813393)) (node (lf 981896882577490058) (lf 138001058758704) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 9445854497302812229816) (lf 122060286967878) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 136347495612427))) (node (node (node (lf 1269899) (lf 123155772080156) (lf 1269899) (lf 1269899)) (node (lf 1433771) (lf 1117012562409111636) (lf 1433771) (lf 1433771)) (node (lf 122610379350171) (lf 882793492458504200) (lf 122610379350171) (lf 122610379350171)) (lf 3244321)) (node (node (lf 1220629) (lf 109962706092084) (lf 1220629) (lf 1220629)) (node (lf 12953559213) (lf 134704133701640) (lf 12953559213) (lf 12953559213)) (node (lf 15369789603) (lf 828759098391920660) (lf 15369789603) (lf 15369789603)) (lf 3342687)) (node (node (lf 121506572230797) (lf 126457528238132) (lf 121506572230797) (lf 121506572230797)) (node (lf 125907840344261) (lf 138001058578458) (lf 125907840344261) (lf 125907840344261)) (node (lf 811091) (lf 118759605272624) (lf 811091) (lf 811091)) (lf 139649520484363)) (node (node (lf 12013838499) (lf 12885590080) (lf 12013838499) (lf 12013838499)) (node (lf 5436465227) (lf 1130534360165761072) (lf 5436465227) (lf 5436465227)) (lf 2089087) (lf 16643981323)))) (node (node (node (node (lf 1138821) (lf 1144008873822109724) (lf 1138821) (lf 1138821)) (node (lf 15436464290) (lf 1117002666804412488) (lf 15436464290) (lf 15436464290)) (node (lf 6510223433) (lf 1130525565012131902) (lf 6510223433) (lf 6510223433)) (lf 3162371)) (node (node (lf 647185) (lf 119852807651368) (lf 647185) (lf 647185)) (node (lf 1466531) (lf 1144050653250650198) (lf 1466531) (lf 1466531)) (node (lf 69825498701911) (lf 130854232637448) (lf 69825498701911) (lf 69825498701911)) (lf 3522875)) (node (node (lf 14564139157) (lf 12886310976) (lf 14564139157) (lf 14564139157)) (node (lf 12819325103) (lf 1130507969470382092) (lf 12819325103) (lf 12819325103)) (node (lf 1108016365787996386) (lf 882806692369694746) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3424633)) (node (node (lf 4228112407) (lf 15435874356) (lf 4228112407) (lf 4228112407)) (node (lf 40136939708425) (lf 1103509462792863776) (lf 40136939708425) (lf 40136939708425)) (node (lf 2040053) (lf 14497022022) (lf 2040053) (lf 2040053)) (lf 12482723847))) (node (node (node (lf 1409392645) (lf 900805693018800156) (lf 1409392645) (lf 1409392645)) (node (lf 102816082649251) (lf 136352864600136) (lf 102816082649251) (lf 102816082649251)) (node (lf 1728595) (lf 138003608223814) (lf 1728595) (lf 1728595)) (lf 3260681)) (node (node (lf 2214731789) (lf 125357747929128) (lf 2214731789) (lf 2214731789)) (node (lf 1564851) (lf 9372063005305799114848) (lf 1564851) (lf 1564851)) (node (lf 9371954918371161129118) (lf 5682263784414951669772) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3211591)) (node (node (lf 102815008792731) (lf 136350985551958) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691323553) (lf 1103478675661520916) (lf 106115691323553) (lf 106115691323553)) (node (lf 136355080093896) (lf 118757993791520) (lf 136355080093896) (lf 136355080093896)) (lf 94568470110236)) (node (node (lf 35736342732817) (lf 1144026468021420090) (lf 35736342732817) (lf 35736342732817)) (node (lf 127557309112516) (lf 1130500274902138922) (lf 127557309112516) (lf 127557309112516)) (node (lf 206716307161192) (lf 972885284402790462) (lf 206716307161192) (lf 206716307161192)) (lf 15302492171))) (node (node (node (lf 40134926016521) (lf 981870486714236956) (lf 40134926016521) (lf 40134926016521)) (node (lf 846773498580074636) (lf 15436709990) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15101272265) (lf 134705745428584) (lf 15101272265) (lf 15101272265)) (lf 3227927)) (node (node (lf 1204243) (lf 14630469672) (lf 1204243) (lf 1204243)) (node (lf 1414162721943142426) (lf 138000118136840) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 141302345441441) (lf 828747003226963980) (lf 141302345441441) (lf 141302345441441)) (lf 3490133)) (node (node (lf 18143888187405) (lf 12482723892) (lf 18143888187405) (lf 18143888187405)) (node (lf 6644342851) (lf 1130514567211335702) (lf 6644342851) (lf 6644342851)) (node (lf 909417) (lf 1071957877390688292) (lf 909417) (lf 909417)) (lf 15301148679)) (node (node (lf 123705863938193) (lf 9371954898024021098554) (lf 123705863938193) (lf 123705863938193)) (node (lf 114912724082829) (lf 134701986136112) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056411) (lf 1044953874765250640) (lf 2056411) (lf 2056411)) (lf 125358956437594))) (node (node (node (lf 9887580933094851559428) (lf 1144039660147687452) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1958063) (lf 139653278580820) (lf 1958063) (lf 1958063)) (node (lf 122610245001371) (lf 1044923081459761160) (lf 122610245001371) (lf 122610245001371)) (lf 3195179)) (node (node (lf 10537312403) (lf 126455380754484) (lf 10537312403) (lf 10537312403)) (node (lf 1564735) (lf 138003608223752) (lf 1564735) (lf 1564735)) (node (lf 128108474425509) (lf 936849887495585812) (lf 128108474425509) (lf 128108474425509)) (lf 3490145)) (node (node (lf 103914386137229) (lf 688180) (lf 103914386137229) (lf 103914386137229)) (node (lf 1026932878649893058) (lf 1130525562596212762) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 2023669) (lf 999917876343980080) (lf 2023669) (lf 2023669)) (lf 5771788299)) (node (node (lf 1859747) (lf 8265123235300205346880) (lf 1859747) (lf 1859747)) (node (lf 5302214727) (lf 16845832262) (lf 5302214727) (lf 5302214727)) (lf 1720444884563509310) (lf 837755296490520604)))) (node (node (node (node (lf 1204363) (lf 7379535384781250838556) (lf 1204363) (lf 1204363)) (node (lf 57727649128457) (lf 13422477384) (lf 57727649128457) (lf 57727649128457)) (node (lf 123709085573325) (lf 134703328313412) (lf 123709085573325) (lf 123709085573325)) (lf 3252619)) (node (node (lf 1302673) (lf 864793387331960872) (lf 1302673) (lf 1302673)) (node (lf 29140480991253) (lf 9150593986731289870426) (lf 29140480991253) (lf 29140480991253)) (node (lf 69825364418639) (lf 118760409694216) (lf 69825364418639) (lf 69825364418639)) (lf 3309887)) (node (node (lf 118759605059732) (lf 119860459044954) (lf 118759605059732) (lf 118759605059732)) (node (lf 140200551866527) (lf 1103496267310956556) (lf 140200551866527) (lf 140200551866527)) (node (lf 7047274537) (lf 999900282681540634) (lf 7047274537) (lf 7047274537)) (lf 3539321)) (node (node (lf 10805829783) (lf 864793388674187322) (lf 10805829783) (lf 10805829783)) (node (lf 57729796874309) (lf 1103478676735262756) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121147495) (lf 936859785516154954) (lf 8121147495) (lf 8121147495)) (lf 1144016568389681163))) (node (node (node (lf 4630683653) (lf 8486403079600620503068) (lf 4630683653) (lf 4630683653)) (node (lf 837764100167843978) (lf 126457528238164) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6107619411) (lf 138004682096710) (lf 6107619411) (lf 6107619411)) (lf 3195149)) (node (node (lf 3288473609) (lf 15302492200) (lf 3288473609) (lf 3288473609)) (node (lf 16577454231) (lf 17047519358) (lf 16577454231) (lf 16577454231)) (node (lf 53332689952801) (lf 6493920523659648335884) (lf 53332689952801) (lf 53332689952801)) (lf 3457353)) (node (node (lf 120409073885339) (lf 14631141466) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115288670369) (lf 1130488178931875862) (lf 106115288670369) (lf 106115288670369)) (node (lf 7449927759) (lf 828759099465662500) (lf 7449927759) (lf 7449927759)) (lf 112160655245323)) (node (node (lf 10625756950164884652048) (lf 12482936890) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1486230763019452426) (lf 138000118366250) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 141303956300009) (lf 118760409710660) (lf 141303956300009) (lf 141303956300009)) (lf 688135))) (node (node (node (lf 9740205152082650513412) (lf 1144000075715493916) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7449485359) (lf 123151745466452) (lf 7449485359) (lf 7449485359)) (node (lf 1794139) (lf 1103512766159634536) (lf 1794139) (lf 1794139)) (lf 3195163)) (node (node (lf 10403094675) (lf 126459138850856) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150620029098) (lf 16845832200) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9445746397716005126304) (lf 101164465569804) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3424599)) (node (node (lf 1279039888305586188) (lf 112163608395828) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 15235326147) (lf 138003206029334) (lf 15235326147) (lf 15235326147)) (node (lf 7449747505) (lf 101166478835754) (lf 7449747505) (lf 7449747505)) (lf 105564659515403)) (node (node (lf 15101075617) (lf 918844288031850560) (lf 15101075617) (lf 15101075617)) (node (lf 121510062301325) (lf 1103496269726875696) (lf 121510062301325) (lf 121510062301325)) (lf 2056381) (lf 1144034160575987723))) (node (node (node (lf 95118293082253) (lf 102266124582952) (lf 95118293082253) (lf 95118293082253)) (node (lf 4362477609) (lf 1008926169741606998) (lf 4362477609) (lf 4362477609)) (node (lf 9224371956933029609626) (lf 101166478606344) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3244337)) (node (node (lf 1252017190627065862) (lf 900822191598796858) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 69823350956063) (lf 138004682096648) (lf 69823350956063) (lf 69823350956063)) (node (lf 1099005867797004452) (lf 828752501456273430) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3457383)) (node (node (lf 8117414157133615939732) (lf 704564) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1026932878448541828) (lf 1130496975696117792) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2007219) (lf 104465953243198) (lf 2007219) (lf 2007219)) (lf 425995)) (node (node (lf 29139809902627) (lf 15302393920) (lf 29139809902627) (lf 29139809902627)) (node (lf 7449731143) (lf 16443441336) (lf 7449731143) (lf 7449731143)) (lf 140203773386943) (lf 125354794876956))))) (node (node (node (node (node (lf 548869) (lf 94568469659676) (lf 548869) (lf 548869)) (node (lf 94569074278532) (lf 981896882375311432) (lf 94569074278532) (lf 94569074278532)) (node (lf 14966972619) (lf 1130511271360757822) (lf 14966972619) (lf 14966972619)) (lf 17249067257)) (node (node (lf 112711552835717) (lf 119858310889512) (lf 112711552835717) (lf 112711552835717)) (node (lf 105564995961004) (lf 15033172054) (lf 105564995961004) (lf 105564995961004)) (node (lf 14832853149) (lf 107764488110088) (lf 14832853149) (lf 14832853149)) (lf 3473717)) (node (node (lf 1302679) (lf 112163072344128) (lf 1302679) (lf 1302679)) (node (lf 12953575611) (lf 1130491476795719692) (lf 12953575611) (lf 12953575611)) (node (lf 108203214782563847118798918) (lf 8781695096670051434518) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3482023)) (node (node (lf 2214846491) (lf 1117012562409111604) (lf 2214846491) (lf 2214846491)) (node (lf 98531217785703672605851654) (lf 1103486373048336416) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056419) (lf 936856486981271620) (lf 2056419) (lf 2056419)) (lf 900822184887795723))) (node (node (node (lf 1597603) (lf 7379562406379015110684) (lf 1597603) (lf 1597603)) (node (lf 32438747488291) (lf 9371927884122838220872) (lf 32438747488291) (lf 32438747488291)) (node (lf 123709085524113) (lf 1103512763743715396) (lf 123709085524113) (lf 123709085524113)) (lf 3449251)) (node (node (lf 1695883) (lf 1144016568389681192) (lf 1695883) (lf 1695883)) (node (lf 12819308723) (lf 1035953273654001760) (lf 12819308723) (lf 12819308723)) (node (lf 140202833862863) (lf 118761215098888) (lf 140202833862863) (lf 140202833862863)) (lf 3506497)) (node (node (lf 50029725442067) (lf 126455380754516) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356162593) (lf 1103512759985618956) (lf 35738356162593) (lf 35738356162593)) (node (lf 136904835916005) (lf 882806692772347936) (lf 136904835916005) (lf 136904835916005)) (lf 3383707)) (node (node (lf 14966579355) (lf 8265042167208377647162) (lf 14966579355) (lf 14966579355)) (node (lf 12101532530700077006856) (lf 1103489671851704356) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 17114800375) (lf 1071971072872398928) (lf 17114800375) (lf 17114800375)) (lf 1144019866924613643))) (node (node (node (lf 11074183301) (lf 1035940074951065628) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511141) (lf 125358956970074) (lf 103915728511141) (lf 103915728511141)) (node (lf 186922681647124) (lf 1103512764146368586) (lf 186922681647124) (lf 186922681647124)) (lf 3244303)) (node (node (lf 10805715085) (lf 15301509160) (lf 10805715085) (lf 10805715085)) (node (lf 2039993) (lf 134699569741832) (lf 2039993) (lf 2039993)) (node (lf 123710025212065) (lf 7453151215494289850380) (lf 123710025212065) (lf 123710025212065)) (lf 3178833)) (node (node (lf 8043618172539944263818) (lf 136354744074360) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9445602264933595545760) (lf 1103478675795738646) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 140203773452463) (lf 8560081973902582349860) (lf 140203773452463) (lf 140203773452463)) (lf 981870486713761803)) (node (node (lf 12953329823) (lf 1144016568389910586) (lf 12953329823) (lf 12953329823)) (node (lf 8043708269824413548682) (lf 1130531061228175402) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136904835801273) (lf 1071975471724216388) (lf 136904835801273) (lf 136904835801273)) (lf 119852807929867))) (node (node (node (lf 352267) (lf 9150566931048665137180) (lf 352267) (lf 352267)) (node (lf 1450159) (lf 125358956036180) (lf 1450159) (lf 1450159)) (node (lf 1558295504352788506) (lf 82468069883912) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3522845)) (node (node (lf 12013756563) (lf 1144040757645852712) (lf 12013756563) (lf 12013756563)) (node (lf 12953559227) (lf 16442245128) (lf 12953559227) (lf 12953559227)) (node (lf 1594330349826490402) (lf 828750302298767380) (lf 1594330349826490402) (lf 1594330349826490402)) (lf 3539291)) (node (node (lf 86322065875085) (lf 13690912820) (lf 86322065875085) (lf 86322065875085)) (node (lf 1459205866317692932) (lf 1130493676758532122) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1657385142991847472) (lf 882806693846089776) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 1409031)) (node (node (lf 6644080675) (lf 125358017347648) (lf 6644080675) (lf 6644080675)) (node (lf 990904631520952460) (lf 1103509463866605616) (lf 990904631520952460) (lf 990904631520952460)) (lf 2007229) (lf 1867787)))) (node (node (node (node (lf 548883) (lf 1035922482765021212) (lf 548883) (lf 548883)) (node (lf 1433763) (lf 981894675970031688) (lf 1433763) (lf 1433763)) (node (lf 1712209) (lf 1130517868430622782) (lf 1712209) (lf 1712209)) (lf 17249018049)) (node (node (lf 7527046280383705464964) (lf 1409064) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466419) (lf 1144040757645852758) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 14497021960) (lf 1826911) (lf 1826911)) (lf 3391803)) (node (node (lf 14564139159) (lf 1008911881190768704) (lf 14564139159) (lf 14564139159)) (node (lf 17114341567) (lf 1130500272888872972) (lf 17114341567) (lf 17114341567)) (node (lf 16577798375) (lf 7674611231267590848538) (lf 16577798375) (lf 16577798375)) (lf 3252619)) (node (node (lf 2080595991) (lf 1867828) (lf 2080595991) (lf 2080595991)) (node (lf 1646665) (lf 1130514567882424352) (lf 1646665) (lf 1646665)) (node (lf 1859763) (lf 1071964475802632260) (lf 1859763) (lf 1859763)) (lf 981886979388424203))) (node (node (node (lf 1409359877) (lf 105563585773596) (lf 1409359877) (lf 1409359877)) (node (lf 10994520702000933650442) (lf 15302459464) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1008921229322190992) (lf 138002668585030) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3178761)) (node (node (lf 927837191354318986) (lf 12885426216) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 16577454265) (lf 9371981940512506298464) (lf 16577454265) (lf 16577454265)) (node (lf 1144037465621479630) (lf 130856380121096) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3195205)) (node (node (lf 85231410240267290920763402) (lf 123156845822038) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691421857) (lf 1130491477332590612) (lf 106115691421857) (lf 106115691421857)) (node (lf 1117020816129425608) (lf 882793492593016864) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3506559)) (node (node (lf 8191210140627843104918) (lf 112162668970042) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128107668971721) (lf 1130525563267301412) (lf 128107668971721) (lf 128107668971721)) (node (lf 2089207) (lf 1044957171689521246) (lf 2089207) (lf 2089207)) (lf 13690912779))) (node (node (node (lf 73735) (lf 1035913683047972892) (lf 73735) (lf 73735)) (node (lf 792728653582860428) (lf 1117015866581385312) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12618104422856248672326) (lf 1103512764549021776) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3227925)) (node (node (lf 14027071633) (lf 126450683002920) (lf 14027071633) (lf 14027071633)) (node (lf 1414164371814629418) (lf 137999044263944) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123709890961617) (lf 8559955859918876213260) (lf 123709890961617) (lf 123709890961617)) (lf 3391829)) (node (node (lf 18143888236565) (lf 17047060606) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 1130507970141470742) (lf 1597507) (lf 1597507)) (node (lf 139654017433774) (lf 936849888569327652) (lf 139654017433774) (lf 139654017433774)) (lf 1144000075715018763)) (node (node (lf 12953329821) (lf 9150566947541339553850) (lf 12953329821) (lf 12953329821)) (node (lf 981897982089117834) (lf 1103486374122078256) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9187586568371679461560) (lf 127557845188678) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 139646433148939))) (node (node (node (lf 1400971) (lf 9371954881531346681884) (lf 1400971) (lf 1400971)) (node (lf 12819226795) (lf 15033172052) (lf 12819226795) (lf 12819226795)) (node (lf 121510733439131) (lf 87965628104712) (lf 121510733439131) (lf 121510733439131)) (lf 3277089)) (node (node (lf 46732801122323) (lf 11543429172) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953559197) (lf 138002668584968) (lf 12953559197) (lf 12953559197)) (node (lf 15504007363) (lf 8560081965106489327636) (lf 15504007363) (lf 15504007363)) (lf 3375457)) (node (node (lf 121506840682645) (lf 1671220) (lf 121506840682645) (lf 121506840682645)) (node (lf 112713432342661) (lf 1130507970409906202) (lf 112713432342661) (lf 112713432342661)) (node (lf 811059) (lf 999900284157935664) (lf 811059) (lf 811059)) (lf 105557411659787)) (node (node (lf 15235063971) (lf 1144019866924777536) (lf 15235063971) (lf 15235063971)) (node (lf 5436465223) (lf 138001461477438) (lf 5436465223) (lf 5436465223)) (lf 69826438225983) (lf 16644137080)))) (node (node (node (node (lf 1204357) (lf 900805692213329948) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 1144024264971288648) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436416017) (lf 1103509464806129726) (lf 5436416017) (lf 5436416017)) (lf 3187075)) (node (node (lf 253963) (lf 15301247016) (lf 253963) (lf 253963)) (node (lf 1466515) (lf 1026943874973302874) (lf 1466515) (lf 1466515)) (node (lf 69825364451415) (lf 118760006991880) (lf 69825364451415) (lf 69825364451415)) (lf 3162431)) (node (node (lf 14564139169) (lf 109962706190408) (lf 14564139169) (lf 14564139169)) (node (lf 12819325087) (lf 1130511268005314572) (lf 12819325087) (lf 12819325087)) (node (lf 1908841) (lf 101165405093914) (lf 1908841) (lf 1908841)) (lf 3449251)) (node (node (lf 6375596055) (lf 16643981364) (lf 6375596055) (lf 6375596055)) (node (lf 57729796874311) (lf 1130531060557086752) (lf 57729796874311) (lf 57729796874311)) (node (lf 2007269) (lf 122058139484230) (lf 2007269) (lf 2007269)) (lf 12482723851))) (node (node (node (lf 2483134469) (lf 900805693153017884) (lf 2483134469) (lf 2483134469)) (node (lf 6862972516324592599178) (lf 139651399532616) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5839167571) (lf 134705744511046) (lf 5839167571) (lf 5839167571)) (lf 3293449)) (node (node (lf 3288473613) (lf 1035937872303685672) (lf 3288473613) (lf 3288473613)) (node (lf 12819259543) (lf 1117019166726881382) (lf 12819259543) (lf 12819259543)) (node (lf 1144037465621381278) (lf 5903624713299868942348) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3227975)) (node (node (lf 120407194837147) (lf 139649520484438) (lf 120407194837147) (lf 120407194837147)) (node (lf 141300197744801) (lf 1103486372243030036) (lf 141300197744801) (lf 141300197744801)) (node (lf 136355080077512) (lf 1044923081460072480) (lf 136355080077512) (lf 136355080077512)) (lf 837755296490422283)) (node (node (lf 53330676293661) (lf 102260353433658) (lf 53330676293661) (lf 53330676293661)) (node (lf 127557845983428) (lf 138001058709546) (lf 127557845983428) (lf 127557845983428)) (node (lf 206716307161192) (lf 118760007057470) (lf 206716307161192) (lf 206716307161192)) (lf 1671179))) (node (node (node (lf 9740061023700435124228) (lf 1008892084881113116) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1433647) (lf 16644669560) (lf 1433647) (lf 1433647)) (node (lf 16711950553) (lf 134706148081774) (lf 16711950553) (lf 16711950553)) (lf 3277079)) (node (node (lf 1543675923) (lf 125359358738472) (lf 1543675923) (lf 1543675923)) (node (lf 103916399583387) (lf 134701985955848) (lf 103916399583387) (lf 103916399583387)) (node (lf 9445746397716005191888) (lf 828750301761896460) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3539285)) (node (node (lf 1279039888305635348) (lf 900825483422728244) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5033746499) (lf 1103496267982045206) (lf 5033746499) (lf 5033746499)) (node (lf 909393) (lf 8781695104366632828964) (lf 909393) (lf 909393)) (lf 15301148683)) (node (node (lf 123708011454621) (lf 15302344762) (lf 123708011454621) (lf 123708011454621)) (node (lf 112713566560397) (lf 138000521019440) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056379) (lf 1071984269159415912) (lf 2056379) (lf 2056379)) (lf 14630469643))) (node (node (node (lf 9887580933094851559428) (lf 126454307012636) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16040583343) (lf 15435874388) (lf 16040583343) (lf 16040583343)) (node (lf 120410684874907) (lf 792723697592205320) (lf 120410684874907) (lf 120410684874907)) (lf 3260715)) (node (node (lf 10537312389) (lf 1409076) (lf 10537312389) (lf 10537312389)) (node (lf 35738356244527) (lf 134705744510984) (lf 35738356244527) (lf 35738356244527)) (node (lf 125909316706469) (lf 972891878654083092) (lf 125909316706469) (lf 125909316706469)) (lf 3514795)) (node (node (lf 121506572181645) (lf 119852807929908) (lf 121506572181645) (lf 121506572181645)) (node (lf 918844288368394372) (lf 1130534358689366042) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2056437) (lf 1044953872617766960) (lf 2056437) (lf 2056437)) (lf 119852807651339)) (node (node (lf 12013887651) (lf 1026940574693539904) (lf 12013887651) (lf 12013887651)) (node (lf 6375989323) (lf 138002266783818) (lf 6375989323) (lf 6375989323)) (lf 141304358953183) (lf 900805692213231644)))) (node (node (node (node (lf 1335435) (lf 918836589034422300) (lf 1335435) (lf 1335435)) (node (lf 1333122667527872548) (lf 1144024264971305032) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 123709085573321) (lf 1103496271069052996) (lf 123709085573321) (lf 123709085573321)) (lf 3285391)) (node (node (lf 1433745) (lf 102260219002920) (lf 1433745) (lf 1433745)) (node (lf 169328347856932) (lf 15302606938) (lf 169328347856932) (lf 169328347856932)) (node (lf 105784551419033653416149022) (lf 1044942872669356040) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3350935)) (node (node (lf 118759605141654) (lf 123158993928288) (lf 118759605141654) (lf 118759605141654)) (node (lf 17114325167) (lf 1130517865075179532) (lf 17114325167) (lf 17114325167)) (node (lf 8121032777) (lf 936833390257684506) (lf 8121032777) (lf 8121032777)) (lf 3187075)) (node (node (lf 12819112095) (lf 8043645209526441345082) (lf 12819112095) (lf 12819112095)) (node (lf 44535120437257) (lf 134702523777060) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121147479) (lf 118760813297738) (lf 8121147479) (lf 8121147479)) (lf 1144016569262653498))) (node (node (node (lf 4630814725) (lf 109961632350236) (lf 4630814725) (lf 4630814725)) (node (lf 837765199679471754) (lf 1671252) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14698569923) (lf 1103496271471706186) (lf 14698569923) (lf 14698569923)) (lf 3244301)) (node (node (lf 5435957257) (lf 126457528238120) (lf 5435957257) (lf 5435957257)) (node (lf 2023575) (lf 1144050660095803512) (lf 2023575) (lf 2023575)) (node (lf 193520556818512) (lf 828743704692031500) (lf 193520556818512) (lf 193520556818512)) (lf 3162443)) (node (node (lf 120409073901723) (lf 1117012565899018330) (lf 120409073901723) (lf 120409073901723)) (node (lf 141300197695665) (lf 1130491477466808342) (lf 141300197695665) (lf 141300197695665)) (node (lf 7449927727) (lf 7231916400593078714404) (lf 7449927727) (lf 7449927727)) (lf 85767544340491)) (node (node (lf 10625756967207516225552) (lf 1144016568389894202) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12175256455500754599946) (lf 1130514568553513002) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 141303956299993) (lf 1044942872669372484) (lf 141303956299993) (lf 141303956299993)) (lf 688139))) (node (node (node (lf 9740205152083120300038) (lf 8265123215508996046876) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 4228243499) (lf 15301525588) (lf 4228243499) (lf 4228243499)) (node (lf 52232909840411) (lf 666609712007053320) (lf 52232909840411) (lf 52232909840411)) (lf 3375389)) (node (node (lf 12013707411) (lf 1867816) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029082) (lf 134702925594632) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9445746397715736690848) (lf 936849886958714892) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3490135)) (node (node (lf 88521223397525) (lf 981894675969933364) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161633475) (lf 1130525562327777302) (lf 14161633475) (lf 14161633475)) (node (lf 860241) (lf 909828291207708714) (lf 860241) (lf 860241)) (lf 11543429131)) (node (node (lf 123708011454609) (lf 900825484228100160) (lf 123708011454609) (lf 123708011454609)) (node (lf 121509793800333) (lf 1130517867491098672) (lf 121509793800333) (lf 121509793800333)) (lf 2105589) (lf 1144034161448697946))) (node (node (node (lf 112710479126669) (lf 105564659515432) (lf 112710479126669) (lf 112710479126669)) (node (lf 11215908654132681310224) (lf 125358956036182) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 9224362949183415074970) (lf 101166881308680) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3309873)) (node (node (lf 10256777031044682629126) (lf 112162669690938) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11732417495893935505438) (lf 1103463281961631756) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1099004218327990436) (lf 828759098526138390) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3285391)) (node (node (lf 8117414157133615939724) (lf 139646433148980) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1026932878649892996) (lf 1103478676466827296) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 2056439) (lf 909831590682116158) (lf 2056439) (lf 2056439)) (lf 1138740)) (node (node (lf 29139809902597) (lf 1117018064799334464) (lf 29139809902597) (lf 29139809902597)) (node (lf 7449862223) (lf 16846094520) (lf 7449862223) (lf 7449862223)) (lf 9445881521099734106334) (lf 1035913683047612444))))) (node (node (node (node (node (lf 155659) (lf 94568469676060) (lf 155659) (lf 155659)) (node (lf 125355869642914) (lf 1035940077903855688) (lf 125355869642914) (lf 125355869642914)) (node (lf 16040714443) (lf 138001460543550) (lf 16040714443) (lf 16040714443)) (lf 17249067233)) (node (node (lf 112711552966797) (lf 123156845821992) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318457409680) (lf 1867862) (lf 97318457409680) (lf 97318457409680)) (node (lf 15101305037) (lf 12348604424) (lf 15101305037) (lf 15101305037)) (lf 3506485)) (node (node (lf 14563860629) (lf 105564659679296) (lf 14563860629) (lf 14563860629)) (node (lf 140200686117051) (lf 1103472078054785036) (lf 140200686117051) (lf 140200686117051)) (node (lf 13208400242012188368994) (lf 6272613645666841002010) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3506545)) (node (node (lf 2214846487) (lf 1144034160575987764) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821732469624815622) (lf 1130507970812559392) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056403) (lf 118760410644548) (lf 2056403) (lf 2056403)) (lf 112162668757003))) (node (node (node (lf 873787397950750852) (lf 8043645193033766928412) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 10994520702000933650442) (lf 8486511190180933402696) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1008921229322191048) (lf 1130534361507938372) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3482023)) (node (node (lf 1433759) (lf 900825483422728232) (lf 1433759) (lf 1433759)) (node (lf 1515699) (lf 15302656096) (lf 1515699) (lf 1515699)) (node (lf 140202833862815) (lf 1044949469739221000) (lf 140202833862815) (lf 140202833862815)) (lf 3522881)) (node (node (lf 50031738724379) (lf 1409108) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926223028272) (lf 1130534357749841932) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108608659657) (lf 101165807747104) (lf 128108608659657) (lf 128108608659657)) (lf 3408255)) (node (node (lf 12819095703) (lf 8486403096093294919738) (lf 12819095703) (lf 12819095703)) (node (lf 119311039013061) (lf 137999715713060) (lf 119311039013061) (lf 119311039013061)) (node (lf 16712130791) (lf 122060287705182) (lf 16712130791) (lf 16712130791)) (lf 981894675969933323))) (node (node (node (lf 13221666949) (lf 13691486236) (lf 13221666949) (lf 13221666949)) (node (lf 97318390243469) (lf 14631403610) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531270608053633044) (lf 1130534361910591562) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3260687)) (node (node (lf 11879456909) (lf 126450682986536) (lf 11879456909) (lf 11879456909)) (node (lf 16711688377) (lf 137998104625160) (lf 16711688377) (lf 16711688377)) (node (lf 123710025179345) (lf 7674512144379207122956) (lf 123710025179345) (lf 123710025179345)) (lf 3244369)) (node (node (lf 8043618171440365453450) (lf 139653278957694) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9445602264933595480224) (lf 1130500273559961622) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 139654017630414) (lf 8781442902787499622436) (lf 139654017630414) (lf 139654017630414)) (lf 981870490002604060)) (node (node (lf 15100813471) (lf 8265123232001670463546) (lf 15100813471) (lf 15100813471)) (node (lf 927853687049044106) (lf 1130534359763107882) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9445854497302812360920) (lf 118761215098950) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 123151745466379))) (node (node (node (lf 614411) (lf 9371927859933582409756) (lf 614411) (lf 614411)) (node (lf 12819243183) (lf 1035947767908483156) (lf 12819243183) (lf 12819243183)) (node (lf 12765570287405265141786) (lf 101165404733448) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3178785)) (node (node (lf 14161240211) (lf 16643981352) (lf 14161240211) (lf 14161240211)) (node (lf 12685107373) (lf 16844898312) (lf 12685107373) (lf 12685107373)) (node (lf 15504023779) (lf 828752501322055700) (lf 15504023779) (lf 15504023779)) (lf 3277151)) (node (node (lf 103914386186389) (lf 119860458373172) (lf 103914386186389) (lf 103914386186389)) (node (lf 125907571876035) (lf 1130496975293464602) (lf 125907571876035) (lf 125907571876035)) (node (lf 974931) (lf 101166881488944) (lf 974931) (lf 974931)) (lf 1409035)) (node (node (lf 1351843) (lf 1035940077366984768) (lf 1351843) (lf 1351843)) (node (lf 990906280989720716) (lf 1130531061630828592) (lf 990906280989720716) (lf 990906280989720716)) (lf 1810621) (lf 1867915)))) (node (node (node (node (lf 548899) (lf 11544002588) (lf 548899) (lf 548899)) (node (lf 1892515) (lf 1035937872303784008) (lf 1892515) (lf 1892515)) (node (lf 53331750412361) (lf 134704671473726) (lf 53331750412361) (lf 53331750412361)) (lf 17248821441)) (node (node (lf 139275) (lf 139649520484392) (lf 139275) (lf 139275)) (node (lf 3959857203) (lf 16643981398) (lf 3959857203) (lf 3959857203)) (node (lf 53332690034775) (lf 122058139484168) (lf 53332690034775) (lf 53332690034775)) (lf 3440955)) (node (node (lf 12416458901) (lf 125357211877440) (lf 12416458901) (lf 12416458901)) (node (lf 140200686117039) (lf 134702523580428) (lf 140200686117039) (lf 140200686117039)) (node (lf 16040911075) (lf 972870988335497242) (lf 16040911075) (lf 16040911075)) (lf 3375481)) (node (node (lf 4228112411) (lf 136354743648308) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453701) (lf 1130517866417356832) (lf 44535120453701) (lf 44535120453701)) (node (lf 1728691) (lf 111063023042630) (lf 1728691) (lf 1728691)) (lf 981886982677020730))) (node (node (node (lf 2483101701) (lf 9371810766343270563868) (lf 2483101701) (lf 2483101701)) (node (lf 102816082665643) (lf 1117018065336205384) (lf 102816082665643) (lf 102816082665643)) (node (lf 1008921229322158224) (lf 16443441222) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3211529)) (node (node (lf 1187857) (lf 112163608395816) (lf 1187857) (lf 1187857)) (node (lf 1515671) (lf 136354475212896) (lf 1515671) (lf 1515671)) (node (lf 1008928926708908190) (lf 1071984262045827080) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3227973)) (node (node (lf 85232590831888008332066826) (lf 15302230102) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691389105) (lf 1130493676355878932) (lf 106115691389105) (lf 106115691389105)) (node (lf 136355080093924) (lf 8560172043696106668064) (lf 136355080093924) (lf 136355080093924)) (lf 3539327)) (node (node (lf 1318945) (lf 981896881435787322) (lf 1318945) (lf 1318945)) (node (lf 1044953874766045380) (lf 1103509463061299236) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 2023655) (lf 1071978769453793374) (lf 2023655) (lf 2023655)) (lf 119860458373131))) (node (node (node (lf 188423) (lf 10469670940) (lf 188423) (lf 188423)) (node (lf 846773498580123788) (lf 1867980) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12618104422856248672278) (lf 1130534362313244752) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3162391)) (node (node (lf 14027202705) (lf 704552) (lf 14027202705) (lf 14027202705)) (node (lf 1414164371814629402) (lf 137999446966280) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 141302345441489) (lf 8781316788803793485836) (lf 141302345441489) (lf 141302345441489)) (lf 3424597)) (node (node (lf 18143888236557) (lf 900822184887795764) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 1130511268676403222) (lf 4765294659) (lf 4765294659)) (node (lf 1144045712428351662) (lf 118759605174308) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 11543052299)) (node (node (lf 15100813469) (lf 9371927876426256826426) (lf 15100813469) (lf 15100813469)) (node (lf 114912724082885) (lf 1130507971886301232) (lf 114912724082885) (lf 114912724082885)) (node (lf 9445854496202495295672) (lf 130856380121158) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 1008926169741606923))) (node (node (node (lf 1663115) (lf 15302098972) (lf 1663115) (lf 1663115)) (node (lf 16040452267) (lf 1867860) (lf 16040452267) (lf 16040452267)) (node (lf 122610245066955) (lf 936836688792256520) (lf 122610245066955) (lf 122610245066955)) (lf 3195173)) (node (node (lf 46732801187861) (lf 119858310889524) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992669) (lf 16443441160) (lf 12684992669) (lf 12684992669)) (node (lf 15504007331) (lf 882806691967041556) (lf 15504007331) (lf 15504007331)) (lf 3408225)) (node (node (lf 103914654638221) (lf 136353133035572) (lf 103914654638221) (lf 103914654638221)) (node (lf 125907571875973) (lf 1130511268944838682) (lf 125907571875973) (lf 125907571875973)) (node (lf 679987) (lf 1044936280431722544) (lf 679987) (lf 679987)) (lf 109955995041803)) (node (node (lf 1400995) (lf 981890277923536960) (lf 1400995) (lf 1400995)) (node (lf 6376005711) (lf 134703329247300) (lf 6376005711) (lf 6376005711)) (lf 1720444884563640414) (lf 17046683659)))) (node (node (node (node (lf 1335429) (lf 981870486713958428) (lf 1335429) (lf 1335429)) (node (lf 57727649128485) (lf 981894675970048072) (lf 57727649128485) (lf 57727649128485)) (node (lf 12396644407632502259728) (lf 1130531062570352702) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3195139)) (node (node (lf 81605370723245044590002182) (lf 126450682724392) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550824099) (lf 8486511200076538052698) (lf 12550824099) (lf 12550824099)) (node (lf 69825364451407) (lf 107756837699592) (lf 69825364451407) (lf 69825364451407)) (lf 3244351)) (node (node (lf 101165808402580) (lf 1035937877001551944) (lf 101165808402580) (lf 101165808402580)) (node (lf 17114325179) (lf 134699570216972) (lf 17114325179) (lf 17114325179)) (node (lf 8121032807) (lf 909828290133966874) (lf 8121032807) (lf 8121032807)) (lf 3473785)) (node (node (lf 6375858207) (lf 17046683700) (lf 6375858207) (lf 6375858207)) (node (lf 44535120453641) (lf 1130534359092019232) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023543) (lf 127555697705030) (lf 2023543) (lf 2023543)) (lf 12483387450))) (node (node (node (lf 4630618117) (lf 8043681221830785957916) (lf 4630618117) (lf 4630618117)) (node (lf 783720904639398026) (lf 9372062992111659581512) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107603027) (lf 138004279394374) (lf 6107603027) (lf 6107603027)) (lf 3326217)) (node (node (lf 5435957261) (lf 13422362664) (lf 5435957261) (lf 5435957261)) (node (lf 1466519) (lf 1144040764491153510) (lf 1466519) (lf 1466519)) (node (lf 1144036915530023070) (lf 6051198665889813790732) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3260743)) (node (node (lf 102814874558611) (lf 1008926174841929818) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115557171377) (lf 1103509461987557396) (lf 106115557171377) (lf 106115557171377)) (node (lf 1957999) (lf 999917875270238240) (lf 1957999) (lf 1957999)) (lf 864776894657298443)) (node (node (lf 53330676293649) (lf 981886979388637242) (lf 53330676293649) (lf 53330676293649)) (node (lf 127557846040777) (lf 1130507971483648042) (lf 127557846040777) (lf 127557846040777)) (node (lf 25233924214) (lf 999917877283504190) (lf 25233924214) (lf 25233924214)) (lf 5772050443))) (node (node (node (lf 9740205138888510980100) (lf 125354795253788) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288719403) (lf 17047322750) (lf 3288719403) (lf 3288719403)) (node (lf 16711885001) (lf 1103509466953613406) (lf 16711885001) (lf 16711885001)) (lf 3293463)) (node (node (lf 1812111379) (lf 1035951066443415592) (lf 1812111379) (lf 1812111379)) (node (lf 105015911211163) (lf 138000520839176) (lf 105015911211163) (lf 105015911211163)) (node (lf 8302034753247350751392) (lf 828755799320117260) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3359063)) (node (node (lf 1279039888305635340) (lf 981890277923356724) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13624713411) (lf 1130517865746268182) (lf 13624713411) (lf 13624713411)) (node (lf 909361) (lf 828759099868315690) (lf 909361) (lf 909361)) (lf 1138728)) (node (node (lf 12953329809) (lf 136351925076026) (lf 12953329809) (lf 12953329809)) (node (lf 121510062301381) (lf 1103492971191943216) (lf 121510062301381) (lf 121510062301381)) (node (lf 2105595) (lf 8781695136252470034526) (lf 2105595) (lf 2105595)) (lf 14630871130))) (node (node (node (lf 1206973497100812292) (lf 136349911810076) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1450033) (lf 16643981396) (lf 1450033) (lf 1450033)) (node (lf 9224371956933029675210) (lf 101166075904008) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3309867)) (node (node (lf 85771907383428) (lf 136350985551924) (lf 85771907383428) (lf 85771907383428)) (node (lf 69823350956091) (lf 138004279394312) (lf 69823350956091) (lf 69823350956091)) (node (lf 128108474179749) (lf 999917874464931860) (lf 128108474179749) (lf 128108474179749)) (lf 3539297)) (node (node (lf 6936696433977169445004) (lf 123151745466420) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8412634141899923931268) (lf 1103472079396962336) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2007267) (lf 8781695110963702595632) (lf 2007267) (lf 2007267)) (lf 15301246987)) (node (node (lf 15235113123) (lf 119859653066816) (lf 15235113123) (lf 15235113123)) (node (lf 7449731147) (lf 134704134553680) (lf 7449731147) (lf 7449731147)) (lf 141304358953151) (lf 85767544438812)))) (node (node (node (node (lf 1597579) (lf 8043618171436002656284) (lf 1597579) (lf 1597579)) (node (lf 1333122667527872520) (lf 8265123239698251857992) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 123709085556937) (lf 134704671522884) (lf 123709085556937) (lf 123709085556937)) (lf 3293443)) (node (node (lf 1695889) (lf 981886979388424232) (lf 1695889) (lf 1695889)) (node (lf 169328347856916) (lf 136354072559706) (lf 169328347856916) (lf 169328347856916)) (node (lf 105785658228184424664121374) (lf 114354578571272) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3375425)) (node (node (lf 118759605141652) (lf 1671340) (lf 118759605141652) (lf 118759605141652)) (node (lf 17114325151) (lf 134704671064076) (lf 17114325151) (lf 17114325151)) (node (lf 8121032745) (lf 6493992592248802672672) (lf 8121032745) (lf 8121032745)) (lf 3219847)) (node (node (lf 14966595743) (lf 105565599039546) (lf 14966595743) (lf 14966595743)) (node (lf 57729259970569) (lf 138001058660388) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523800679) (lf 118761215950928) (lf 8523800679) (lf 8523800679)) (lf 105558753935371))) (node (node (node (lf 10000375941) (lf 9371846795140289593372) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292645) (lf 136353133035604) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569875) (lf 1130517869235929162) (lf 14698569875) (lf 14698569875)) (lf 3326221)) (node (node (lf 3288604689) (lf 1671208) (lf 3288604689) (lf 3288604689)) (node (lf 1107989974287270038) (lf 136354877866086) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 193520556818464) (lf 7010429357724455305228) (lf 193520556818464) (lf 193520556818464)) (lf 3195211)) (node (node (lf 120409073868947) (lf 125359359361120) (lf 120409073868947) (lf 120409073868947)) (node (lf 141300197630113) (lf 1103472078725873686) (lf 141300197630113) (lf 141300197630113)) (node (lf 8523735119) (lf 792723699068698660) (lf 8523735119) (lf 8523735119)) (lf 85771235786780)) (node (node (lf 10805829789) (lf 981886979388653626) (lf 10805829789) (lf 10805829789)) (node (lf 113813212455107) (lf 1130517867088445482) (lf 113813212455107) (lf 113813212455107)) (node (lf 141303956185305) (lf 972891881875308612) (lf 141303956185305) (lf 141303956185305)) (lf 1138772))) (node (node (node (lf 1138699) (lf 1026940572277620764) (lf 1138699) (lf 1138699)) (node (lf 7449468971) (lf 704596) (lf 7449468971) (lf 7449468971)) (node (lf 1558297154224275530) (lf 101164465094664) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3391773)) (node (node (lf 14161191059) (lf 136354743648296) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150619963546) (lf 138001460477960) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9445746396616225063072) (lf 1044936278015803404) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3359067)) (node (node (lf 88521223397517) (lf 1035937872303685684) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235375299) (lf 1103509462121775126) (lf 15235375299) (lf 15235375299)) (node (lf 860209) (lf 936849888971980842) (lf 860209) (lf 860209)) (lf 123156845821963)) (node (node (lf 8265006124671624773776) (lf 8486403099391829803072) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 990906280989769924) (lf 134704671359024) (lf 990906280989769924) (lf 990906280989769924)) (lf 2105565) (lf 15033171979))) (node (node (node (lf 112711552868493) (lf 13691617320) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751783085) (lf 14630469718) (lf 106114751783085) (lf 106114751783085)) (node (lf 9224371956382669815962) (lf 1044931877552914440) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3375413)) (node (node (lf 1252047977422446598) (lf 102266124795962) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 96114251527134608856825886) (lf 1130484879725854732) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1099005867796758692) (lf 8560081966206000955414) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3375473)) (node (node (lf 8117414155484147122316) (lf 1008926169741606964) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 56630687899719) (lf 1130500274231050272) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023651) (lf 118760007991358) (lf 2023651) (lf 2023651)) (lf 136347495333899)) (node (node (lf 1315073083908046852) (lf 136352327729216) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 14027448523) (lf 138003608961118) (lf 14027448523) (lf 14027448523)) (lf 9445881521099734106302) (lf 10469310492))))))
set_option maxRecDepth 524288 in
private def p27485 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8ec11c8021014e39c2705c1a11c15059603585d30baa036c0b281469d9f0b3c1478898965b174413a8acd8806153249ac7250e46398a499c27712662c42258c4b1159924ce13a85d1165a0bcc15c85490ba2142c7858f0716922ffc4998ecf126924ce7858bff0afa15d42eb85c90a6e174c786893312793c3628f8de69e171744204854c9e0f174c44285d1111e3c1c4414f098896036475c4f07892a2ffa755c40301593aa60278bc317763aa40ca8eaa9e0b09d4781c5d10a993bfe06d8e88965b09dc77f8b1096072cb47818aff029a2c0a781c153029e2ca2596cb2d16c605445824eff84ea17442ea8eff04ea1744054854c9e030fa42a64eff85820c82726c28f1c993bae7758b3b030a2cf277ec0fb0caa19d637e867504513bee07d80d901aa2ca274ac229012e3a543394ef981f62d0a77bc0bb016a2b1a766c66b0c631c34318461b8c363b3277ac04f01f53ae602780971d720402779c0c3012d393614e8e4d059d3bc6392868a9ddf174c03783c916320f4c6164eed817e02ec5674eeb830e06345b14ee98e3e18ea773c04101113b9638f86729dc706140a78ee1812e01d476fc6410e3a18e2741c3ff1d053b761fb83fb1851188e35c80970c46192a75ac645012d185604b86410c8a185430d862d0d6a3ad402c4edb812e0e143228ed98e1a1ad276bc2ab17fd3a0e03485d31d053b561aa844b07153b4e2e985d1096d3b461fd8bd49d0b0d5473fc45d0779382e0358e7e9623382c74d8e8505522c445da4ecd8ca603ea764c5d30ba20fc41fe8bbf1bee2f0a754c0d301b23a245b34b119cda0aa413885db0bae17542e880651d922c441a583210572060c0d581a31d513af606c8ec496233b247368e0b05523a6c13885d50ba2067419082b91d7a2c42765c055000603ea75ecb491d96063406c804f016a097c03287691d9a02b41f48ebc9d9f112c5f94ecd819a156c5fc4ecb96d60734747467980e609f431d871f0cf13b261548bca9d8301bc1ff80ac9c170aa41388e6d1c16060c0d581a7034606747604ec79d72025a762c61d012d3b0e38686529d8301a47518eb31d522f2a75fc44b16913aa612d8b4917062dac02780d9017e03ec7548eb98ca61c34322461d8c3a191a705c2711cee01a47518e6d0bb6175c2ea85d1064202b41a582b902be3acc75c8b6b1796096c1f48b49009e036470580bb1d7b025c5f986450c36194c080855b08962fe42008bfe9c17174c573867d07fe10047058af31d77112c53f467d8ab62bb2310c6210cf93ae65a4818d16d53ade0c6819116b93ad600283849d67018c0328b669d6301041024eaf8e3a193a0fec1fd11e13ab6027802f017239f602a80971cfa18b2755c44b02013aa65a48bff009e0ff404b4ea79796085456d4ea58496223273bc5db0bae17542e8809b018a39da751c5d503de08f230ec61d0caa03ea750c18d01f5057e0af8e8e9d3f1c7c32d4e9b8bb61754127825300da09b474d4e9d84a63a6e0f4823c9d33101425b46b18e3a1ac274bc3ed00a2064404b86410c8a185430d86c50d6a105c24783829d2b1c7c3214e93833a17542e8826706660c82748c66703753a3e2ea85d31d1b01ac0a24e8b8baa17440ce833106413a260d18e709d0f193c38e862c9d0b1754105c06d04153a0e1e983c89c2f01bc70b4e8184ce031c1434e7f8baa174c73f420b84da08e2103c207002e082a73fc0e1029139f638e86409cf70fe461d4e7984e21c0e0f382128c4f189c3814e7786960c8273acde30b6539ce00c8025040924ce24a89329ce317542e98e6f80d605226f3c5991bcd39b61548c029cd702a41904e698826147471a4e4d9c9a1a2a0f9c1f103e61642314c6290e31399e03e83e69ccb049c0aa4e638b3217ca730c7210d01189638986250d460c9a72fc435088939762d1837f0899396e0d583211cb302ac25a4e578b52164c30682c30b9539560f680268c5718ac34f4e53897e10d43788e518d9e1112727c683065218943514e4d8e4a19fa725c6610d9f1c5436746df8dbe1c9432e4e498ba216942ff4e478d96391639286de9c87075426f46d78e4a1b5a720c5d505ba0b7c14b82369c7f1c543414e3d891601f40e9817c9c7707dc13782369c730bb42f44e3784d608da37fc7230e4a1bfa71ac5b31c6712f4218c7130e2a1bc2213c427013e10c2718c6050b9138be21a84429c5b005401183749c5707ac0f48e249c530b74712806d03d209b411b4e27994a0e5465042e18baa0b9c1704e258baa0b82711c09b013e12ba34ac71d0d2938862e886091c3f0bac2f44e1d8d6e386e37e86549c33029401341ed83d607b42c84e17880a0f3270ac4090159384e06f84409c23067c25745cf8c1a173a707c5a70b99383601180f69c17116c2e88df70961382624383e69c0f164c2d285ca9c0b132c701c401085d380614480a703bd37fe2e885d513b137f60658dfb86760a226fcc401085e026c25944b195d2117457943c580de0d5c1e244ad896202a42564df7833e132c20084b2878b0f3c1ff83c49beb161c2bc8df389160bbc2f44df18b0e15e41768def891617a26f6c26f047137ae0f782349bd3121c2f4442581be039c0bd441d883a10940564de78b6a37962f88de38e1e378639287229bbf16742db4ddd81ce050a6edc5b70ad20a726ecc48f0876117a526c4131499) (q (ReplayFast.packedGroup 6 0x13431a86571d953b361fe8e7a8cef1ba433b4ea59d4a2dd2753c0ab085d3a961658bc68d5f1c343574ea383d2093a35cc69d0d71393603485d5048208e25cacedf012d090e020824316e307a41024b418c86025a598cbb305962f3a391c06d15751c4e797832a8d9b3b340dc468d859604b2342c04d016201cc02b86838c6218f2340c0d901f519c621d848f08c1193e06588228a47099c19043a38a9a2faa198c0a71651051619883a30d0619d40a2852303ce193c3428ea3058219c439188d3041215d42c284f90b3216dc38887130e421c5434086cd0d461a3419383630baa0bdc4a9829d0ade110c4dd4b2f843a3c9c38b4723843616d45ca82a90e22305c39083250d021a32338c67506620e8c34181450c9e3a8c34282c10a2a16d438887170e421c1434086710d1a09ec10e468d8baa267c78689588c9f382c03585db0b1215f40cc815f1e461a3415f4523828a19d40358523033239c40af80210e45148e1d186751c162d040a2868300d60cc402685db0d0a2de42cc80b9030e2aec128824b02ca09dc597802d01aa16dc07d87170c9e1c1438e86710c5a08742918056828b0e8c33a8b31028a3a8c1608b70973f39c406d8180828b19d41d18b3100d6174c2ea8199028a2e7c0e68b7185523c545d14b318cea234c0f3820491a701ac2ed85d90ba6175400a80450082051c0a4819903011a0e33a8683033239c4010815f0ba2382c03585890afa253439188d31d4a0afa469c5db0d1b2aec127840f81960cec41143a38cea01ac2e881f907461a0c0cc8e7102be0084391894c87471a341988219042a19d42ea85b50e261c54351840f07463a8c160895312b21a2e17b8326881f19d403581f90332057c73880210e4617541988e0b0d1623d4480840f0582244a346c331042a07e433a8e0b00d617442ea8685035e0664738815f00421a2c3468723129a24044a5840f0586244a391c5db0baa094c12886f184c608f2346c5d10baa265c4ca895311a60b0c4ac832b05ee1a8435387210d521a3439782cf0ad217ca345c5890afa0afc7498ea68d0b19d43428ea3058a2652342c6830cea3a8c16282c1066217544ff89d7081f0bdc72643a383f219d475182c100d6176c2ea83a3051e0a6c4808abb0d1609440b28b3087470cc410c86751d461a0c2da87130e2a1bc4351870f0e4a1c8c38b87050d761c44390868d0d0216640fd821503f20b040268e0b00d615d42e985850baa0a7c07581190d0a02e4207832703120be417b8f1513961e544ea84fb09fa0d8c1d589a90d160e8c04b86450e1a194c55d8b4301aa3be255dc5d51e590e8e24b85ef07e20fec1d1468b8bb63c4a207c5750ba616142ea87a313ee267c4fd82d3059e13ec27e825d045206241d5867313c21c7c3218669012e06f424b840f09791a1633a8e0b0baa2cf419580d50f46267c16982cf16e2097477e46838cea3a8c16282c1066217442ea89d91402265c561828f0d0a1a0c14e821504320cac35385b90d521c6a341c685066219d475185d1058228041628ac30d121a0c35487150e361a8c195821b0b711a1619886751d4617442ea89d9058228044cb8e4d051e174c55085750b0a0c94345829d0d121a1435487050daa19c410e8515157613e41b18a791df710dc221468b866219d475185d10baa27641608a01132e0b145618e4d051e176c0fc82191e2a3bec392868b05a63c4e111824b04a23c4606388229df71c3c2dc4e4d851e393416782151e213a8e70585890afa045c77f82be96e306540c98e63059e2dae3938b658e421a325b1c04d0172061c0dc80fb1d8619aa594c09b05112c0e06582888ceb2dc433a8b2902262daa141c0c7048e0a0a33acb6b0cea04545b8482384ca0a2233acb6b16c619d40c48eeb05562db233acf3116d2176c2ec80eb02f62dac160882316063b9c5b280691e262db4157826516763a8c0278efb16ce3acc32a825d03c619d2789c2a916d5208e2e885d5103220b443c8823051e0bdc7894f318bb61764075817b16c62dac1608f31105a0c941548b6c9e632dac160833104f63cc44ac4f338b3212447344f3181de27aa773c069018e091c7734f2f9e3e1a8a796c1ef04d608f2795c4b909593ca633b80110dd2187a793c7050ce118a631486d29e2f10c425f4ecf904603bc4dd45b58b3216d2752c19d1d263a240af8021002a3a6c1024b5b8e4e1b8639086e091a7174c4c1849512f522b613d83268663175476788a3066222b42e888e905ee06bc1948f170d410cc67678b5b11a62db41988b6a91a72d6c76781af0ba6234c2e888e90eae17540cc814503aa236424884bf09221bbc37987210dea1b8439684610ace17ca5adcb5b01f23b3c2c4857d05e60afc161833b11ce3a9444c4f25897e10c42db4f1f8e2a1c4a752c5d511460a3c2e888e90b32176c2db87110e421a04346829d05a607e41118ea48c93192404b4b5b9d9e3c7c0848f1f1d9e04545ad4f239d263a6a767c5d51146174447485db0bae3b3c17982f7115a3c8616083449e3f2d247058b6a9e3b1b7437a872c9d9f175445185d311a6174447488cf0b4212542f987270e421a347674f1b8e421b3278bc7210d1a3c5a78cc28f053d3c5e2ea8ecf11453c562e885d51202253417b89129e270b3c788c3270c5718ac3454f0f8b42124c2f94f0d851e0a72783c06b0baa) (ReplayFast.packedGroup 6 0x1c8c75981830c861c7c32d812f01b2186c5a64e85824639fc0058b611e823ce43918eb3030601340958e85012e3cac7b3c1ab1eb72edc12f8c189e571c8c79c81830152028402685d3035a39b412f8b431786112c22e8ef9177a19541e686fd069a0d5c35b838307262ee2742c00b0306174c2e886410e3a199c5a78f2b1e852d3e322870d0ca6060c02686811cfe2d8405480a70142174c5ae845d16a60f345ba8357169d39fe0058b611e823ce43918eb30306013407c81a71eb62edc60c825f012e190c38f86bf180a3a146044c059e721c8c7598b61030601340058f4118322edc12f80970152029c05085d318070f345ba83571809048e00585d3024e048c60181af033606745f38c279d762d32601cb1503563d0458a8e6d034e1c8c2e98b991747097c5a18ebb17852e6658a81a705522d8479c87231d66060c02680970c8a1c343298b491df2112c5ff4b158296002c5b08f4107463ce43918eb3030601345db8c19170e097c0a780971626190c773871f174619cc601400b814e0e8c17981450016066c2c4857d1bfa0afa005cb1517323ce43918eb316c2060c0268f411676025c321871f0ce6196c165800b02592c5658a8f390e463acc5b08183009a3d0459d80970c8a1c3432986410e3a1b145df8b7b072e309c5e184bb082d2e6673f8f390e463acc5b08183009a3d0459d80970c861c7c339865b17323cd61658f318262002e00582269733052c58a8f390e463acc5b08183009a3d0459d80970c821c7431683a3177e2dec1cb814f16123b9c5cc802f00ad39fe3918f391d663d0459d8b610306013404b81270746191c37e86991cfd3cb60f182269df3013407e4e7f8e462cec0c1809b014e3be258acf390e463acc5b08183009a3d0459d80970c8a1c3432986430e3e1afc58a81451e5a2ef41aa8c271cfe2f0a796cf41028a0b2c79c87231d662d840c1804d1676025c32386fd0d320e8c04d80a70e462cec77ccef905f93b7e04d80a7050d27162e985d10baa273c4e2845d1da3112c5a94c279e721c8c5b38183009a06a4610c68116852dbe2e985d10bda11744334b3b84ba3cd258acb611e823ce43918eb3030602a405380a1009a174c1dc83c9079a0f3c7418b15178e2ee41308b75012d2c560128b611e823ce43918eb30306029c026825d012e2cec5ba8c2716de2c542f682cb00563084771819b171130862e885d51e622d3a5bac6450e1a1ad41a68025009a0e4c5b9cf2307092cee79c87231d662d840c1804d04ba025c322870d0d6a029c59d819f1e463cb259dcf390e463acc5b08183009a097404b86410e3a18b459d8b7517112cee12e8b611e721c8c759804d167606a45b98c211dbe2c8259dc25d16c23ce43918eb3009a3b445a78b0116763b7e0188ee29da33ce43918eb316c2060c026825d012e191438686530c821c74316868116de2dd6018839300ad2d867a087231e72060c1fd83f907da3b745ba8bc71cda31646278e831832067c0d48b2705962e5c5b0814f1e7d2f9e7a18c13033a2e425b4c2a917fd186e1548b4887473ce40c180a9014e01342e8861b16d20e8c5e781a703562c445a38be30aa23b7c06c850117ce2f541cc83f9089603f470e83888747186c05480a70ba23d9c76883a29ecf1c8c30d8bb304ba3ce45b482cb1ebb3acc0c1804d1eb93d9612e82cb1ec7003c1164f4b84ba3d2a7afc5ed06053b2622585ed1389186e05480a70ba2153430d4e7b84360e6430ac04d0c292db604b86470dfa1a6417e461b8e462c447a8861b1e723acc0c180a9014201342e98b6d1d922dd45cb8ea50336067c5b08c5901b239ec04b86430c8a1c7c386865b0d6a04c422e8c47079a30ec1a6835708960e0c1c98c269d93013479c861b16221c8c7a88ec916d93cb605480a1009a174c62083cd18660d341ab8f2c9e8b3d141fe8f5e9ec3025c32386fd0d320c0a764ceb3030619d47b08b7b1d92066c0cf8b431786036475c844b17753d860c182cb1bfe17b411586730e3e190c04b8f451ebf0fec0cf8c329ebb025c321871f0ce608aa5b6c7231d663d0c5c38b6d1826066c5a680d903063d346038ebd88963ae2601c723176e3ce475981e30451186e39180a9014e17442a68b111ea2186c1928c1917da3ce45b687231d66060c02682af180e2d341fd8ebc8c3702a42e880a70a9a2c442eb85db035e0d1c3918f511eba3d7c3918f391d4a2dd40c1804d18060abc17e8b610d2e036430d4f5f9e721c8c7598183009a3d7c04b86470dfa1a64320871d0cce174c17e867513ee049c0dc4f5d9e721c8c7598183009a2db460c8f5f1eba025a7afc5d10a7e28027aec6451ea61c345a686530d013b7676e8c3b07e6311a7adcc1303522d327acc641012d3d5e7418c089eab0c9416588f89ea70abc5f64f519e7609645db4f4f8596271a7a6c3f9180d3cb67968c20877b0d541de4f4b8bda3d2616583029e8f174c2ea8b87171a0b2c22e89ca9e8b0fec5c54f43833e06ac5c3470b8e421c2c2b84f418152029c781467b8c6219ea79fc0d900c604b479ec5d30ba2196c38f86691e573cac0dd4f3b84ba095c5e74f398242051279bc04d00620e7c02b4f3584c22f1a798c44b138930de76f8ba7043230da796c39307093c8e28082129e27060c04d80a70bda3bf61808ef986460a2276fc0a9014e174428585509d97))) (q (q (ReplayFast.packedGroup 6 0x9cc2e8812b0a9919561f5804d06aa19524e2c04d0cab0e5c1c2412b825631046248c33161a304c32a8ed71d6d19562e88397025631041aa83eb009a271402686b70dfa19545cac2b90d022e62586c12b18660e5c1aa80a507d602f4031804d0ba2063c55d8bc304ba025c322870d0d6a27161c289c18a02152230cc0bb01622c32112c3cd069a2e22095c2730255048e09180968257174456685d10a9a04ac112861908ba064403185d90bae17541f48407185230247428c3f1732271405e80d90896124475c89c104ae136c5b9ce9317b1186622e85d10a9a02942038abb177908962e88acd0ba20aac112825d08ba06440958063009a30fc05e83ef012e190c322871f0e1a19cc35a8c3f07de18625aecbd9177a0bcc2ed85d70baa03340648b8d068e093c7aa4b3d8bb617540368239047a02b40f48e7e8c3330a4113c3970c32089a346c00300ad186602681e1001e2dca112c45d024a2e545d68bba8257049c09582250d1a2cf413a861918252cf65ae800b0ba2175430c8c1306420c8c5b18b911d162ffa346c1270252018c026868d167a1034756825504ea2c547a680b100563b8274bc4031e052cf634680630bb2174c74b806f080e0f241e6834d06ae0f9c0388ead04aa09d458a8b3d180d3ab673b8e978d1a1174112812b024e002c2e885d51732302413a832106462d8c5c68e8b17e9089611286191dae304a30cc2cb0e462f0a112c68d044a301c13a8e968557101c2a642258d1a117409581270252018c02685d307f20aac756840d08062cb458a8c09016200ac03783cd069a01d431e863b0e1a1c7c30c86430022089404b4ead88ba1a342ec85d31d0a01bc20383c9079a0d341ab83e700e23a5c12a827517122c5274bc45d1d0a39de2038f02855717441558403186e2edc13a854c8557002c2ec85d31d0a01bc20383c9172a0f345db835704ea0aac1f380ad018e39da742cc0905562fd2346c45d05961a345dd8b95185139fe0648252972b1754036826f047a00942e9840707991a36165845d024e04a4031800b009a0fe473f868d081a03342018c37177a0e8c03780b1005602b403a825517291a3622e800b0bb2174c092806f080e0f241e68025069a0d5c1f3868d018a2e24056826f177d39fe1fc8063009a17445d6840d080630dc5bd83a3017200ac77182550a9930de2018c058ba209bc2a64bad88ba002c2ec85d30baa0494037840707920f34012834d06ae0f9c038868d17120e8c137823c9713018c59ec0bd072e3a5a346c5d504aa0964056823d018e2eca092c7231779048e322863100b1002e0a2800b0ba617544e58125033a048c60281230d19002e09180a9001602c405e8eef1852048c092819f08ba30ca580c4d1085d048e092819f033a066c39185d30baa3d04091828317462a0e2e98c2718250a0e2e985d1176e2d0c5e18bc7089617b454141239e8204940cf819b033a002c05e80b101761c8c1d18b01162a0b2c59e828308ba048c5f14b3d964e2cf45bccb211d06312259ec5d10baa3b22593cb271d06313a141cc47188217b44e241238e46002c05880bd024a067c1d1819d162a0b2c0cd8b0101b2024479c8eb3014e0d5422e8b2102462eb477381c105052c566098c0d162611747ab4b0197322c047418b5687472f0c5848bbf08ba3a0c5de412f889626fa092c00b017204941548b82824b002c05c80b1160a02f45c78e83171a1c8c5bd85d5170e0494165835117120f644d84125801602e40588b05017a2e3c741872316f602ec5bf80911e723acc5c38f4705962e440d48b3d01b2048c5bc81e7048e3ac2091c04d005e078c794822c801705140058f390e463acc0c1804d025e048c0cd819d033e2d8409280970c861c7c32d83a28c3717b455043a396a22eec60380d9059604c2091c1230c363d0400580a9074630ec5c58edd07e2053c77743a3986e002c09181ab16c20e8c79c87231d66060c02680970c861c7c3398c0705962c5261bc00b0d1930863918bb4980b0b2c6034be7980e2e9e2e985d517470b2c4e5464b8c96025a097c00b1e721c8c7598183009a04bc0ce819f180e2d845dd8125012e190c38f867304570b2c1154b9996ba11745a9412f824604bc30dc1a90356002c79c87231d66060c5c58f3d0c352d86346825d180d1a363918bba8c372d445dd8c0701b21a32097c12f1e82186c7a28b968c37002c054814f18760fc41fb8eef185104be09181a903561c8c097861b169f2cec7ad461b824606a4093800b07463ce43918eb30306013404b86430e3e19cc58a861a96333d941dd4b1582962e2c0a78b191dce3cb45d3461b9e721c8c7598183009a025c322870d0ca63082097c14b00160e8c79c87231d66060c5c58b511776301c0a7825d16323b9c61b8ead174d048e0918f39035a0aa40058bf28247002c09181258152029c7818ecd1865048e391800b1776069c603825d05963ce47ae400b828a174c2ea812f0246272c09781231cfe002c0c181250c3606ac7a18f3f1699186e0978e7f16c23d0479c87231d66060c02681ad1cda2d3c04b825f1e5603645a14125825e39fc5b08f41024a2c540d58f2b173104be73f800b0ba606bc0ce8be7180a2d342258c0908ba29fa091c1231cfe002c5b08f411e721c8c7598183009a3a1409780971ece174c0d68ba31cd904be73f800b1e72) (ReplayFast.packedGroup 6 0x2dba62cc71f0d7d311e036826301590f2603783c8986f0fbc619468d85961a340984c19818e02b25cbc40d0bae176426d80930ba6175462c8b9705fe12ec7a74bf5938219525cac04d172904960c7809300c600341aa813105960492095cf050699024e09585d30ba2002c04984b69773025c32086450e3a1c3431686b5172b015c00283829723174c2e88c0d1bee2e1a5c7c121030a3bac15c8b869717031c5bc4b898ba617446fb8e9318190f362e9822780de0f32049c093025610242008227181a2c4400585d101561754049812b0802089c6068321065e2fe2113c093025610242aa834c812704ac2e985d1044e02e405e8093185a37dc5c54b05880230b2049c12b044e02e405880bd160a01a405d8b75015e002c0498b7984ca02b2049c12b080a024a582c5d30ba22c746fb8b0496eb174c2e88b7f1bee2f724e9c5d30ba2228c6fb8b7b0f3a2c12451cb1d0f3a2efa049c227017a02c405d8093025601342e885d50802274c61f8bdd163a0d543ce8bbf0596276458c871f0d66228c29c83849147175402988a2963319cc35f8b18844f174c09585d100163a64113499f80de174c1e68357079209944e180ad018e3822113c12b0016174c2e8822707d212da452c325133d089e452825d031e018c02680970c861c7c33986bf044e2c646144b3b84ca3c0a113c12b0016174c2e884b7114a0974031818f009a025c321871f0ce61afc58c86450e1a1ad4165812b015610041138c3e964f027c05582869633018c58c4b21881209cc2a649d38802102462748a58256274c4524b1580de174c20283cd06ae174400584b307920bcc09085db0bb2175c5dd8bb907f60fb41c98bc7177e3a0c73b8df7083e2c240be826916f60d1c0a78bb3064a20924e9c5d30ba2002c74c48a58256089476e88a504c2063c0958063009a025c32286470e1a1bf435a86990e462ef45dd89ab8e46274c20089ab172a2efa4e9c00b1da526ae132872304c2027c2008bbf0caa14e477e48a58256089417f43a38802131c25942ff8e462f1a115c3f307da2ef461b8c3e844b174c2e8800b081212da095c12b044a08ac45283a3045b0bfc031818f059608b217fc0b1017a2de2116cc5904be30cc1fd804d012e190438e8639045a2f8c2ad8c491d060bfa116cc5918660fec12f804d012e191438686b50c861c7c339800b04ca270c62489ab138a140410981e1045926ae12f8f62914b0894115806f15762f0a115c225045602e405d8b9117c609946fe8bfe8f3b098c726422b844a310411583a396d2304a115c12b044a31641fb8063009a063c13080970c861c7c339872304562f0a17fcb5d16410896095800b0f3a089417f83a3017202c405e8b1504e22dd458843a3844a04ac3ce82ff069a097c766819100c6013404b86410e3a18e41d18b11179e156c5ae8b14874704ac112879d05fe0d3400582651386155460682a917f10bfe0c8806305960e8c1328b3b0746099417f43a384ba01bc00583a3015e02e405d80b1017a02b459383ff0bda2f746168b8f114a274c35a870d0d2e0c0a452c0bd0162002c03780af015a0ffc58e80b9171e174c2e885d50a02084c452802500a60f2c4d583d5076204545fc49d3815e3b3402685d10baa22940298389091e0a240ed89d2874709745c482ff85fe17b46ff42ff9d9a097402680970c8e1bf434c86410e3a1b1431c85d10baa30ec5f58bf507460bfc13d88a497eb2d745934b899d9a013404b86470dfa1a647af800b13863b3402680970c8e1bf434c86410e3a1b1461d8c4f07460c0a5bac9c31d262e3a4e1c06f07fe033c05643a3872e124420b42258256002c2e885d5044a1c8c5dd8bb704e20c8458882b906463a4c5a18b7b01b2112c5b1812713850d367368c18844b1e74037812b1d9a0644031804d0ba608940558255079a0d341ab872304ca2eec5dc8bb3171200c405d83a316e7025c320871d0c7201da59dc0bb017a18647418bdc844b1e74037812b1d9a0644031804d0ba62dcc3918bbb1676025c11283c507fe2ee45ba83cc844b1c8c59d806f0ba62efc5ec809f04492f663918bbf1d9a018c0c8804d1676025c32386fd0d322f1c2f68efd172b156c5d94b7380de002c05780bb016202f41d180ad07fe2f747268b1c96bb00ac03b479d88ba1e74758845d16ba2ef43ce82550256311c766819100c6013416585ed04ca2f6405d8f6096bb1e740518aba8f3b3a14095845d188e3b340c88063001601343918bbd04be2fd43ce8c0916ba025c322870d0ca62e525aec0b901762dcc5c6479d977a17442ea82cb0bda1e7405680cf16b92fd6095845d188e1c8c5de825f1d9a0644031804d013e39fc04b80b901762e345ec828906762fd273fc12b08ba1c8c5de8191009a191438686531d5a191c37e86991cfd3a2e04f82889d0b04ac22e8ecd0322018c0268c3f017a3a1412a80970c8e1bf434c8e8b177a3a5c758c27118113a5e22e8e7f9cfe311a745cc3f188e098c74b4e8588ba30fc05e812b188e3b340c88063001601347428723177a097c04b86450e1a194c7458ead972a3022745cc3f188e17442ea82cb0bda1e740568e8b01963a5e2ad8bd89d1730fc2ec85d10bae175426d8b8d0976274a742c12b081539fe0c88f4a825704ac5d6c2731ced2e661398f02825709cc74b812a961b02ec1f98e7a8257)) (q (ReplayFast.packedGroup 6 0x1c7c339865b0ba209cc24f8125181a100c2a885010a16301c73d8c16893f09cc39185d1177e100c2a885010a162eec73d8bc48747024c5d3422d812e190c38f86730cb6024c79a4225831e06145c88bec825706f41128b11044a0bcc08081bd17ba14dc201812a844b06f45ea81bd179e063c031804d044a2fac13080970c861c7c35f810117ba024c00585d30ba21c8c5d9868d045a0e8c5f04225837a04045ee84031731040608083ed07e230dc1128c3a8203040424f82a917e5127e08080930ba617543918e84824b0b2c3224101837a127c58881010016174c2e886e7093e1c8c04981bd0249127e5cc8101837a024c39181011622127c340818f0ca51a0604981bd0e4604045888125893e2d3c031804d012e190c38f865b0ce6049432282cb0ca7156c1a646458126018c798449f8ba6175459889ca824b2ecc2ad8bc6820310240808bed05723ada080c40708121c8c0558397037a024c02685d3024a0aa415c849f0202095c3c78a7e82030e5c031804d012e191438686b50ca604045ff86811da11e3e5f1844b168d127e5e18bbd16860d54754844b0cb21ae41c14125880e02ac0de8063009a174424f84070e4602ac0de8063009a17445db8bb304b20492346cbcf139e2faa340c063009a025c322870d0d6a17445fa449f9e7604960928096837b024c00585d30e4609940de83e9093e1e3c7818ecd0d1a0d341fb87d70d011a36766809318621a323c7c49f07d209941f983f90d02270c59d8edc8d03174c2e88c49187e267c259449f87d2174c2e883ed07d630dc259899f185106f60de849f031e2e3c7498b8917d9127e0de82650e46024c031800b009a174c2e885d5093e1e3c749832106460ae44d58f031cda2c2412f80970c8a1c3432987d70d012c260058bbf16f62d0c06780d9015a2d8c034814f161126ae031804d177626ac12f80970c8a1c343298b4c8d0301343408b568f1f127c0de82650e46024c0058b051e062d445b0878f0fb92d4660680cf1c9a02b23c7c5d30baa0b2c4e7878f17191f762e985d1178e2edc5df85ed019e1f740564b05960a2eec4d58c070d1a273e2e985d10baa0b2c2f689ce935730ec30dc4031859127e049800b0ba6174424f861b167639b45a989ab096e2da230dc49f057206f4391809300c6013430d8e6d16a626ac5b48401080a2efc61f825f16a12d4e24f800b04ca0ae40de87230126018c0268b571686270c12f8b5316a3025c1de8c590c8526ae2e98eba8c37174c2018b491d762d5a24fc1bd04ca1c8c04980630016013424f8f03169e025c321871f0d7e26ac5a88265037a127c78180930016174c2e885d50c360b2c4e7878f0bda2e3605680cf189d127e0de872300c6013424f8b49169e025c5c68c0d0802304a5c6c6430e3e1afc0de8b490e46024c031822d080210141de8c3e969310242018c48893f06f413287230126018c005804d093e2d3c04b86430e3e1afc5a489ab981a270c4d54b498126174c2ea8ba30c37024c2e985d10c360bfa24fc5d30baa100c6068ba3177d06f600585d30ba206f424f818f171e3a4c373c4b717d9127e24f85d104ca0ae415482f3037a1c8c5a48e76893f06f4373849f180e2d8639180930016174c2e884b70d1b174c2ea8ba31785127e031804d0dce2d8404b868d093e301a373c1bd0e46024c031800b009a174c2e886e716762d3c04b86430e3e1afc5a88c13077a12cc4cf8c0896a3190c38f86bf0e46002c2e985d1096e08b60498063178608b41de8c408dcf06f413287230126018c02685d30d1a2d3c04b86430e3e1afc24f83bd181201bc601449f837a099439180930242002c2e985d10baa127c06580ad0f1e1f742f68ea4893f191c37e86e7091a1c8c04985d30ba217545cb85ed139e127c16584bb16f51a3659d81bd8d1a0aa40de8bf2969b1a045a84b4980c601345da825f012e191438686530d022d220dec68d0016174413285d505720c8419182f31d262e3c154809300c601342e98b4d1cda2f645b484051842097c04b86410c861c7438f86670d7e12b425c83bd037a2e32080c383001a0d540808b5298430aa46104bd981263afc2e98a7e969b1a34154840917fe1a342e88409081a3a4c2eb85d909b6024c2e989c195422a642498a7e8d33174c2e885d5139e271c24989be8d1b1a3460387230d1a024c2e985d51cfd1a36346818f031a3d4c5a6468d8e4627045a7809300c6013404b868d0c861c7c35f8699182610144d5c3bd18111a6639189c1169e018c02680970c861c7c339865b0d1a024c79a87231786101432386fd0d32191438686b50e460bfc4d58bbc8d1b2704049868d1ea6174c613468d80c6013404b86430e3e196c320871d0c5a0e5c04f80930d1a10341328bd893831c8c04985d30baa10245f689c11d0b301c73fcba317752fb60c7819118252706031804d1382025c73f8e8504ba2fb2742c7231cfe2ed24e0c407138139fe2038409013e09943918063009a39fc4e080971bf62e1c12e8b7a9cff1034391809300c601342ec85d7035e136c4e080971cfe12ec609825d178539fe2e98a98938309942e881259382191438686b50c861c7c32d8655138a049460447d7819e1f5c0564e778a9a0d325c1c00b0ba2099c2ea8321065e3a4c5c14e4d8ba61f5a618c5d307d2174400584b3185a131c6184b6f829e) (ReplayFast.packedGroup 6 0x197a326c70d0c991af638e8f588c271c7430946a98e3a1af2353c6a90d4d1a4e35486928d131aa434446658d521992374c6f50de51b7637a86dc8da71bd436946638dea198a364c7050df51aee38286ba8ae31c942b8469d8d3a1baa356c69d0d91139637484e48cdb1bf433646178e3e185a337c71f0d59187e38f866e8ae31c242b844e58df21392008c61f0021185e30b80108c27184c008412d8172013409648a38596063c12e82fc8fbb03640278ea081af061406b47d780da38ea3cec06d1c6d1e4e2c98e308f1f164c70745cf8b26173a378c0cd1c090236034808c89f7165427d43c780de0f1a1e5c06f079508f6036823c846b01b411a423780da08da373c06d1bd508ee036823a8c07174430145ff8ba217fa16ec5d505b917f62e885fc8c03174430045c78b26171a23cc5d308f111ee2e9847a88fb174c23e44778ba611da045c06901150226034808889f3165427c44ff8b2a13fa27ec59509f917262c985c88b9b164c2e645cb8b26172a171c5d505c50b7e2ea82de85b7175416d46cd80d637720a1c06b028505060358140828f01ac0a3447f8ba611fa329c06d0ca51b0e0058afa8d7f002c57946b580162bc234dc00b15d91a660058ae68c8f002c571464380162b3a31dc00b1595188e0058ac6881f002c57b41798c0e17a2096c6cd00a9035e03180d7029a04b20bbc1790bce05da1a4c259017e0c9413e43418992057e0cf84b482bb3b2c097c6e90d3504ae1a485e10681025e34e86c280e7186400785d504ce17441978b290641003e007812f001604ac5748adf00ce0664747815d0296057c705800b0ba6174456b8acb1dee2b1c5648259009e064c01980730c761c7c3218623012e2bb41fa8df715e504ae0058adf00162ba400787230256175c2ed8347025e019c705800b15ae3bb45658acf009e064c192840f1592035432381a515e60fd476246478016382c565804f00ce174c2e88e8f029606e433686fd0c8e025c1f483f5096e2bca207c5db02ca093c78a40fb81aa03ea007c12f1c1616242be800f081e0afa007c49f025e382c2c4857d001e0afa33ec2510293031c144400f84ca04bc0058ae902922bec00780cf0ce70b0414443eb80d606941d1400f80161c8c56983f704ba382c565804f159e062403382ff012e190c38f86730d7e08a400783ba8293002c567818900ce0994391806b0ba617442ea81010d320fac2808551042602a401081488ca71754378461980162b6a097c675093e1b9c16586b50c321c8c0058653025e2b6a329c00b15ae174c2e88afb0cfa194a097c00b15ce09cc2e985d5055e3c2c56584b1025e2bca373c72305051ad630c80cb04ca0a24005833b15b51a6613285d10a16152230cc00b0c322b7a346c1e70411191608180e88c3b026c04f84b68c3318642eb85db068e1c8c005864515ad18660058adf00162ba430e86190e463acc0c78723169e002c2ea8afb15a60fdc165879316321c7c32186b3012e0bfc57383f706aa17543c985d113b2002c2e98539070a0e346fc84c715e1187630c82651e150fae0058ad305fe2bb45738af704ba0fac0288355072a3b6a30cc00b15be002c574861d0e4604040058ad305961862340c06d1bd919f66fb865b801619f2329c00b15a612c44e78af2847301b42ed85d51d3a08e2322c00b0baa2b4c56782cb114919060058ad68c73191c04b462387d63bca30ec00b0bb6176457d84b115e62b3c4e78ad30f3a05f45b78ac68c37114c26f46198bae176426d800b0ba617542588af315da2b3c25d89c6893f002c56f43a3819e0d3620080ac85ff002c56780c115d90a0e0058ad2845b07341a5422b809a025c026861c844b0c940dc414590fa21ec17b888e82573cec7a88bb28017002c0a241098d6218b2080c4031675024e02680670c461952005c00b020202bc05d80bd0126042430c8bdd00d22c4413a8eaa8213024c08080b91705024e0498101021202f460380b917222a0c5c3810b182104261d18108824b1aa4353832a8213040405d81090c322ecc0348aba8213002c0498101016202f408480b913a61c8c1328b7b17861f74582828302162f02084c101017604942018b3b17aa04942018b3b020202ec00580bd02562f3c1658108837b3a7c3594109820202ec05c8b7f017a2dd404985d30baa2f2c084878f137d049608080bd016202ec05780930016174c2ea8bdd181a2c744518269059601a405684091692227c08080930bb2174c2eb85d500a6268c34c845309a904060de8101045a2c42080c0930ba617541128ba3024a08b47668101069a08ac609422d824a09cc2e88f00844b049408082251d9a0bfc1fd8c31186508ae1fd8c30844b04941128bb717760fe41158b15178508961f48c0482572f745d9826f167904960de8125162217440928275020204ac1128257159a018c15c8b9916ae186c5a480d9031a3af2112c101024a2cb43918bbe824b024c0928be702020894031804d025606f43918f51012e190c38f86bf0c821c7431c8093045a30341de8c091d062d74589422d824a04041128063009a04ac0de87231ea208b2092c723176a2eec24f81250126002c39185d30ba20abc25b8282893f1c8c0808bbf044a018c026812b037a3d4404b86430e3e1afc04983ff077a2ef2092c101044a018c026812b037a1c8c7a880970c86)))) (q (q (ReplayFast.packedGroup 6 0x37367548f188c3f371c1d08dcc83ff18bc30f81fe9e8f1adc76c8e1b1d6a001c07e4c99872232627a2c4e709f53d0e29a85331e83139c27e470d80c61c3279fce6105453cf61c98d849e7716642f74f39810e0f9a79bc2f71cc53cd63888e6105393ab675685b89e633ca464347938b4a1e4a77ec2e91df93cb6018805706ca19bc3174f2b886a3972794c397073a360275bc5a905863ada78ac27b06552c4e1a78b129e171c7c2f94f058a7217ba38fc71f0e593c0e1938f018d4e1cba5f3c2ef17cd3bf6242813b02f53be624285e89def3a1478c46ed897a1b5c3764e778bca39da5cac6330d6e0e5c5ca42fd83120bf2779c23d046e3bbe14889c585ce0b72363c417138a1b1a360c6af0d813bb62d685fe9dd70ba46f7413188ba04c2771c35f0b213b8604c8357008e009a76ec04706f53b5e02284fc83a7074c2dc4ed585de05f458a80db1cdd3b260e18ec897d70b945f54ed38426007405641578dbe055a768c5d505ca17a2766c5ab0bf93a462cd85b29c3f183c70f45678ace15a47484ec98912136a73dc5ad061a39ea763c19d182d3ace2738eb2978313ec27c804917813afe1778087049d3af61b3836f004d3aee2d38eb78c1a1722759c52709f13ac6037806b090a11ea718c0a5013201bc0348e3099cb076c1a54ce389160f8a0a7cce519c6053c65e4e9d89023a72756c7111cc23c62754c6890e3616da752c069002601b400e820904a13a5e176806900d63a5a750c7111cc23c3274ec06f00d6128c23d4e998a3e16ca74bc48903aa05f2749c43708893a462228e8f853e3a1634486d49cff00ac02a4e7b8c12180273bcb2904a139b61278e4d814602641444b3d87e62cf271dc013003a082271bc4e5002138c621783e29c5712442304e298056015c34186f29c2b07341a24e0f80d201ac24481cf02f9383631484449c0f01a40358107021605da702c0a301320a1a700c5e7069537e613581ef042537de79b8ded9d0e3bd26f5c2650e0507d60fa81f70b2137762f085dd0bae0a5c2c881f71c49313e2cf85f09893032c620c19d015930fe065819f015930ee1318286846b098c11f81e9046930de1948c338d421a8c7308f1f1bb524d649a870e986301245674c2d982e02b40358e249853189c38b468580561a12586cb0d07052d6e5ad8460984f03340628cc698430fb41cb8b3b0711305e036826d0159304e1e28cc49823035406c8cb2981b03947374c09809213dc1044c078092009a602c6070bf9300e2768bff8b5e16425fac28105d601fc1274bf384ae078c114428b830e3b1c07f4285851602741424bed9c7e1a8a5f5c30505220b6a5f3c48b010e06024c7c98f0a3e22525f1cbe306952d4e1798b5297c72b2c26f4bd5886a2f525f0cf0f17bb12fc5ecc6e90e592f567878445179f1b3c3944bcb8c1a17a25e3c4090a9d2f16064842c86fb0b1c2e5437386e600641be4bc380860f545e0c35706e92efe24884be88cf12542334bbd886a2eee78d8442976f0bdc1684bb5827605fa5d9c58b09f613e4024835906e91a3e3478e3f1e312e3e5c78444974f07541a24ba385e60b725cccf1b09262e5e37784bc972313ac01344638922118a5c7c6d30e3216da5c6c06300ce2d3c21b8e510dc52e262cc85b6970f09b41904b8389062dfe2ca85e896f713ac274802696eb111422180eb06c606041f381af081a130a5b9c2e70bd1074e79783288387074c0e180ac96df03bc0ac4b6d85e60ca25b4cef10cb90b4e14782d296c307a411b4b5d80c601840da815696af19c45a886e296a706bc1a24b519e3e16da5a7c43708c90fde03383f70d792d3600a82049693010c0454b478792089c1ab8e08968701141044b3d86aa0e641c28b3b821201621a6c19f019a0d32598c04f08960fd470e80fc85fb096419282fc965316541044b1d806202ec10d839f00b12c6612c832516d92c562448180962700c41c98385161b042402b4b09834203840a04b0588e21b3257dc09f013a153226ec45309af13742ef84d695ef0c940c4812c816f02dc01b807695e7050474680e708ed2bc614380ab08552bb6017805895d3116c2574ae7880212d219fc99f06e90ce619f83390bd12b8e21b845e95bf033c1444adb87de1af24d1c1a701591bae02289a30dd50cde19b85e895af0bbc0bf4ad386420ba41488e249597099c0d583a28cd306ac56541bb837601d47748668959f267c1bc4ac988122b2215dc2bb056a1642565c2751c292b262fd89d2859b0a3c1664ac7804a082255dc2490bd12a0e22580fc93b31af474849d384ea153a4e7ce2b0409271e2fd84b6938b18c402c49c3869e0e124d5c6c5082d268e01080f6933f0d6c1ac8590914b0154392ce870fb91c863028e068e3f1ba425e4679816a00d433c471d8032383233cc0610cf11c560308b728e1b02cc7714709808e3832382c0671619024e1f98092877b019c1de43f587ea3b52342c0610d091bf62ea8e288df7032c70040fb830e03ea37cc1871df11bd61f689c48de701845ae44b1801612c2375c04504090166026805880ab013402a405b809a016a02bc04d00ad0176026805c80ef018403b422980ca08a2098c06302610e1e0288386870b01441c243bb80ce0eea1c1c05107050e2e028838a871301441c440fd809e03f207fc04f01fd01d603080748db71c5436d465f8e42) (q (ReplayFast.packedGroup 6 0x39d4299504785d2122c81a8f9504660dc41b490390b5a410a2fbc2e9052e40e416d85f720854116035903ca0870084220902aa0830a5c16d4f959ffe18448134f5780d6007480842339f2a3d5c813848b05d23f8c82080690106160c2fb823305b541062458fe3208201a4041902b20713e567ab90270c22122c7f1806901062fac119cf95046640e2820c2e90b16163c22084fd026e1bf27abc025003213a47ab4b978ce2123c5cb4987880a101c7fd497da082261c247897ca083124c2488974a07f14744b0503d85ba0b7c0368296a07701ac03682dea0730ba414b9037804e04dc8084297852e0a64013503580d601a40bf4e4185be0b7403685831c8140ce18383449fc73f8c1f2503184c608da720c609060e390416f8ddd84de17fa2fac13b204e0f0c2fa8ddd004d1f5e16d87d70b2140be30483070c0140b61ab83c6a05716542ea829709d61642814c5250b991c7e249871f1e7507460e88346a04f165477550258242119280cc29105d240627dccfb90541408e09d902185220c5c16e501f85220c5c16d501d8a520b1422b878ea037249c7f9880ea02f21d480b8f04a033152416d4e758b5639d280bc49310b10f2e1ab83caa02b1b6c3714ffb8c0a3fea809cf0f14fd3f7e2488fdea023389416e826d046d398e148831305b52e8e73181211745403e2c985d5052216a42c84f959f2a08da806c43b1241189631285b2a01738cc2da500985220b8a7fec2771ff9399e2458e669f2b13ac7ca4eeb8baa3baa803c04906f140162b985770a25400e66190018896332a747ce8f08913ffe2a48bea9efb124c2f74cab886a3ee25b6c1af16d92e4627f84fb06e22e4236ec6e90dba1b4c2d08435092632aa763c2e909060f0409d8f7d08f2162c2c786fd05ba13f41ea817d1d8e01f40e5817c9ffb06bc1954ffb8b4a17f27fcce2f12f53df624282e91ef93b8e1ae8ee29fef0b945e54ff585ca0a4418282dc9fe703bc7ddc5671f753cfe07785671e7d3fc61ff83c69fdf0c5c7a4c5ad0c01111e7a484469ca7124c7294fed8baa0a446014feb862a0b6a5c6c0ef17193fa61ae80e71c32089a5b9c5d516e53f9e1ff842e9f87027404f8fc29e7f3cfc2db4fe58bde155425e4fe3844e0ffc1f34fe18046089a7efc49314f92d462cc8b509fbb0bac5e54fdb8c0a3dfa7a1cf4309fd3f66131823c9faf0084011823d0156089a7eac0a701523f0a7e9c26d03460c825cbc6e1172d0b4e09082d29fa30dac5b34fcf884202b27e6c5930c1617a27e5c27706551c4e38985b69f9306fc0564fc5862e3f125bac48b0e221c6478d86e916e93f1e3038ecc9f8b16b430141f783ee07a427d4fc3847a00941134fc18a3a16ca7dfc36b1d653ef615f81a1834203840a14fbb8b6e3da63888e611e363da27dcce8508893ede6ec8e479c8e397a7dac0cd085d3cd679a85b89f5b14942738fac9f6714946144fb18b8a31a2782c59f1e093ebe18a82be9f5b169c2894fab8a7229d27d4c4910926296279fcf3f0e2132ae221844d071e12f230fc61f19553e9e21b8b4f1c8e110a7d1cfa3155d3e965f6832a9f47124454f4fa19e5e16ca5c7c435171d3e7e00c82089f3b15cc2f44f9b83320d1a7ccc28104a52f2e2c98bca886310c42dc4f97898615841954f9583d213f25f0c49305ee06d45f04f9381de397a7c8c6d30e3216d27aec0ef036a3d7472f4b8f81de2e3a7c7c36b09f92e3e2ce8b8e9f1b10841b6c36d07cd3e2e1b8820309f9313e29c8c4e9f130dc41f3428b809e0a2a7c3c5170a721e727c2c26305113e0e0f7826b04793dfe2d286009ed311147a4c56f053d3b56249879c8d8f02f436341bb89123b52059c0b303752e5605e8b94984302f46104b31832a2cc279cc25d1e91024e05e8092993310347b44077806a01da0c8c399193104c60c881309893099c62444678876119a1dec3f307790fd602883f480eb12147bf4033806601d25b3c48b1e7103ee02780fa8de702c4379472380c601943918b669f03174c2ea814700463a3405482270346003a7b9c6091ee53d962848f648b8f18142e34b05834a2c12724c6051c911b9e13586e69eff04ec23d4f7d827611e42c78e249ef7018c03282d29ef3102413780ac82b3056407787bc9eef2d3c3de46298c52377a7bac0eb05453dce1868eec9ee3008400a820897732ee4000800916193dbe74380569edb181c3004f6b808a03da560c5a30b3a16845604f69872e36e2713ca350a7228c26e9c5af09ce144a45ac5170a3e22d230fc61f1c4d32ae655861f9ba6187a517cf69145e147c4594f698a42147446f4e758b22267c277c4ef004d1e762cc8e750bdd15260f7879c8a8f151c05585489ecf0734176860906893d962bf85770b0a162c0f98f6384ca084a7b0c04301113d7e24581809ea300cc0598f509ebb3c6c37784c29bc717bc6f185b69eb718942dc4f598b8a11627abc20509f93d562ca8e1e9ea711042c84f4f8656130c37486a4950706545414dbd832a3bd26dccdb9073a0e7c6e44db99b720e846de416f82de17a260dc39f183513362668f4e80eb054c05980749ea3054c0dd4f4f899e17a264cc39519313d3670d80fe9e970cdc56f4c2989ce13e234ecc290ac9127624e869d0cb10cf63538326866f0cf419b4dd3872e0e646e94935926a16d22e3c5a50b8d3aa609d829105b9) (ReplayFast.packedGroup 6 0xd461a883bb0d820d92669c3cd06ae003a0a8d0e502a2334a874cee900ed439e06d80df08f143960a98cd2a1c70624060864a9a13151c2a584090c0109be137823c99ab135406684d899a733540a68cd282a305446844ab5a1c62ad446f50e38a3e145c46d4ab58a362ad286cc02f21b1438610d805ca1bf00bc02b4b4384260ac40f941ed83da2d0a86ec45b028519ee33d827ca1b70ffc21550d9842a015286bcf810ce943561aa83f3070900ae0158056a1a70ffc8164cd180ca018c66850d1907e20e42488836a19f182c26f50cd89ce149427d4f03989e09ec7814f659eca37ac27e50cb8902128c23c4f918b52172273ac4351f2211121afc58b08f211f41af8e74a1930714863c30b02551cae364872aa18b0b040e6812aa187012483e4bc587a62f12855d0ab171105c60cc814082df05c40b74123809a048a19ac3f306aa0e0a196c335065a17a285cd0b90d41430622b8720995732ac78c50bf817601626e6c59d1b993dbe05c80fb005a3dba85ecf011b6d42ee17482dca1732d9485b4671824e19c285bc28f059d42d621a844c9b830e4c6e04571851e15c2706ce0d0b6542ae5de87109e5b0d3c796506184de07d47794f39831e3ce2819c6092065416e043906080ef02d403b4f7f8c0a3dfa7a3c48520b53a262ea8e889e2716a430582c521553b161308f12972b013c7624b1983122c62586c04f1e8d1be65ca83971c361be4006800316193e967d28f18a1670a0413f80aca147181c24090a2a163011c19f4e41860e0d1c1408e409eff16942fe82751efd42be2d585450bfd42b60778f18a15711542e54eab819a3aaa854c5ff04de377416f80e50285429e1e08476a14b0d0c61fc269187d0c46188830f0159428e25184daa0670b948194bed97da36da850c1b5097d427e129825104fe08f27ccc07b1f314276021804702ed426e034806f07c94266035806f08f941162c0858301d12b4e174806b00da02840518ad32089425e27f84fb09d20dd24a7c2f7129d42560518026a12716342bf82bea12314442c8508f85da075458a508d83560c82845c4eb040213ea0fbc1f7047942260cc8e6ea10f04e4079817ea10302a41e4800e9583009c09b903c8c8b04dc0798644951b2b045464933926619024d9c28f210125c64b88f0d13654216035806d1c49370e6e18db2a0fb01bc83e508383560b72840c2f7059d37163208933001d370e6e185ed1b89416e09c905a973f17a45cf817ca04712d423d41eb8b1a07ac811507f834639ba5a6c02116993bfe0be818100d63a2406d8eff008e003c83ec357004d41ee06a80fca0f309b411e4e89804a00842e98e6f1d1202a41e6c3cd001d393e727829ca0ef09c41094db785ee0ca26b9c3c307bd34de69b8db7064a35ca70cc4851c3141d66bf905f9b4e17b46d54e19887e04e470c8e7508f93866242905f08f20f1c09c8e18a0e704d423c41ad820a06b2838c5af20d21642837c3950742321a836c459023d41a61499068a0d7040c08c5069852a009a214c40108513ea613982129bcb16646f24de38b32378a52dcfa914b5419e09c847c96d70bdc2f98b6b05a1298e0438ce294b7296c24a8a62977301445dc506589123f3206ec0dd01be16427e4c1cb1f91418e0ce8320a0c3122c1f2505f890a11da750cea10b69417617b8c4e8377070c056807b0375416e21f8478951b166c5464f57887a0f1a5a3c2690bfd0efe1f18b47077e385a78ecd6b1b3e156c6d54e3d89aa137c25281c296b7168478e85ee80eb0ba409d82dd06260c5403a44a18b42125421d8b5b0bdd0df6305845506f901d61748f57046604ec71e80ad0782128403a505985d20c6c09982dc8c37107c30d500d886e40326eec3191bba0b6a82bc423083602b2277c4ed09dd415621b8ba3892a2e8a78ecf1d089d414e2b78460a0a310dc5d1c7110e1e1b846f08ba308c12d467878b510e51413e09d8ff483a30744056501588764054230504d85e6412e2d0843b092a2d6c2f94f5f81063d7a824c12102f52f765ee85f2846708cc4a14bed97da0a7a823c6051c9210247bf5015a02a113a821c4071dc6089a7e7c4191f9d40e60758448a063123c25f502389f2012410247d78baa1f5a2e3c4570b8d406617490228b8f14ac2e34de59bca16da5abc59d16ad404620484ae9f1316ac2ff4ddb880a0f225cccb991c5d173e22b82c70b9d22162498f0484673ffc11947078dd21c1a119cf8904650a6613d8884846708cc6ed813b05d20a4414c4ebd9d7a13e27cac2c50b99376e1198ddb128138ae15482da9bb7247c1748291053204842fa8f57124e253449d8e2b0dc6376c36784f906c63bea119c91f04660a1481385bf0b82244c446827b1ad53e2618b9018921b00948214887921a09ec4434ed7858a1722763c09f096939061838e409ceb10141e346ab83d240c2309c6130d560d92719ce330b6d1bf600b802506e90a6614c86fd09f52ffe2ca84e717fd08ce119891e9c5710dc7154ddb89d613a481c45f988861b5436986890e32376a2fbc48b01063e222fac48b0032020c1b88fe28533163427590108467409c24582e9046604ec2fb8f950bf20b7416f858f0b1a0a64036847d0bea020c1b88ed702fd384e1e083de8bef3b1c03a4233a04e122c2ca85d504660da41b583711f2a411c7098e31052e40e42fb802103ee))) (q (q (ReplayFast.packedGroup 6 0x56e280826505120a1c175911c81ff09a42a540fd817a317206cc3ad199102460fa823c80bb02ec62e405b81764362004d1291962317402e8cb5033a32fc0cf8ccb033232cc004809100b6333c3ee83fd04c2195c06c812f01763022048ccb5033a32fc0cc8cb3001202a405380a103e2079c0f78cb905c60b2c7e481c50fe6226c0ad86630d4a21ec7e5824c80bb317400480b90122333c02d81e7196e00bc02a862d1d5e03f402e8bb881fb060c0d18669182203f2048cc5d0172060c60980ff0002000c0178b95196e096c12f8091197608d465c40ff801202e40c180ff00aa001c6f640ff809a00240c180b9114a39f46598261034632fa004c183014e317400487031bf232dc6fb8cb9042a44a4667806504be32ec6588cbd07160aa456f8b0d198e32d47a680bd033230445ca4009a27e0e1c666850b199e330c1fd8c5d0012332c0d5819f01fd0e2e62e8cbd042a32ec19d832f01ff2c3465a40099986112c6678501030603fc32c86b907120e2c0298009001a2e546fdc26122b90e1e62e809b014e086c65e8cbb055e0aa4658805d1bf632d202dc0a70426142c6618ccd020a32c402d844b199606ac0cf805d1969016e0538105196233341098501030603fc32c8e1b0d7218cc62e839900b600141c34df7996e08645dccbb91999304e1fd8cc298133b1465d438988960e22580c3ad16012c3602e8ccd18ba02e465f8bb9199e2c346614bb98152029c285854a961b060c13083fb161a112c66581a5196630440318b94961b2c341458065034f002465c838b0a0237e2048c05d199a317405c80a703ce1c0c66185010a16333c1fd8b131812330202ecc5d017232fc0c180a115fe2bf40488ccf1772017410c8cb7197a079c6f582b1054e14042878cc30b220e640d38ccb034a32cc60887dd1bee196470d8cc10d7218cc6038057087e001437a8385198e0fcc609405d98ba02e40c1805d196e00bc4528055196618b40d28eaf199603fc2258cc280bb317405c8cbf19860e640d3805d199618b40d28eaf0fba32ca5dcc091199e317465f81830152029c65d825902ba17ac2a640918122455237cd0d9196d024662e80b9012232cc0d28ccb197e1be410c8cb7034e330a37cccbf199602e40c18ecb025e3b120aec0b9064a086c0ae8300834f02e40c1809b014e0e6422583f91772096412e8cbb197208fc14340918122317466183fb01b3036403181830455024662e809104be098412d8cb9197e32ec0d381a3196232cc11a8cb7005e08644524235862a08d2334c1ef1972079c65b801d0cd245448008cc28cd307bc65c81e7196e0074661844b1996332420486690bf606ac37c8341228603428afc7e722b645768968cbea2b709641308cbb199e4566067840316f119ce3398cbca2af0adc2c8899f01c611028aac5591975454e19286bd0cce192409782af05fa228c65882c919662e5489380d32291437e0c390de95932b24658515198ba078c661850b199a02bc0178399043207fc02c50df99620624564c2b9197d1be60678cc71e9a330c0658cb518ba061c032804d019e331c05783970df2112c86f8ccb0c5a18c435e914504be32fc5648cce9e9b0fb466146b79e9a1ada8a7c397198e45362638cc8a2970b248a4c14b0281451e0c482590d794516032825d1d69450e20185fb098e12d2603c99f180d450657f8afd21b2015465b802903ce00c4013899f198144fe8988cbca27b156c65d513b984e31748998215005e44d2800c669200144e62ad8ccea26f158c65d5135817a0162899c39718b944c61578cb0a25f041415f512d855232f2869c3cf21a544ae6fc8cb8a25332f40868cc89b7f1a3c85b4ca585de01ec0c04c9b994a326c1cb8dbe994b0e3c1c98ca4829f05440a75127817206e288dc2e7223541ce2429072a24b122c1ef51238b2a1a32890c0d51729442e032910a9c5302c4714403f807e03da876c0430b2a43b288fc04701ed43b61ab90eca23b37e46f58250a2370b840d182daa233071c26c44b38966408c0564ed78b523b5a64ec397071e327288bc455095944565e08372a227005c01283789ccb06d473251118a9a374a3f3c7e70a3e1d5a16fc06f00da01ac16f82e30bce163c23e510f891205e2886c48d1cf5408e05280a100de01ac811510b84ba2e52884c5830b1a144a5f6c28f17d9441e28a83991b71441621d84608fcf1f9c051801d0425440e718836b213544061489084a1ff01b4035829105c11f9e3f385151ba61fb405280a30a9a145487ec2c50f25410605280a1096906f6036806b05ce0b7a098c3f5037a04c2415c82f189e20aa0e8c2ef03a105e62e88178a07b0b9c81e8231208140f6013813f2079022e12880c7011543ee16c85908de72bd487d8c4a8d071a0c37950fb872e30d287cc10b057d43de2398e10a1eb02f405d8bda958f01245638378a1e716542c9853483a342cc0e850db87a6032486d50f183aa1362877c18b1ea143b61ea837aa14b076426f50478bc615e40529099095d40ce18390471fb63924172860920651f5e16c8b050fad40ce8529032a1d70acc2c84c3f881230fa841c1a5210531960268c649b8b176c1258dc498cb013c0288c648cf30c9412c8678a1cb009400e801705d2410233dd0d9042a19ea565cffb1596392271ac59d091e38d2360c4810912050a1ddc5e7049d) (ReplayFast.packedGroup 6 0x1acc62c823500063334004830316f22fac667806b04be0ef4659809302521e5a12ac235001201bc5bc4235815619ca0ccc2d718b904b657f8afd066e32f207ec2eb04a1000e62e87e70006140415e812d1bd6095465b802f1986140c1cc8ccf00b2101c204862d198a332c3588335197a112c89840038fce3174027800915fe2bf40018219196e32f45bc81e705620fa41538235180e33045898cc280070bf400187e70a2a00245bc83e91986442407e8cc707fe10048af8cc5199631740338399071608d430a40fd98ba0e643f3804f15fe2bf407e8199196e079c2d78c071982069c01886b90c6e44d217ec7e718ba04b46f58cb704aa066466142cb83e6084a0cccc5d073200bc1f48b3d00b2331431684050d6206646654255846a3172001c7e718ba00248ac8269198e02b407e84071986331400182bd167a00bc12a42bd98ba086412acdeb196d000e00487e722b2331c62e8407198a330c32a86b90c6e102466583a101fa144402b8c5d009e2bfc57e8003006200bc6608cb703ce301c15b825485170bf40a041a787da0e3c4e14131999e101c66284091996019c02880fd07d2079c0f78cb71972095c1c586490cee2fca096c00907462de2002ccbd025a32ec132825d00ca437c05c82af000a32c466381310516442c60883eb200504c6067800907d2069c5bc412d84ba088c03290df01720134027800904ee04b410a8cbd196e454c0f382bd0856015c1658cc1009204c2215c04f005200c46608131a0fa04c215ec3250c5a0af434a82fd85920bf2165c39319850af602780090c5a18cc34a866d1146449c8a48cb2825b437c65d805d009e00248968cbf064a0b2c15e8cbd055e0ac41538cb1228204b46f642cb997e32e40358cb320120b2c3a842bda1be017402782c905220bf434b812f0c623b2c8a082bd19610e8e0678301998e0b5e65e8005855e0aa46588005197d05761d18c5d05ae33342018cbd06020274285854f055e057465843a388063334004830384e6142c7694301999203342018b0085af33342018aff15fa033c13480d9052e3d2c65e42978856121c2174235817208ae65a8cc9022a32f2069c1a70012034c13483a2834f01bc098ccc507e6330a069cc5d04e60fa400480ad02ba45341f480090969013e0118cc3046a32cc02783e907f20fcc6658cc508e6089a027c1a71996034c1358cb900ca04c41328cbb00ba44a4658804f04e232fc0c9864b012e0a5c324812f015600241158cb5064a064c25b85eb06010a5e11a8cb31986116c23983bd198908ae069826b197201940988265197601748948cb1009e09c465f81930c96025c05581a7199608d46598cc3199213241f88e11198a116c1de40d398ba44a465882d7034e332c14b813101a60c0c115819322b90fc620290f68607330c1cb81a7199608d4659800900ce00046628057080a11cc31b84af0d5a12e420b42d7834e332c14b8235196644a4658813101a6006c0048cc7069a100465a818718ba332426384af08e63314033822a852f006c00480af01fa02b42008cc6834f069c138912919620654661844b046a32cc09880d3052e3ae40328cb905ae3e0a14bc021052d069e01081a700ba32ec13282979e460a5a0d3ccbf034e330c069912919622a0c7618195089608d465980e5009e04c475c9145197209ac1818ccf057e16b42f687cc834f330c069912919622a0c32c86b91d860654225804f02620fc475c9145034d0fc611a8cb301ce2bfc57e805d197609945a18501052d0c0e11a8cb300460084032806719723314203823d027e089a14bccc3225232c4069801b001202bc07e80ad198e10041ff8ccb1662331211ac021046a0a5c02e8f6319750a5e0908297198644a4658801b00120fa41fd83f907da333c6658cc704e63aac1d180ad052a03a462e843f02ba187211ad12d22520484822823501fa01746638cbb04ca2b7c14a82bf18ba0cec05c8cb4846b08d4666850b1986333c1fd8297a25232c4031818d01a604c45ca4235997e048466191291962006c00485150aa209cc14b830307d20fb4056872504690c0e89481210a2a154413982970a1e32c40c680631986013c09880d30046005400d800915fe2bf43248639025e386c5418ccb08120c0c2f583f1096d0c0e79c830319720b247c14551a08a4424289858b01d10a5e00d8009015e03f40568403198d08de11e89c5046d08d666380cf197631741cc90e0826304c46fd8cce8263034c09884030812101c6638cc31996331489982351962112c5418e1d066908d657f8afd01c2038c15e82b9197e418411a4255966232c2098c255004204c411e8cb904ba4572098c01b04aa008c00a802115fe2bf414b81310426152628790908263008c00d8015052e0b2412a80d300420024071843f01ce32c41138cb3198a15442808cc30a9204c44e38cca8a9327142a482e28aa3154418b8ef320110fc621f9070871706540cb8ac882bb17ac65a8187015e026465d82730012034465e82a9197e456c192815d0602333434b850b0c620e1e38186f8825b061c069800318224524096423584ba32e2002c193009e03f400282350c5a18c43588eaf1dea003466183ed0dea4514280912a846b03f402b8397198500160c98005000600bc77a8cb70cb237ac35c85010dea330a0f8c3f104c23ad20ccc389227d)) (q (ReplayFast.packedGroup 6 0x1af2267c35d091a1e7429c8993126a0bcc2da85d50522133c4c688f517fe2c144e244cf85220ba416e813b099e260a26bc4371d261184269c0eb2091133e06c897a86bb25b4267855d0aaa103447a898d0b2e181c4cb860b132a183c4ac85e10bbe175c3be8de705e60bdc4a98291138a0b6c1188df909ce2ffc7c580e7004e0d641ae83de899f26342cb8607132e182c4ca85990c1e25642678fbf132604bc29c889904f61a7474c44cf91ea165c30389970c1626542cc8961207e25cc34b8fc110321c4438b871b1e36189c35384d7099e134c5b38be706c640e234bc5970c16265481f89610c0e265c2cc8fc10e2e1c6c31386a70d2e135e2cb8607132e182c4ca85990c1e25642f085df0bba175c44c827b0e2615943458327035e14dc4a982f30bda135c82f82911a6e0b6c1318f4a8d2f25842cb860b132a181c4cb85991f821c443708f1b207e23d44c685df0bae1df426784d312f610d47178e7506c60f9c1ef808507721bd40a68465130635cc34b83931b72347423a853320d22ffa34bc9610c16265430389970b323f0438b86271e4e40fc2ef85d70d2e155c10f88988deb34c41c98c6e8d7b1af437a47dd8e4a26523cbc3631d651d5e24490f08b2f165c4bd472ba07e04bc7df898c8be30d1c17588f48b2f25b435e877d0b2e25640ed82c109b617c40cc86950de917c6185830920ad165e2cb89970d7a168478989950e561c3c6f0871b0d4e23d42f882f712a62dcc2ca898c8be3165c4cb85f10ea3155c193472b8b2e265c2d0896d0d7a1d4426a841f0e551d46229872b9f822582382ce5f12f5165e35e85970e0a11544ca47258a3e2262382ce7b0b5a256430085fd05e609d418f897b0efa377c38d86a7065206bc26d905712d91a5e81f85650dea1a5c4ac45978b2e39ec4ac46f5931a3d5447a45979e921af426a84d919aa1df437c85971ff626522cbc77d0d7a335426c84d50df217f42cb8ecd0dea04bc7d046f98806013a37ac6bd16da136235ec48712d91ab621a897a8d2f09ec44c4695903217542e98f810cea254c0938982826304c46e346798a4a3ada33bc0ef0891055607781548ce714e455f466989060f0c1b483e48ccf100c21746598316062449a465793da03bc417464980ca3a5230ec04706f1141e29c8c4f0e56141a30ac2bf04e20b2a092c27b02490fc61f886008aa30c1c1f8902e8a2325ec4ac895309930bdc78744b7875a109a215c4350b3a38321fbc5ab094a150c2fe43f586d613fa1f8c609068a0d0c61f85fe859f2d943709053059d051e0a08147034a11da1e9c021004a1bf45c883788797010c56743a38c1e3b421c5c2c11c290e1e2d5860086ab085457b433587260cd219ec045008205fa19acb3b06690cde04c80a103bd0c0e7d18ab28603236c28c88b285fb147c74c827b165d0b5e22b85a90b990af608282911f5d0ac61f383e306ae089a14bc3ff07a60f22145c41f1c1109561728344846b14e4250422b8b02163c15f41998c1e0bb45d3415d995232b42f68c948263326c1ce8ca0825f145c4c9412d819e380a094c0ef1dee112206cc43b1745034e38d827b0679031e0798be6811306ac25a405781920222027c275188100261ea83ca800f054c33c400585da0d1a001c0c115b5000600080c7048230ea000c0010006026462e8009225a32fc12c915b060232ea000c001198644a4658800307da0fec1fc8cc7184e333c0698cca800344b48948cb1197e064c00180af18ba013c002806500ce001c65c8cc503de000466090c3196e036466380cf00ae32ea06cc04f00ca32e40f78067198a000c8618cb700c632cc0039129196210340cc8cbb01a2332406c862d1d5e330c5418ccb09920fc206cc0d90005015e77a8e8721b100060028007000244a46588193000602bc62e81291976033c663839d1bda015a094c00500c632cc0328cb9000e44a465881930006317402780090252309c65a83251dea2d8c32b814b025e0a2a094c1290d6205746fc412998ba18b458e8ccd025237e2002d1291962064c00180af013a317402686bd1d6a18b43338ed91d8604c40cc812d197633040028215196e1c0c0aeccc30a02069a098d1291962064c00180af18ba01340278009198e309c0678cb519761f741928b191966452c893412da25232c40c98c5d009a000c05786bd0c5a02640278aff15fa10340cc8cbb01a232f415382b100ba32dc06cd13b198501760f38c06800b00c41ce913480073174001826b197209c465f80050455000e001805d18ba013400480d9198e3b046628067198604b41f9835504360854666815d196e32f4667870305520abc12d8501197e32c40c98eb51db20e141fa838d199633248a78f58825b03646638009025a332c2008757015904b606c8cc700063174096839902ba333c1c5825b07e6019c02e8c5d009a3ad476c813107ea44fa098c25b00ba317402683f70c5a14041c3412d87e6019c06c8cc70006017462e812d02ba333c12d838b0c2a048c280802f0e0632da096c00318ba00243f380ad0806333c281825b07161c1206cc00304ee036489b8ccc81b3000c06c81298a1644e206cccc3000609dc004913d042604c476940039976000c66682350252208c06c82970259056e14b8e1f085d04a611a80090252311c65c41299046088c661815b18ba331c12a8cc50caa) (ReplayFast.packedGroup 6 0x112c35b8388938f2aa45448a7117aa2af24e1c2e705b519be328866f06c926561a78994932f14e4474499580a20fec76d498d8ba626324c9c607215d26362c8843f887e10f401344199b56156c6b541b9883206e206fc0df17fe082237ccadf0156256226ac6071eda136437c84d493173dac88f84fc93130104104422984ba08a2218c44b0861260e21f80e892f701b47bc4977813602a42174973931612544bb496d8922123c50e405582ee0604242907e805b00b405c805492c30a146b4468d80921a324acc0cf085d19ce3398ac292a70f8c7b083de9267021c7f148db8bc242bc82b82b1015922ce2d684a31ed9228e09088a2856301fc2f382b0914b149c7a248a3a1720ca244dc3291e5e16d244cd08b1d7920be716911e816302c473f48239dee3a4a40cc1b51b6d1fce2c686148fbb163414a8ebc8efb3b3c002477b829a36da150ce8505411de60a3847c8eaf3e8c55146f9819a1be2395c1ab22850e261fc83888e2716847be4705872a32722b5c0210ad51bfe1768f988a7b175429e430f87420c3a333c0cf0ccd1b26307875685af0b1416b46bd9d3624ca356c069171500ae058802a8d2b0284823468b87fe2f12335c2c1219114ee00f853a8a0b16c428243f78c0e0fda326c06119a1186e73880db0bb63e042ec806b00460f34624818104ce30622e3c319215117061748ac08b370bac84f456b802a386229ec5db1dfd14ee0098ad28a33120c6b945058b322a3224ec4870c35117e23a8fe880f301e47c64439942e28942498a1e8863127483d40c5818a2d221d7c0451ca90dde021835707aa0dda187c02f043244d213cc1a3182d04c664d81311b7506de7988d908363121c20f836b07bd003625e845f081a0ee48924005931a00340d78004801b06c40064005931a25cc47a86ad075e2654002898912e6146418785b90e223c6c4ac81b1001a06d440c844501d62f9c4b641b18a320ebc2188994801b00344c980051312130c209896d1f7e2582006c30f12b200144c485c1087206c413c81b7001909e60028989061e25641d789950a3217044b681b510323a4438b862704f214f42b2898d081a104c47a8fd112c110e60028989061e25641d7899512e614642e0896d036a206474887190dd21c5c364859b082214ec25e88f507f20bbc04385050ad62dd2006c7790ef63ad4357864d075e265428c800513120c3c4ac89731d221c6437485c7001a258420984c312da23d40da881905de021c4bd80f1886a2dd2006c3af132a14640028989061e25644b9859b071a17040da866b06ca003421c80f11c1919ae1d7899512e6146474887111e3600ec38245c7875e265428c89731d221c4478d8ff88b8300144c4830f12b20ebc4ca85191d221c6437484c30b3615843894541836a3d3a28cc7dd075f171c3028997131a0ebc4b0852b0a82264c2a388990a72146c2e08db0875f18144cb830f12b200144c4866b1326151c28c85390b3e25ec24983af0d2a375a2e0c5c30b823752335c0051312104c30289971f660d8c37f45c78b8e25b22f8c4931e15171e4c685c70b2617c46f988f48be30c3c4ac8005131217442be85d3132e0b144c185c909221a522e3c98d061e25640028989103206d476b852b1132258413d84131e9d0c3e002898912f60c3c4cb84930b8e26544b6872b0f3a173e2aa900a8b8f25ec18789970d7a173c4b0430f92da0c3c4ca85930efa2634411848b090620644c185c70d16254a2e3c97b000a26241878995024e2e5c20985c712c110663358ec301f50c3e7b9897b000a26241878961207e104c4b6898d1c6a165447a898309063882187c97b0b3a0c3c3f983e90a86264c0978e910e223c6c3708973086a3834717803b12da0e344bd8005131226341a884191bb2260a187c30f04d225b400289890c1225ec2f8848d091e18044c185730906208e71088f48be300144c4897b0b3a3c940d785f08fe715042a547258c120b9472043f18c120fc237fc973173225ea37acf171bbd1a760f4826e8833120c7df836b0a9610647094541931a3efc4b6453f8ab60caa288c5291d750ebe4bd8997075e265400289891bbe1c6437484bd000a26246ef870f0dae378c2a085390a7e2d443bc877b12e610d48558f25089a438c35c81a6875f14444b083af12b2173e2e7852b13190ebe288896112f6265c37a87270e5a3c6c374869d081a0eba37ac997000a2624442901d13250ebe22b89731c5e0d8c1d7869513191a7600284bd13111446002897b1312265c2098e69132a1af4288869d0e5914464ac8997000a262444285111326169c16282bd042212d444c809f080209ec1448d688d7b00144c482c70d7a1cb444289931d7614944c646bd800a262434ec6dd12e50e2e176838a8d2f139c59085128d2b00144c485150a56149444c8961132609ec2098f050a721bfc2b2468b858640ca002c0051e2626522cbc1cf0912115486744cf8b420bdc3458f010be50666307848905da2f8c0cc43eb890e05e21aec5ad20420a4418b8fbc800b23d41ae8005132e128c4c1897b0876167430385d1091a1c942d987110dc211844c6896d0b2a121c5b98df312a6049c40c40058e4a00121dfc4891c8500161ae848d126a0bcc267895305ee2564307859703aa001417681d509120d7435e88f512da174c13f8087077e0fac0be45978d2a))))) (q (q (q (ReplayFast.packedGroup 6 0x2b5a1fac51f0a390dbe17581e4847300e411c836f0a2a0fd43fa44a591a2129426a48af8b5a2e2c13985fe9133147c46647f58a2e294a3aac10301e61d5235ac4890c1e38e234bc43f08ed047628f811c883730646b5411d91621f9c20d80391d660d9c11c804920d21454273811d08a61a5c84588990d6a071c6e983b704e63aaa35ac4530b5e012483580df0bae176445a46978472106c01c8c111d65106e11c803909ce16bc2ca87e70a2a13e420d8697178238b415482a7001e017234bc5150072047411c86972116106c27384f900921f9c1b49069004e145401c908b0d6a2bfc28ec51d0fe91ad606f81130d691a5e28a8c12883708e401c851509ce13e481f8c132116106c28e88ae88371f9c024803906d241a42d7802702060afc17981f909ce04742ca851514b6106c08b81af03b630dc453441b890e01242d780df0222175c34b8afb0836136a45ac69709b1229e28e88a6823b147c08e88b4919b145c45548b58a2e239446b8553119922c628b88e2912302745a447098426099412546f58a3e145c602442d813a02ac216436f8a3a22d208ec039023a16bc273859502da0dbc3f3836720d2083c4c684ad004e040c1b1838d0a0214546e988910a6e41c421988b10a3e23a211cc03909ce145427d416d8a2a30a401c411d8b62116460b80390a2a139c27d820309f2422c2d785950fce08e41b4870905de1ad419f86b7054e2fd408e816d039a18445bf42398b62116401c851509ce305c27c836309f6080c0fc903f211608e42d785950fce009c1ba9069131a296c35a82c120e2037430884331bea41ac0d78dd30c3e14dc4b986f511623cfc50a4c1984363232453c51f114d2fd615382b702352bee1089110847300e42d885151832305c57d851509ce13ec10184f9211630642ca87e712ee109c4ac842f07b20f5c1b480cd004e02742d782390c222dcc19083cd01ba11648354239820602745fa82c10472037408b4c17982e00e257dcfbf085a2bec6e94c198806374a60bc5151e8a304e27384f918230124107820498132dec27c4bbb89d6084a52dc1030d6a037408d48b19712378c3888bbb14b5224631d869907121afa3fac8910fea3fcc4584c05912e1ff47f988c697ab16345ea41eb8b1a07aa5eac57f17a92e4627f8369172107ae0f584fa955b123c5564bd5857e25f483b47098092139c2d785950fce145437e83751766116435a8bff0e121adc153811a83bf027c05481de92e725cc50c90d115933fcc50a44a78b5a0c7c2538600944b2b245124bc5890217a25dec22b05952ed60e083449733026c7634b9580e61af25bcd11f022d2db65de872696af0c740564b1d86260c5405649a5896a069423e481b903606d44d24ad38496262412743cb87be0f2c1f141ab835602b2564cb6d1df92aa673d84091ee5260e14883051f7a3fd2470c2c11551013e0ec804e91b7236c1f548d188a6181c5cc841d16f122862408ad284ab0c1412a40398a3e232c01c851f178a16c44628b8f131d00e62d880391569135630384d4807300e42d887e70a3e28bc45088e113262c72450c8a1007216c451782c108a60662450c51f119622a428f88c50a3e260c6ef8ac911420bcc14882e9144a41544684b1d8c0e12242298b1d173210724c1c2f7159100e601c8bd48eab04e44c141d1881207423a9c5450a8602b20f2c30d172900e65ab85b1131e147c465851f11420a3c3aa87530a2e377c6e687111cc23c3446280391bbe1c4478d859d086a03b4717870b06a6079471b432798660c9a5abc51f176a30141828b571fe930165da851f1152147c6048c0511c13026174831720422d5e512812111a22d5c4654c058522147c5648b8905e61c4451290bb0dc2234409088cb1fbe4412564cb890e361a9c5648de48e3f02141f3455d8206009a2a9c55d0aa61c7a5f9c30b01592f8e21a80ef1f712ee62498de2976b2ed45dc4bd58a3e23525e2c51f0ff52ee628f88c4976b16c428f898f1fe61fea50cc4390922125450c4ba785de2e8e043848b02f91b263078ce48333075474b81990d912c062458b00847707d411d47d7860e0b942d68e7b1ee61f5c5f54b99894e44620abc15708c92e562d682c107e12e2e68485fe96f3429405644d589aa17f25bac5ab09de16425b1ccfd19f608546314aa3954605fa5a8c0eb1685264e18e899296872f9c7fe8a1c95fb0bbc57e4b3b84e6180a33ec67d04952c5676481c3015a032458a4835860e182481790110bfd1bd641c86f510692c762448b1c96630b9c8104b2f836a3c52590c2e920c92c763038e3c9633128c8658f5708f52c4e0778caa961b2bcc23d426f864e088c13b8ebe84db08f4137826d0bfd2c06177808720b605fc1dc90248cd7029c04d82870cd52bfe0e78be695fb021c1284af785d60d2a56dc2e917692b4e2518e9d09aa2af2564c559064d2b060ec90a2957b128c6024ab3894639ea554c30d1ecd2a8e84481808197032c7c24a8d819e2de2544c60f03b60d12541cc69191e12ec6454a2585d23aa250fc3ab09f92876177808704a5285e3038f888c5318a4717455185ca0c1c81d855093db049c5cb47058e0a329c6e08dc88e0b32643828ca292ff0dfc6e8497d89d6079c27d486d90ba215424a886c92e725f44b9897e8cef2c441e642a18cee03bc15046b7856e26348ab4389832a) (q (ReplayFast.packedGroup 6 0x1fce2c585850fe5294e3048a1f9cf62aa45ab84ae8ca737e45f5435f80e60d7c4528f730b5a18241398d0886bf01cc4528a5300e60d7c48f827f1776194a1afc2c10256042c1af9093143d294e03988a5058200e42a38a3d000a294c15e80ef1b5622d629c8878905f0c3417980390a0a16cc3878de114a6313c52b465389fa0eac27d4567807211b651e800506730af4197c0ef108d050e27e84eb20f10316007832f0c3101ce2d880c502863d0c039803906720b040e6906c867303ac15eca3d0ace00120e4cf1b088628f2039c2ed0b2a075435a8bc50a7a002600480728287247c17588b509ce13f406282811692094413f85af0b2a16c441786fd1c5a08f432981c91fea0b0415e906d028611b419c41c98582072265bc0dd131522d606285b1123e0bac45a911c91233d9427f40c58b2a0314273889105da247c125825309fa020464fc37506b23fb47c14891818a139c2ca891f05d6092c12984fd00861bf41ba889106b23fb250ac30d196922d62998f430086425a062c2c10b62031422c803911690d7e5ea84fa818b031450a84fe818b031417686c8818b183c1af82c101891b2616086c886bf0d8c01c835f193e32d4186894c86bf38b42ca85b1178a12041728533212e13ec5d9801906bd32d60ed82c10255327e2da87111e36327a0e0c1c1218d11b6148846d1fe903161758253018a0d2a0e4c60f07463fd412a81c90d8132ce18685ad07e132c607785678ace3da42d94cad9a9e323410a8d6a8d072c2408b40b18d0602c2654c1a5015915862b08d70994f0eac22c4ca39bf2083433e48918b36224411e41818bd206040e78610994337e47154c9f947a3bec48d4bc58c1e2f1264ecadf08ea298a64dc459026132667e783e6992f2dec4c64b578b5a029c18f8b8a8ef30c7c5ab43c7898e415c18e8f6c86bf0d7c3bc814101520f1a64ac42d15bd2dd62e88b7498e30da47a141f58ba207d4136441d883a137a637c437086a214a218c195086124ce245893295833a745608b788e0f104c25e87070ac907762d681dc98bb312427e46819efe152a252c4530949082e340820b0bfd316625590729893267c7a94b0d880e2c321a8c41306a12f3e5e78e9295272a4c6d94c4783be3ed2620cfe707c930fe758843f08f130ee7d58a78986f174c77c4a4d813a027c2a7408b8116092a505ca4d141530ce30585ca978b174c5e24a93992a0e4c6da4757955e124c54746738ce636ba181cfa306061d5c2478a928e0b17642e9800f19a61c1218dc06900de0264052831a964f2c9c4ac4675830a061c33a8e0b0c7530b61fc83ef193d30a60118378982f122c1b94a2b9cf237ac1a14a1988721afa4b6c3d7067d11b623685908e0b0f9c1e446ab847e1aaa21cca19087225b451542b5856a045a0c8c1910e091af635e834289b3100426c4af1819e2bc2608c69b0c8e0e3c34c44d589aa305a0dbc1b718223cf46454c27884e04c260cc44b1b31305e6488da3072e365a602cc051b0d2c662408b189827149475d4c119e520e3c6424c05991a0e4c6c94c0398e63ec46384bc18ba612145bf4b79894e16b42408b7909462af45868407078e2c64011814096f30c5c4594b018b5a2af2560c4a707ee264c82b8ac1015913be60184ef20e126ce09c80268ef726cc3bd8f1895ff203c077892695f701b40348e6c95b7138427e46b79d263bec07586b695af01b4034825094b7114c1b5841f076128562d8853292e7128c7e348db86d21462468c4f716cd23365f380cb943a032c57e48b58a6636a2458c3ad0a69229e1288fd904a522865b3907d14c522661c98c908ad33a742b443d3803a0f4a1dfc60f077d1fd62428ada8ad7008c2b5453d8bb214f2253c607094d08e627482388ca7176c129865304a11f760268e7c8b8f029c2e3433580620cd21aac02f06a90f4e00b83d28e1302fc8a340038316000a33dc0bb0cf506f60de903c8deb006404280471fc50f86041804a863710bc1f0431986360c6461646b786c62c022fcc5e1049515a625183f70c0e3f1c2a28ec88a3b16ac4504517821243521cdc0c9049d06468838191192e0e6c64f44d5a0de322c1cc8d9087eb16541f543278222044c1a2428b9c2e17f212ec2ef16fd08e61b484f883bb0c7c897412f9bf21c2208ece2f1105037e2ca836b07d609241454039823a037c18682f3047207e409780050a2a00e412e908b023a139c27c8363047207e42e887e703ba3efc3ee8a3d17fe10cc2fc41dd823a037c18682f3047207e40ee88a684bb047406f830d05e608e40fc8c17025f04bc44c81dd8abe0c9a06fc23901be07746fc8deb0fea3afc37a41dd81be145c4a4416da1660774175834681c7038c15f40df8fce047411c816d009200e42ca84e701be0d9c2e8907108660d8c7df81f9147a110c36a86d30d121c642db8569053a00120ecc041008a06020ddcfc90301037e01c84e7047204742d685d10b2a1f9c0b68049041e084435b820501be181c1fb84a71eda128c05681d904ba38b419f8291054e06ec5bc425d87ee236a06fc7e7023a08e40b680490a2a00e42d6820f09ce17442ca86b70a0216c422c80df17820cfc21382911f060a9c6cf8d01191a35fc6b08d9d1b26064c12e809281bf1f9c08e823902da012401c820f040a139c2e8859506d241c4834802701be039c1fa848b010e) (ReplayFast.packedGroup 6 0x17dc5b38ce30e260da4072817f019608045ad81370272056c7eb80ab16063afa072c0e116ce0da4245871301e609e2070c1cf01ca031c1c584ef0716073c072908b01c23342072c48b220503861c581f7198e06fc063808709160bbc2ca80f302fe038409b80e702720394453852312660f1400784f51bde164408785bd023507de1c5867f021f073c2459103018e021c177810f02fe032c5ad8421027204dc499836b1f6a1be405581f71d7d19fe1c5867f039e122c881808705de3344079817f02720384499811b06d6116233fc0c7039e122c881838b09df032c210c08709160bbc27b8b5b210e24ca1c5c1cb037e073c063808709160bbc2ca802304720da4334905b1d820ffc2108def0716073c3088e1108bf16b418e8b3a88431754551810f0c310e2e063852b1f6a23440654279818e2d6c06540c7839a031a0adcc370cd226ca063c8a30cfe0bbc5d180c709ee2d9c82d83ff010e122c0ad82c70a563f74306838b0d79056e04388a30cfe2f9c1778ba301b62d6c33482030402031c27b905b16ce0ffc2ca815b1f7e10847b282ef17463afc13c90c482b7416c1778ba308be2f9c06d8b6707fe14cc1c58ebf14c6056c2778fc294c717547ea8e70871742cc4ac81a30c1e0e2a451c0c70cfe122c04382ef039a2f9c5d180db19762dec27e836b06d214f40138fdd041e14ca063c0c70cff01bc04c80a51d2e298c82d836b085d031e0e680c6859b07e43538b5084df228c0758f190cfe398477886a104de0b32451c48b010e0bbc5f3817f035e228a167c491024e0b3a041cfcf0106228205cc0b913b130666d78c191a0536f628582730e0520de506895d01de20da0d5c401035523de22d84ac9023204447b4dbb83b208126dccedf1f3531c62d88c7100952da65b48b6e9b6f0bb42ca85d10c1237ba6dac5a7205136ce11782310bea415c4504cfd9f26286a67dc1f91e8509562d4860d0586095472b4c6d8b4e33f2264d0bd099131ae67d890e98cf0fdc253899301592db635386890d261dea4a7c94f12a92d6e1018201004d1abe06a8dbc899f124c267463d80a2019c1f98eb486cb0e3c31e86af069e0d92277c5d5220213ba389c06900de0f8a337cc89097f323c22e8c66889b31ac1c8839f18d90e0621a859f09261c4c5b68b5b0e4e1ca43968f1b0db61ba472f844d097e00ec07d83810cdd36763078d7f8b2a37a2696c3d10bd12426441827b121131ae696839918d535ce0558e8a9ac33b8c7f844299c4610a2614c0151851353e13389c2986716a46194d37809a01446434d3187fa0fec6ca46678cce2b2a68ec0cf1ccd153e201854e9a03177c70046738a8e12b41818672970f12b42a38e27087236ba291cb870a46093a67ec5250b9133ee13d888899cb2b7c75f4cdf85e6003a063c239018e334266ac2ef010e2642340c6811ff5334e83b8fa91c9109262f3824907c9210e248884299a3422c01382031721333e00b8203010a166a666c52b1d6d332e275820109f9173e2e78ed49993174c2418fdc8a0f167c2834cc78b26331a071c0e30b21331e2e886051be53316107843e998703bc7498e4b1cc900361b1800c887b0f0c21e42d78a560b5a660c49317b312f45ec8f049323122c5cf451990e614644c84a7386d20dc4834451981de29ca21ec43d0a32120c5738476997f0a1451785351a89260e43b80ef14ed24a632985af1305204649480ef102132ce1758cb2988331042134bbd8b52164c5de4cbd955212bc73d4bb585da0c2c5da425585220c1487c825499770bb40e68bbe96db2db4389405785220b9c6ee83171715010602080568eaf1d5c5614cb980d201ac176848b02fd13be14884ee8abb16bc83482bf041e1572651c23121c90f1e25385ad078d1aae2c4857b1be50db635590c48167004c00f83792135020e245808306d900d601a80b2993f04540898be6989f32440588cde884310847334c3f8952429a61bcfe11cdd074630482ed060e41646ee902f03a217fa061c0c30176322a1d7c4d3075d2f565778685163d2f062be8f9c977f03d47af44d3804a3e7a136cf1909a642da0f4c1e904d92eee4078cb1124d210e24988529083012c421884112d129760778a5c96af1c4438d8e6116ca1a9c3bd4b53890a30fa0b6c09902d92d262738bd4837740d40dd47d78fae3fd22f8c5a10be125ee17590ff03c92596172910103c923860258a4e90833fcc51c4697a15a28e2282cb53177d022e13a834680f701ac037847a80e70bb461b404b9082139c48f84fd06c601cc45280390b2a012c03d82ef0a0a28f203dc6fd114e010c64f808b049601ec10882888c8b0bbc5e0456785d2407a0a1d07d0d2d012e48f8567028613f42c590ff0522012c3228b7a9123388c4bd48418ace01cc48f82ef09bd012e04080f50095137e651812e82870d8c01c81430b7103a61748291026e03cc081842501d1136626c84de905f0b9c2b8cdf9203d14162dc87111e3638bc4b28ff310810d7e21a8570823f02ac735407380e6229408f422d85da0b0411642bd89d213f208fc35f11c200e408f889106c614142d981438e223c6c417411f96920c14184891f06be0734160807305da050c12581f70756047c075803905792d261af90c51122238428280390b661c4478d8363105f28f47178a4286bf01cc452882f06bd050e17581430495))) (q (q (ReplayFast.packedGroup 6 0xe1c1fb85ab1d3a174c58c8d610346179458a40a983ee128c2b489730a8a3a743038387090211ec0d1804f0b560fdc09c80ad194a415c48f404f83ee128c74e848121ce013c054847702ce03d4662416789ce262a054c1f7009e139c24084a321ce262c0fb851d0222428c869845321b6013c2ca83f70b56174c0b38d61084602a20b3c481009e181c2e985950b1e432c0b385e8809f098c0fb89730a8a128c30383870b562acc74e84810ba6129c7f78c67009e415c0648b7901ea331423b8ff1004a08f47f88025056600b473b8d60809f128c30381f7070e0fdc4b98e9d009e428a131c1f708aa14720fbc5ad04c6428c55e840303ee152c55e427995ea09d661a83931845098e4598b010946181c7f784a71d3a12040e78b0d009d095e69a8d2f072631ca122c48716e508a6122800916fd088e63d8d57042a34e20fecd711aa6085464941fb836a241a0e1c80b127e06d4487413f8b2a120c1d18ff517d60c1409f813d045e070c0f4c1bd06d210f20e1c01906e202147c58cd11932139c2994075818e0a4403a417f85d63a940f240f194de00e40bf8a8701e20012008c03b06a6185c008861309ca19441bf81c281e3250c0758b8f01e221ba0e1c6af08a103c601c859d0b660bbc04380f117ce073c553417f9f7610ac4bc415d886e1ada09ac0390b71040624582ef010e040457e40cb8072032a07dca9302ba370c1c98dcb0bda373a065cde50b6a1c6c3538750805b31ac4a28125050a16e438d86a7026a243c7ad832b019614bc6b78d75022604346768cff18fe03ec3288e1b1dca18cc01688f11bf207ec1148d588197140409a8125128a16e43888923111207f447887610ec624bc0658fbb03f6167421a829b01da1c2c1a98e36826b31ac0928207050a34ec65f8d451a860e3408a83ab075a347c63a8d3d1a7e35040608f2c824b00e44a240cb928a18a449740a98152122c84d83e5019612ac23980ad02fa178410b40cb891602a484d80cb08f205f42c085e10c0217f413a831f0159032e245909b026a117c05640a9891607a40d780a902fe0494177905b019611bc23a833d03ce2d4a0bfc48b213615e42e9860502de3f241f2846f1efd04e60fb81c2824b07a409240a98b5a122c84d8c59015a07a42e982230bba17843028257018e021c82d8b6701963dc409c87f502fe11cc18e860322b202a212bc1e9035e04964a5888d122600e42dc81250e35088e62c848b2136088a112c2c52181088e0568217863a42bc45741f789462af413a8f6c83d30734304848b213607a40fb8df1187e0bb410b848b21360bb43048bc11a3a18241438311168d085e186834683ef182457e8a1d20b62d9c37f8df504c6316476041e99b6e0bb4304848b040e021c82d8df50d562f041e08c5903a242cc0f4824e838f339c675821518c106b60d681c7195e08546aa41c78436085c63c41ad9aee320410c8d46833f14e4471419d8072237a0cdc9a50959060e22d822682b702fc11241399c760eba098cb39166e17a208dce73169a110201bc525006d043e2ca8dee820305fc11182d281e70a3c2dc8ead1e6a0b3438d4027887e419c01340e59996422c29586fc81c306a457340a9943a1a7475f40378b52164c7d984e706e229cc4be898c801316140638009047213ec27c836b006e3b9c1ec86410d36158c20740378ba616142be85d1081e00dc1e782270d321a6c20383950a26389c3614037972a003a004c5d51f0616142ed85d3006e094427e8009049500de2ed85d909ee426c01b80a9049e0f941f383ff151902a606380a90bb213dc1ef80e1175a1b0a070cee70cb6190206dc6750c8502a67738e83001e2cb458840378bb213dc06385d3015200dc0118fe3079a089c77383df165a19da01bc5d909ee426c06385db16b600dc77380db01ca0384185834681cb16142c38e8306c1038627b8ee701b602a404d80a70bb2426c7c0872301c2039407989a3035903ce77380e503063e04391800b0d32435c14186410d7e18ec61682ff04ae3c22072c5d30ba212b2070c0a70bb217442ea84b909b606a484686990c82127c6328c110d36190c17f83ed0e1226aa06dc5d3033a067c0cd800f052e071c2be8589057e174c2e8811502620ec450c4037814e13dc2ed85d9018e093c1f381010d86188c34c864721ae0a0c02883fb006e097c38686431bfa1862063c59505de021c06380e117ce2e8c06d80e51dd637cc322899120fe3a2405380a90e0a08f467240e581c22f9c1778ba301b601ac063808701ca2bf475f820304022d6c45083310cd22b7c7318e6e81cb03942eb80e117ce0bbc5d180db00d6021c2ca80f316b60da4334905b1dc60b647ea8c0c81e703845f382ef1746036c03580c7143a043c2fa8b7b09fa0da4013823101e5043e50e826305de03845d180e50bae031c2ca813b193a0242072c5d701c22f9c1778ba301b601ac2ca85810afe3e2c0728b9109fa16ec1b5836920e214ca079c3311cdd039607280e117ce0bbc5d180db00d6021c5ad83690cd2416c0798fd51cdd03ce0708be705de2e8c06d806b16b608e42dd80870cd20804072857f1f16160c2c080c70b2a08bc0998db3010618445ba853281cb15fc7c5858301c22f9c1778ba301b601ac063808715fa3afc1008b5b066222843348adf1a9e39ba070c0c7010e122c17781bf01c2) (ReplayFast.packedGroup 6 0x11d65b78780864f056419342d182b211d43f5806300ca2d7432e8ef11ef60b44179878116ba199437b8fdb091a428223ac16f0002018c03084750e6d14165b48f7a88eb1db47bd86910cc6082e5b7879e82b30004105816f00c60184032874b0f2a1e8c5db86910cc60564002420b84161ed2232c4811f9908ee00087a2841700043d187eb090605bc04782e71f9a082c11d874b0fbe06d45ae865d0cca198c6f086f70d4a17bc29f84c08477167c3f487eb00be00dc3f2420b89061fac0b7808f05ce3f343ef84930f9105be3f580011e2605ba0dcc5d50b220b7477180e7088105be0b78465046505be0dc816f0416119411d82c500c6019c0328d171aba3f4c6be82f70ed508ee232875882df082c0b7848d08ca08ea0dcc4650eb505be032816f03720b146b1423b80c601943ad87590ed62dac2d0875c8373082c232876b0ebe124c3ae416f82de11942c98f07037211d42d4823a82df1194373806300ca1934688868b1a1a05bc2828d0e82df11942c9875f0c9a1c8c0318065097605bc683450580c601942e18d0a84171414232806300ca082c1628d0a841718142d2820a8a0b18142d284650416141430285d10b2605a40b585e88a0b018403282c519ad11963da80c70fc90c9e7bd878083733f547eb8e6e800300043f5809588aa395a047cf810e45000602f855308ca0004193879905ca07942a9846500021fc43e584650aa60004282806700c61f643e08b4f0dc21bbc37286650646023c04a80610b423edc81890150efe2dbc0dc432780ce018c2a9846500021f643e08b4f0dca1a4c19345058aa6119400087d9091e1f2a193cf7b0efd07de3478f7a8003017c0318061058e07dc3ba87b9000240cc3c68f7b0d22198c5b787d10f5e36dc3a240019cae1ee422b87a70f8a0b1c306859300c201943ed84ad09261b743d786910e5a3dec787878d05e60b947758343064e1d14077800119d107de72b8457058e18342c9806300c215a437286650d2615d47bd857903ee1edc5b787ad1dd61d020fbc05f058e183472b84570ad21b943498f7b0af240cc17286e10dde018c0fb87c30a0a412a0fbc48f0876017c163860d1cae115c2b486e50d263dec2bc903305ca199437186db00c6019c0308fa716de0d8c2c087e91cba1ce43d5904d03ed16062c98fb30e923bac3d945758ad21b8c36d87730ede1dc42478f2b0aea1dda2bcc5690dc61b6c3c4878b0f0a123c79587910aeb31b43f4456980c6019c5a78dd90f6d11962a987e10f9e1f1c21d806300ce119400286e50d263dec12a89d08aa71fac12a85530eb233243c345538c1a164c3de8073000a018c0308f7b0d22198c5b785528aab142c7d445538e763324398454b9cbe1e2a0c2c1850316346a2a2c5b100590c261848bf2889b113400245239d46094a28ec2a3000913be0fa83170bfd13967b78b5e87372b7c1cd44a3994608ca250cab914aa031c4a5436586ca02da24fc1e7131110fe4368493087d117e04e8ea6870314e41c5838088a316b41739021062e407c7f781a5112217fa226cf1913a110fe2478866887b028c5c5442184f6244a203c2151a950f36565833122b10f1e295879283f729b40fd8804859f3c344e8414d859e053454e8127172e155425042cf829a0f1c2078ab917c227ec6648942829b053416b83c7029a3efc1c6840f157e14e41c0840f14ed05362078493029a104c1c584bd0dde39841678005215a3c340fc90cd14e90b3e7308005215a29da0a6c3c7029a0bdc20784930b4217ac16787270bde278451986791c4d0b3e1e3814d05ee103c73086e10ce20b3c85689dd141a284c6648914859f1b8433883c7029a103c16483cd129d053620784930b423c3c393872d1cc22d9416786e9214217c45ee8413029a25541e6c96312ba3324475414da16e053478c43c7879a2f841e343cd88420f34203842388ae395a203cbe113c90f365168493082612f43778e610d2e25a21e3c42102960f1c4f4867907990f1e21083c7080e33345f089e6880f108421e84231e1e1cbc35384071032278a211c2f7199a278a210c40f0842108c1e38abf147e10f624985a108561bbc3938fe488573c6c3cb8e2e8847103c24984b9141612f43778e6112de42b451f442194a2103e24985530b9d0f1e1c68539110a1ca478f83c7070228fc1c6853907020b5c51c4407999a28e21e6c3cd080e281c44287271cc2256c8568a02880f0f342498413071612f43778e6112d642b451d43cd908a0e2c41843c78b42154c2d943c58472134a1e0c41317b10ebe16186188717104c6604257889a095a0cdc4090335056e0c4815a86cf0d641bc41438afe050a04dc60f01350d862ea8ff6845315d47c085db0bb2175c7448dbb048e2e7c0d185d311a60824114908086a7165462e43118b2a325a0a1c5770fe501ee03d814282db0a9c650409b813605b216cc2c11b5106661638455033107de16381f685a7031c51640098bae0022166c2e9210a40da15aca37159220fa159ccb114d90a961618cb28537149476b415d9e361b840ae42638a4a43f202bc6050b4a015a11ec3671d6507de3068e1482cf16547104139960a43ea054ccf30b8a33d2027c04f158207da027c04f03ee128c303838707ee16ac74e813901520a9415a40a983ee3a742b4851d078e02a40fb8569009e25cc2a284a30c0e)) (q (ReplayFast.packedGroup 6 0x16bc27384a309d243fc2ca8291040226340fc85d503920cfc2c88bb305ce04d43888e61007216c4285839b0672133415482e10baa0b9c2d889c501ce04cc3608f7503010e6e18b8fc5142e10a464d433988b2309a170c3391479093e2d784e709d20a4487f85950baa128c0258201131a072419f859105ce16c45f5901f05c2270c88d86cd073635cc127816b1576184450482a9099b06dc2668c0487370b9c731829113862fac87f8b1d07360aa40db8a0884db398478c80eb09162d941768d9d211e07541ea8cdf04d913a600283f70562031c27481350e22398478684e703f213f41b18f1b124e38bc498411d823a2202274c2b107ee031c48043f7800a04d43888e61009607e41facf0d13610ac600281350e22398401c82b1009607e478689ad19622072158c00507ea1efc1fb84e913760ac449384f9890e00247aa42b1856204d44f587111cc21c6c3538b650ef629e2274c3f7039204d41fa871b0d4e29b427489a1113a26d42098b2f0b3a103c719899b221a26f2274c13507ea0fdc536871b0d4e13a4277cb2f119113a61fa892707ea1efc1fb8a6d09d229e40a68a5e89d30dbc4f543f7909e0fd6273829d03f213f41b88363039231c400281350e223c6c01c8cb109d10ac602783f707ea129c4c98c6705e2415c15844e989ce16542218e2f086631bc3a185d320e10a7600281350e223984786877d0545072629384e709f20d8c0028159026a1c4473081f9053a15bc7df81c88947080c7c5804a88eb0304232447183aa0bb435a817b1d1236ea008c595196d0006000801088cf000489040b9800202e2232c00113b1118e000899480070004001443b80021f720f8c00103e1048e00081228857000475c43b18002192a1b6c0010c710d760008b40811310242fd8088864f362c44c8d9685c7425410942d18a5e108c29842998a560dac27c857f0b9908f68ac8aca844f3c4c152866b197907d613d8892826f29947f9885e81072a84002893b026e07d404182d105322814173804b15f6080c1008227062e407c2e0822f047a084a113c22705ce0d742dc816d0e2229a42158a4285330b4417382991f7e15c214cc005018e0a62168c00505a2031c14542d1800a012c0fc82d10b6e1c447308f0d135d0b462ce8a42844f147c113428b90c63fcc534423b8b661c447308f0d0475089630385950ba20564025858d0afe13a40d890430515020e550893b026e07d40028a2d01060b4452289c913ea299453e8b13044a217a168c7d30c0e0b9c52283eb090e15ec2b98ddd0949020e51681f5000a27d45228a7d05a20b9c3e98ddf0e321c6c37486a705c60c5c80f82911662128c117808285c72a5442f81b51f2d0b464e48a651fe6217c5228225807203ca0fac1f505d61f4c0f241f592f600140fa8225103e031c4d741f5800a25ec51181f503f23c34344871b05a222e46db822685a3147c2dc41f58c12165417588a502b2162c2bf81f5049609fc1868b8a8533283441b8fba8477207c112cff3136d0406080862b168504de5508225153d020e82c81370105089e3fc8ff3118508961128a22843f0a6448541f785822fac182836d12510746297853309ee0ec20bcc52f1f1e14ca0b7c4830bd105667c7804a82af18242ff87530a65023e2d48f9480cb40bc41a82e52105018e2008ca880c3021c847405f809a087a000c00100be1f943f78b890e2201843da405f80ca1c445b2808f0fca165403287110cbe017c3b382e700c605e43ef8b5d0e96031c3da413f8522407c2b382e30bc22c141c340679ce6089a02fc00100be04d2031c6e100c61f5424187b480c7018c0338f7680c31ef403380630dc22d3c3ea8b650cbe0184002808f16de01d43a5405f80be1e8a047c1590009017e00287110fca16543708b651ef6055c0b782e50ece017c3ef8bc5011d017e2f586e1000216c402f806300ce118c3da813f0fa905be5b281599ef61e520abcdff0f2a165402f82e505222fac7fa83050fde18247b985ad1cf6377468484e70ece074409c4065826a000611d80010e9e0c9c00081570ebe2d7433186a5165d0006002816f02ae1fac03281590002082c16880ef171a07dc3c642d18f7229b43cf85690dbe2d720b7c06502ae1fac0ac816f00c6019c3a2873d169e1b943498f7b0e6a082e302845082af3c4c3f5406582b205bc031806700c201943ed874d0f862d3c372866508e901960ab8065064e056453687cf00c6019c0308b4f0dca19945b7800480cb0564032808f80c6019c3ea84670f9101963f286e50d261fac305816f011e000403180650f462edc3ca82e71afe1ed20abc16f0e9600040ac806300ce018410587db0f4a06d40ab843b0f99082e0ac806300ce082c5ae865d1c8a118c3ea420b82b20004031806700c21db43d084630dca19941054159800a056423880010f4a154c16887e316ba19843e186cf01de397c3e642d185a205643cd82e70fd605bc047846488e30b443f5859302de023c02785a50c0a14fc4e882e72042407c18b8fef08e204e411784ef0a1e2e2a29fc55305a2000429f87830f122d7407786610d9e152a29fc7eb0c0a164c29f455385a205643f5859302de1d3439a86050a7f0b9c5b98505a04211ac7f742d185a20c9e0b7874a85a30b440318061064e013c002850514d90c9e0ac806300c21f0c19386910cc6) (ReplayFast.packedGroup 6 0x246402b8cc7115a3c5417981891c923f6c29b848d0aca0304789881b14360bd42d18195036a28a20cac815107220cc2088cab086a119c227415d92322824078850100ae00140788cc71cc220f44d490ad142103ce07885a50a0203cc17682c3061a04740eb40f381e21404079811d8c0a1694152830d087903ce08e85e70bd603ca08ec8eb01e20d840788067143623ec5898800821f41745b6872e81e703c416185a9146a0c340eb40f1946624640028a2d141204d43888f1b018e20f467e8a10801b10dc248800d1df502d605a827c80cf249c3df82a4800303c4000806701db3fcc0024001826a1c6c3538001011627ac03384ef14d9019e0338005109e019c01c8bbb00ce04d4387871101da20bc7308fbb01e607e40bc84e10efa21d40ad885881e73c343be40f180ce21bc0028ff3011604d438d86a7000229b44f58b2f118903b606c815681bf12f408e8ae280cf037c03380c7009607e409a87111cc207dc06f806701ae20ba06fca4f0116019c06f9019026a1c44537815d1539037e01c8a4f000a275407989fa80cf250c0008233026a1c4400281c91cc2240478681f901b22524493870f12620654270815a800316b4033800105de383c06f84890c0e085c25240df80ce000417780390ba21224303825d0b6228b406f8535221e12242e8860704ba28b46298c9f06e609e206fc489071a1744303825d01be30046f98373064d037e2e884890c0e097429a400180ce181c02781350e221b840008fef05d2408424681210ba2037c48d810f1271037e80684608003001406f81350e1e1b5c3888f1b1cc2019c303804f039203c448089270eca3c640768437039e127406c8931123225240fd859d02b63974271800081e3013c49d40df81161512033c0f100ce181c04580df0ba2090c6bf82f11fde123406c81350e1e1b5c01c824f04d223ac4798f2b11d9019e30385ad0116037c2e882431afe0bc418b8239009e089403381b084d332c440688071e562002127c0df124d03c6078824381be247a0fbc3f50009037e01c85b102ae035c23680df0a66422c3039077115d037e02780df0449055e0788a4e8167121c059841f0e25047620883508137026c72b85d1023a042c1868f7304e62ef208ece570b8a047204dceb70a163dca045c157013607dc17586090b5a0c347b980d701162e2a0abc09b03ee055c0b384c51cf505e62d8804b02f213ea0abc09b02ae182406c8a1e83f724ec77d892683ef026c48f824303ee06560ca84fa83ef026c2738aa9061a3dcc0fb81fa848707e44b2809b123e36dc14e42398c0210242ff417f848e238204dc17f013607ee0ab8a5282ff026c0bf41f781fe32d204dc30d1286026c050836e813716ac30485ff12860bac75287530b5618242ff8543070e055c04d84ae83af18241a18e0507e1022e134808a82ff3dcc55480ff1429055e0ab817f1286055e0ab82e5060e0b7c0f2415782ae0c3406c81c903ae059a0e4c1350e22398402581f911ea3c3447e4157809e16c40ab84590c123efc0fb41578c1207240ab852703ef0c342d68f7304e62e2a0ebc5e70c1216b45c580a303c9055e0e486090b2a01cc2d881f7060e0b7c76885ad0c0212ac235815703ae1c920fbc5b1056214ca0e9c5b101b214ca0e4c03905b106e65dd8004832b16c406c8178831b10fc436884310b506062ec896c803300647398239212d056e2d1835e827f06542154133859e001208ec2c70f2503ee0c4825902b619b41b640d981b203ec24380d7000a16bc27485d50b2a139c1488591023a243409982e9039e10946dd83528267001406b8039026632c4407413381ae249a08ec075203503ee06b80050b5e13a47ff85d50b2a139c1488591026a1c6c35387111cc200e402581f9120a0a8c0758a3d196239cc5a68441144a200a06cc0d7123e16bc27480d71ffe072400285d50b2a139c1488591086604d438d86a70e223c6c06c8317042204fc1198b6109fa0d8c221811d120e07ec78a40d98baa16542738591086616c43088eeb1cc216c406c83631e8607e457f82a281b33c6c221892114da103c49540d78b5e139c25184e921fe1654148820f131a0b9c2ea85910866072400281350e361a9c3888f1b007204cc06380d71b3a0fac2438181031a06e41798315062603ec366905701b238941b182431c1106e687f82e70baa0a442c881b9138a270c073824300ba0f920c6c879196229e20c0c0c7052217542ca8591086604d438d86a70e223c6c01c84fd06a60d8c0738eef05e6036407d844314f103ee49a849514d232c441388ad0ff1036622181d31095035e2d884590baa031c008829105ce04d401c818101b2035c07d818d03a6212c429884320a1074e6588a5e831b0acc42a40fb90b63fcc53040d7895a175406380110b2a0a442c88433059204d438786d70e221b8401c859d01f62a840fb844f1b4e33dc23080d5031a04841608eef1dea195c179865103a63a7c06b41f7891e07da07dc4ad018e00e407d849303ef0acc21f40fb8b3a17542ca82910b2204d43878de10be63cec1798537138a039c62480fa81b312b42d88459143610e415a8cf701b220da0c0c0c705ce17542ca82910b220c5c81084510372039c36685df189225dc1ef41338392093c50485af09ce128c27490ff0b2a0a440258201131a07dc002804b0486)))) (q (q (q (ReplayFast.packedGroup 6 0x1ac4003807b098e1a54138834d035603240a9407b875a30d41d38c23069e0e3462b83f90706112c5af810d18010166037802b0b2a164c6298bab00b214ba03cc215217d01be01b802b0b2a164c0378535175e01ec00e8be5042a16541b983d901622c8a037c5950b2614d457a400780f2001c57a83ad21e5001e03c80070a02007405080af071a0e9c1d68c35200a308c5f28273069e085405d8aed0c5a18d43588621070a43541fc8c4318ae01bc1a68101172502be050807921e6300400e8be5182a096408a8b93064a19ea050c079005616542c988b1175d01e60158bab00f2001c02cc38d0a0200746298aef17be30bc1d4802f042a02ec60f8059069e18b4358838507f6142c62a40798b2a164c29a8c52800f01e40578c1518a613445c98af500562ebc0178c35000e030203cc5dd0ae601e4300802b0142109c216838d0a9e02bc05940a1805600742ca85e50b26028412983d901e200dc296827881e317742b980790c02151c01585950b260e3429780b3803a2bd45f28baf182a315c62d80bb042a00bc12c819707fa048a050c5dd0ae601e430085950b26151c29785dd0ae618042ca8c1518b603c462b40798056178c2ca85730bca17742c9840100f2026405080a3171612cc0598e0f10821fb203cc48d0056007403c803d015e308c57a8be5175e305405d821504b2046437884cb071a0164316862f0c621ac43548ee900ee2c8c3458c43186a18f419a90d5077a064c0c785a3202904660578af500562ebc60a8079007a03045c94101803a2f941a48c14818300745f28215017601ec02c86350c420d22057c5950b2614ba01ec10115c200f456840798b2a164c03c83a90a5901e6015801d15ea2f945d78c15186a02ec10a802f000e1bc41a684cb071a10b402c83d90c5e43a4591400795ea00bc00e8be5042a09642f185950bca17745c9818900f20fcc62190ed06ae0f3c5918edd000e04c203ccaf5003a2f9405d843a805701e408c80af0a2a030401585e30b2a17942c99123131e00e453880ef0336076408a83b4823302bc060802b0a2a00742ca8593076a044c08a82a900720b045998b2b166a0c944fe40af81820e3401585e30bca17740a480af076a044c0988119021a2d7a0b7cad3040d04667b78115172502be060838d0b2a164c1d6852f02de03e42808595040e38ec00e85e5015e04640f38ad304d60d34617838918a105be01580c1075a0abc5ac414981822bd41d68aee818300dc87980c080f3012400e85950bca081c2698b2906f60f64291402b8b2a164c0158c010a6a0eb45fd402b803a157c5e4401d805600742ca85930a6a2bd400e80370b2a164c03c814918560e8429a8c34829301e400e80370b2a164c1cb83990a6a312a03cc01d006e178c2ca85e50bba164c879807b06e60f6403c802b1802314c22c84c709a212e40898c57172643bc098407b80f609d2080c031005e2e92060c27900f701ec60d8ae480f70e441cc8ae080f32c8c58b8399158900ae00e85950b2628ba00ec02b002601b400e80691cee3812015c5e30b2a17942ee859302020654015807903ca0b041a28b8105720bcc185811701d602bc03d88e102de271c22984d880f70b041c68fcf00f62fdc1d580c117e22b647968bee815f0114891407b85822fea03cc02b032a17942ee82671e4100ae0ca85e30bba0cc4132802b08a61072015c10104ca2b7c2c98195071a178c2ca852f0512052428580af00f600ac8918079149d01ee13281491ae62b7c03d8187038a06ec58741c585520abc0898b35170a2b747b78b4a837738a456c4187981e0aa45fd407b830e07e42c9859505e601ec0dd8a50830f178c2c981868377178c2c98841030f0f9c6538b1f1c522bba03dc2650bc6179403d81ba80572ddc5ce8ad117522c1c5d882af055201340158b3f174218c40c381f0832b193c199833b0ae615ec87c8bfa820316542c981011571054e2f185e50bba2bd45c98b2318021a140898153026104061c685e30bca177401c8c0102020454089810d17262bd4272813082df05bc0ca419b8b2a164c438419581e609fc056830b038a17942ee8f2082df0a0407941018072314a079c5950b262512078c5ed128d01ee132814b15be052403d811317aa0e34879861e80f715cc2bd82bf020e2fea01bc0f11e2628b4079807b122e03c4162803701e601ec507816f170e03c40798a271442257c3d482270416277c4d38cc31046281c41d80eb020105be078807b0402334c03d803701e20b145c3407b81e200dc33c852504c622dc162808f222e10e41088dad191e086c6b68d730a9a3eb201bc0f1006e28b4302829b006e28b4078860500f6191445b80f3144e257c507811d00ae20ec4ef89a701de06d413d8fa480f703c401b8a2d0c0a03cc1628c6d122d00de07882c501e228b40b78fb3219a14942738c6d0092177c81180370dfa38b45d991151f5a066c03d416f946203ce50480f1145a07240028195107a2464175860d01e6164c00484f902de28a45118a11092203bc5e78f048393065407989190a02001441e89e1021e26a414888b71e060bcc6fc89c2832b24641698a0881e703cc51a415d8baa2c8411940f381e6057448180f302ba03c428080571332255451689eb143632ac0778825018e276a0aec0f1116e146c280827b1412057435086d90e02) (ReplayFast.packedGroup 6 0xf2a091c0072161046600386b4822b001c3eb410f800e3882084c0070575024600380908203001c77540f3800e1852078c00707450176003805c81bb001c2a440c1800e43aa05ec00703d902ee0038df2816f001c19640b5800e2b3a059c007067d02be0038b9e8143001c06e4093800e3fb2045c00716e5020e0038e1e80f7001c0f94079800e267a038c0070bd101be003859080cf099456f40639e3607ea030c4830039016620a84648057001c24481d50c1e0bac01580611be6021c5d38bc50dea3a2410488a680af06dc01b4049800e0b0c3068bb5039a3352018c4b71b21007654e893b003a031c523402d9dd20d7200ec01d005a3c4c018893c805b00c400e802d0c162a7a016c031003a00b40158049149100b60188049139a00c44c28865005a3c643438a810da6397c53540499e260072018c86301da29a200ec049003a00c44ab8827133a27ac0778cab13dd00c6018804900ae205c4a88975029a020c20981f50a81015e024803100b2207c031885300ae133a031c04900620164550806300022192031c04900620164018808308262a843fc827b10be098c3a3801d10c20b14429837f1ace0f346c84059836a016404184130a82130c13d86ef1cc2227c85688c280b306d4031806700b22732033c2f717da019c44d802c80cf00e454f4063836a272c264828f05ee043c5f68e4f01de07e453e90cd14cd00c654a80050092274442e8063152e0a3c53d8a6d02520d8c01840638a0200744f9800510ba01244e880631542098c0338a9a80c70a3c0878b57152e04d454d90cd1f6607e41b182a114d90126024886280af09ec3fc404980c62a64024805715422a7449d806f05e62a7c0038291138608c44e281a121fe0b9c2ea85a9057e05b48668bff1f66039c603406f836a0ca434f8de12025015e00385ad062e012414885d500de2a6c7248fdb00ae24da037c04900c6218c0da8a9f000e17ac04184130b5a0c5c14885d5003a39247ed848d09821bdc353832b043e015e59889c300ae143c09c4063803a27da024c01d00922a644fb85eb010604d438c86e90826130c0da886280932a64550840f14fd0076024801d11dd00ae0038244803b00741608928803b00ac03184f912ce007454f802b09f221040fc808b1542166401c823a80c7018c4c0402b80562a62033ca9701b22a52031c01d026e2a7a015c0490055016620789be809300741458a9e8057007454f808b00562a8200ec0051e26095400e804910ba27445898a7a80933c4c21180371d6e1454161805900922a8202ccaa91cf63dcc1868e11091a14dc09582770e0d012621180371e26095400e80490dde398402c83c100c6218433c885e80c73c6c73080ef215a397c4df40598bd6063424990ad137d012678985eb084600dc20989c1097900762118037003a29b201ec5ad0aa100c60778e5f17c61b2c0fc8adb02b500b60778a6a8057103c4ba401d858e299452c8c1314ce019c1c58aa0800f00742ca85e50b26001c2978ab51bf22bd45f2802b175e092c10a8888805700742ca85e503ce05ba003c0590056001c024802b00c600c402c8007005a00f2031c0070b2a164c1c685350de500b62ca82070a0200b429b850b189630d40798baf07da000410a802f128e30845dc86c6805b00dc2c98595005a0c8c10385010aee15cc28983ab00c6156c62a4063989a30ac5d4825b042a00bc03c862d0c6a1ac431090d5016a30f48768b1a807b164c2ca8031040e01640158501000e018c2858535007a0e340388c2a80c71bcc1d98036807b00f428085950aee15cc2c985130a6a0e342ad8c39184a2ec40d3810900f100c602c802b000e00c4024caf515d6142c2ad8af8806301640158007006230ac61a850b0ab630e2018c05900561404003801d0bca00c42858c4b0de600dc1d9804904a62ebc876802f00f2018c621403180b2140400385950aee15cc2c985130a6a0e34037807100f6309401881a70d661ae47748637016e01e4592849f176101ee2ad805880e3007487a8c4d183a096c2318bf705520abc605819316a901be00e85e50092094c876806f175230f4017851700f101be2ad8bb1188a00bc03c80638212195202cc02b0a02001c00e8be517b62b5428580bd17a62fa41cb805916162f2415482af179a2d14130819308c6024c0378bd080b300745f28bdb00b20e5c01b85e30b2a17942c9807104a6251447083e707562f7a02cc01d0b2a0124891849f17a200a41b28b0a805700740158ad5000e2f6c1d080370a2a14045e983b3076e016405e801d00922e6c10c830f0c5e3ba40318b0b005e2cf4037d0ed17ad018e00e8113022a2ccc0198b7c80b300745e4802b8a2a1404003802b0ac630ac1cc803707660164024c0492245016610d801d21ea16542f28593175200bc59e8c3d21da094c092402b800e158c575400780562bbc015801d17be001c10d85950b260672015c02b003a179402c8063080609cc03782530496032456685730af617942ee860106323e0a037c06304e6100c2a685950b2600044a24063800e14542ca85770ae6164c0314059800e14542ca85770ae6164c02c80638a262ad202cc0070fce00ac00e85950af617942ee85930e5609cc1a68347005a094c12580c903de018c11b400780de0e3402c83ad15ea00ac1d3803d003a2f945d780790c5a)) (q (ReplayFast.packedGroup 6 0x3d1c2b58027080a031c25a8edf0381003600c81350e2239840ab804100be00740008003026a1c6437487110dc23c6c0ab8927129a2d3421b859900960564270800d0e16001414789d08033000400181350e223c6c004815700b20074031805f01d2249c00c894d1df603ac01d807503f2012c0ac85f519722dea03ac1350e223c6c77d87190dd21b8473081330922037a031c0090006055c1198beb060a031c862823f0095017e01b8001003a000c09a87111cc2055c02f81f902663ccc4a680c712e1017e2d881350e22055c0258f43018e0d8c031405980120004001815701b201644a681350e1e37844a08949110a24c202cd04f01d10106063804b03f207da00cc9271f760012004c0010006002450089f9081e27c2004c5b1000a010400080030c2204d438d86a702ae006445682f300b2017c004807510d62ac45ab89d105ce035c14889c517062aac090801d046a2a1203ac003026a1c6c35380191e2a00040ab804100b21c3c6f081b510f2035c80b405f908e2cbc52540598b62184401c8645018e007452b8a4b0922173c52140418006055c020891f000a244c02c8fbf1292017c48082332035017e09a870f1bc2417202cc9270b62244c09a8769123e01043888f1b02ae00e400c805903f23d0c1b18a7303f6110c2e9843317fe14cc0dc8755172101662cc82fc808300044a640038002000c4a680410006055c00080c714f203b443c40418002295c001c003123e055c2d8807500823efc1b5841f0766114c0e8404180ea121c0ab805f003a000c02c80390b6a1c4478d85b1006e39cc06c8533124e3bec1b18fe30082064203ac00302ae017c01c85b50e223c6c2d880b91e860d8c0fd405f800601640ab84b9000200e42d8845b0902017c420807501963d0c1b880d90a8e14cc1e984fb03d6162c2bf90990622040c5a480d3021a044c6ea40d3807200146588c3a8197017c05cc05902ae296c420405f8006055c02f81d314b6247a02fc45b000601640ab84b9000200e406c85470dd604340028c3b196201d448f400380b200e42da87111cc2055c00184f90171000e0ab801900b2000401c85b501ae151c38d86a70e2e189c25c85b100be27ac61d884f14ea1eec13d80cb1e2a1e742b282f9035e06cc001848d081a0fbc36284dd14be105c299897e80bf055c02c80d70072001402f8cb11059017e0028059007216d438d86a70e2e189c79384b90002006413d80cb1e2a017c17d82f91fe621d442c88b51f0e159424d84748173012c0fc8a3d0a3a0cbc002405982ae006402c80d30056012c17781f90912052c01c85b50e361a9c38b8f270e221b8478d8e61097207dc28e80eb13d209ec0658f1505f2289451e822105f606bc05c801d092e135a069c91f00b3034c01b814b02ae031c03a8489007216d438884b9003216c402c80f112020014750826d19f5016600e814b007216d438d86a70e1e378438886e11e360164210892712260cac79b81af12020ba426b4059803a046c2f68497093200e42da871b0d4e1c5c31387650842244c2b2832b05f2016208dc0390b321084312891281a7052c0ab80c700ea007400081b11f7e0ee406984951261034e01c85b50e221b846f18ae3187501d60ab8a5b02ae16c403a8481007216d438786d70002006406c85330a8e13ec0f5858b21322e443aa810302860b04142800501a606b409d8c3a80eb055c25c845b007216d438786d7000200642d881f901b214cc2a380750dd6043461d80050236034c09dc5ed04d1034e01c85b50e1e3784069882a823712e400c81db0582046a069c03901a616d2086c79d1baa36c46e88cf907f204342188d0480eb07e403a813a8173013405c413b807200147508900823716d438b8f271a6e32446cb8db11a560fec0c086590171006600c800111d1006646488bf01da237400c80c70ffd01d6242813b00e9006600c840f1105006600c87ff01da232200cc8dd11b20064015888c8033006406388be81d3031c1fb4019803221fa03ac2e9067a273a00cc8d9026a1c443708001028a14ec174829100ea00647df836b0362107c2fb811b169a03a4604411b89fa0af427582cc81d30ee400e82910baa39cc08d89cf040a2dc4279812120560b6c5a78547055a042470b88c11876306200cc0d911b216c42998019006e00040a28075204e0a44174853b0baa12240e780e9177e2e442208b7116f601bc16d8165055a13520a2c87d111e051406541658522407c5f58e631fd6415c308407380e6007206dc477003902be3038eec810f175c116827f0326174c00e85d105da052c0e6817d010e09040b2864301b60a0c05786bf09620f2414b82ab0d320fa434d82ff0d86014425d825f08c905961768193039a05f4043802b1c1605942e985d1015e045c35f82c702fe0c0a0bec5d90baa229c744817c8327176417681cd0326175c1164193848e08a40be40c59d2e0c22057c5d31bb60312015c1d50c1e12241768199032600ac52882c10d922ed40bf80ae832712247aa82c10c31063e0778dbe831b0b9c731867c830f0b9c100823117d6137a041c4870105060612d821c82df1424286806e82db36246c1845d1a25056e17385c6800f001c2384153800e06020a4c0071a59038e00380e28273001c6184137800e2642098c007059501ce00380728253001c5e24125800e) (ReplayFast.packedGroup 6 0x99c02482871dbe01f409b40738046183403940498092008a0a3c09500450516086848f0b4603ec37690b4827b108c011413998c2049c67841359d6e008a099c6670045023e047816c8243380c02b411d833e265c4724113961205c408b408f8cde04a4047410f991a361c0948d92814f03ec6c84093814e3962033caf301c5012e030810e80772b4c0f385f8801f3c4c7c18211158e003c75b8f910bc219f2007cc291f060dcc5638afd223e444c00780430b36093413b86fb066205040a78117057239240a2400f9e260de41ac8373222613b40498f83007630a483e8ac715fa051c88f850b0b52012c15482a7001e01e2025c35901be16a430c80c11c9223dc337806707b2044c025411b86e63b5c5638c290b5217642f3806107ba083c453829100f203c40b74115809619bc089c127011f365468a845d1b1d019e789835707c616a4162861900f201742928bf50b7e01c4047806705d6250a047c2c5056e045a033c525188e23344a1405d858a186478985a91d6e3b5c2ef808f1922365c09481331b16109c71883d900ce1be46b781131aa2045453984f500ba39e402c411382363242033c2c5011e32446cb81330252362c789842707b23adc08981151aa2019c6b7811b842a313a08ac3c5200d044e7d682110241023e162808f0266321c162811d1b21023e78982c51d6e023c64381130156100c6cc8adf0ab2359a089c427022636041ec8cdb12b2359c10d80b0811f3c4c76b8427058a1e4c4bb8ae70bbe023c08a811b190a323c1ec83cf18be322409a813d151604e422583bd18c6025c083810b0c7e31840198c68827b140c64982730a9d04e65458495155904d621383cf191225dc3c98eb70c3216a409a858b0b1a139c27680db0272187461484bf01d24374466815c826b144c1088acc826704d408d8133191504d609e8c9082430b143c98acc81f304d40908c86800f001c67740d381f22372062c255004502366bc81291af5020e6c28c8b0252364202dce730035012e0aa8d9a802b36340948d98800f31840948cf08003005404a805b0002020c02580048003001c04a800080b7001c04a801501a6020c00040158afa0df4011400781d6183c244908f03aa0bb474b802b02f6031426d80c900b604647838e831ce2003c00a808d20ae099c0038dc4818b03ac01180c5098e165a062c1d509120bb40bd81a50c1e136406283470c360462062d08f077e0324307848903aa136406241559b42117468c414590ae20844348873099e20a209ec1271b4504ee2008ae8806f0e9401b4135871e00da099c395006d04a61c98036824f0e5c01b4121873a00da029c053006d04761d0803682370e6401b4115872200da089c39f006d0436209803681f70dfc01b40f98a4200da078c45b088103b622d8e8c81d3116c737401d88f20072071c47b0039037e23e801c81bb11fc00e40d988de007206bc3c30039032e254801c817311cc00e40af88d2007203ac5d30039010610a804080cb083c0c340638cf2047202fc3590c39016e0d18db880b30a54071404f81de394a025c0ef01ad0106017805b03c607fa01dc5e707ba2b1c12840399a4e1714699402784ae00da011c059009e007401180b90076009c032805f009600e430884830082022c17b806280cb00e402f804f003a120403a806500c60a44025804105e63bbc4e1813d045e415c46d81bd06e21c7a020c0af0076009c0208e3f0d9e001406c8447053e0a8c1b1856d03f213fc7a085150a0e0372032c0050076009c01180b9019602bc06c8b6d0daa397c032404f80b2037c03180af00be012c0028437009e03a47288041804602e4351804081d3013c173829105e60b7409080650076009c24a8e4722090106456804081bf037c065803b004e008c05c82f700be09bc00240df815e00ec013802301720bdc093818f00090006000881081bb000455f40d98002260a06bc001147d034e00088488197000443b40b9800227fa057c00114ed01d600087ec80cb000454740638002275a013c0011585008e00080590046009c5574023800200e401140278002017c27c8ab8804721dc01389d70076008c561405f80022952013c0011fea04841828291004e007402c82eb00762b0c1608a89151e1d5c33985a10b5e0afc07c9014804f000455c8001004e2952027c001018e260a013c059004e00ec7fa813d17d608c418282eb025207a410183711e8204ba013c00100b20bac01d89d7007221dc094802680830004473403b800200e402089ff0076275c08a8001009601044ff81670076275c2d682e5009e1824148850500c900ee000803a8097000455c4041800200140208317052201644e28121007221dc0278aaf036a29dc0aa86630d4a012a02cc0011295013e00080410072252c18b80af094e181c02782910b5a17444e2815b0d9a03745c5404b965e239a020c00113ae00ee002803914ee260c6558a8e80730004250402780022b0c5578023829a2a3a00dc369057900660b18070801b02fc07d400994ba215a001c27b122100060ab80d90002194c0044001801a00040018a6d14f2103c52f400d82ae002409a8711001a001401c8cb11cc2211c7dd877d1e1a07e480d82eb199e2b5c06c817916f60b040818142801b002416080090006055c00080190036018c006401b8046005400d8021090a))) (q (q (ReplayFast.packedGroup 6 0x4fc0288a8b011e123420d8cad1b5239e404a90750075034609f8546811f23a424988d680a304fc2a38050800305d4249800080a336ac6c98539011e36a409f8051007704fc01d802f010d014604a80fb152100ee2f08df9128e01446f5803a811f145404740cf81262f1a063cc8d024e364a008c0cf002221444268f0300c502be012802101e202bc06c83e2811f00bc047407d818e01f404d80d0807b14540be8127004500e638e803d0c3900060008886804700e4011417d9806008a02ec05d0045046e08d8022801f003c011417b8002070a001c001000505e614c8022823f000408f4175800224220b8c0011c9905b60008c4682cf00046b94165998e008a0b1c681004505766da802282b7334c011415980021be20abcc6d004505565de802282a7000464a414d8002077a0a3c00120c505160008336827f1c84011413d930e008a09bcffb004504d68078022825f1e4c011412d80022b7a095c0011cb50466724802282131e3c01140ff80021bea07ec00105e103be22b802281db115401140e78c0a008a072c5a70045034e00088a8819f00044f540c580020c8205bc001051102a62928022814f14a4011409b80020a1204ac52b0045023e2e68022810f172c01140838002244a040c5bf004501d600088f880df01ec171406380221fda02dc2c5004500fe050803e80ab00044f840518002137a017c5a90045009e011802708ae367a013c027005e00c6011805d0a4a2b1c02b402f8046017429884f700ad00ae225813e804f008c0008027219a00ac6b48d731b22014407f8da507f60a141988d4d04ca37e43568c8b160619f41098d5f031a33740178d2905de008412f81410e1a3462015c02b1a9a0854645402b919e008c01390cd1b3e115401580a711ad00ae000802b014e225c45588c71eba1ff406388bc805700041428d691212029c4454027804e22240008d4d004e322c10a8960804f35340158d69004e337464582150161009e6458215117600c402a80231b3e16fc285808307ba009a02ac0d31b4500c629883011b4500ae000802b1e223372015c0231a9a367c64580b10432368c2df85310a16020c08d80278116003a00ecc330045005e01180270a2a171401c8c0302523492008c001004627ac7898a6d119209ec00882d714dd0046086854080133c4c011400180460b0c011801d084600c408680230846095400b8eb70b52007400480010056395c0548bf9020e050c00840318046001412a809514da274422688230d0e01d43698445086a29040308fdd125900760118055012a00ac43580230012108c00e825505d60004306810d006101560118423012a00140778a6d021a007417580090002183412a80319456008c30682eb002e2fe45bf80011bf204bc07e8ccb07ba039200ec023000a095401880ef003900c60158805004600c404a8a6d124224ac0a688fe803b008c04a8001006200ac402880d100e20241c088128013000416881348003008c28880c5002e304c0008009021a0254553400980463aec6098511005602a438e861d010500060118005018a304c018802b00021464004801d01de29b40a689b8803b008c0158c1310dd00260048004802f005c30c80231cae007426880cd00561bc4217842712ee0ffc7ee83d700c203b404740178046395c00e84d1019a250c609842f01561c0c0118e5709a21864066842f0156042c60982130b52050c5de8017052613f40a980b6803b008c04a8023084e00741eb8e3107b225dc01585a91d6e0ebc7ee805509e229cc037805b01ce050202ac02b1852050402a405b805601542788011029e203a02ac02b1852447c0a7880a803b008c00e8b2705d6018c1d78bca803b008c00e8c13081a00c43068af702560bcc4a3893f0be224ba00ec0230b52008c031805512ee109c018802b0c1a172429883e518820ffc0678af700b6060c04084fd0b16050c5848ae700390206011802b0c1a2bdc3758b4d000e05040a8880e80c725dc213802b07a2018468080ed025a023a02ac977084e00ac1ed868b0192380c579804b811e038a024cd4b1a9204a463b403d89e20042018c0311286015401140318046018c018803d120100c6018893100c6008a018c0230102304c0188063000a2c4c49240318046395c0248081078e04344f687931e2603ec025803100c2440c4468d9112ee08f46b38c870aae08546cc8dbd1a9500c601187931e2600c2025c023078e03ec0248081021a27b402580230f263c4c0188e5681030204015886e8103008c01580810e7e0a9440240818046304c015887500461e4c0248081078e0434789802b1cae051407d8d91096e012c407408180562162024c02300920156175860d01360c341a2404980463c4c4a0402b839a012409e8147084e008c024802b027a01541b984f71d6d015609e80568057008c09e804900aa00ac21382ed0c1a021c1a28119010201c40ba811700ae0dd41ad83590211046609e804900aa031408c86fd0b35046602a813d009200ac039c42700ad0156011860d05da0d141a58e81026e008c176860d06963b7c024813d15e20d141338287004604f40248e2d0dfa14f430682ed068a095418680551dc204640398b9901d2045209bc02305da18341a58049027a2bc402b4035991e31dc6348a8318be062c01a40498046183417683450696) (ReplayFast.packedGroup 6 0x4e40fe8b6301aa34c400a8c7d191e321c061825b0055001e008800101de0174054800718d2008c00b8127158e009c6908159042a348a003c00700220004077805d015202040068619005e002c04e8c2906e605ec88f811b022e318415b803502de049447b80d880170004077805d0022142c6498c8707f634dc284820f015200340ac842712ee2b9c63e8c8f017e096c0c5835d1dd2002c63b849f0412317c014871480170004077805d01021864017817b00ee317c1ec868b010a0f6c00e804b01161a0a003c011000203bc02e80a9001a18640178509000e1c7430e801d00ae01140ac804900360062003c00101de017400880a9022e002c09c8007004e2b1c0ac81c6801700040778053002200b41f481670016009c0188015824e00ea005c011000203bc02e8619056e05bc28582b902060414029804d01520204006842701c200dc00a808d031209841d8835d012e3ba4019803d0016127c01d402d80220004077805d0c320adc0b7850b0572041402680a90102003425a8035084e10bc0648037002a023401e8d31031209840168032806f040c082802f07ae250c03c83cf011603c40334035800203bc30c802f006d003630c8011005e0004077805d010202a40218035001a011c04e861d00be13b40604047884e117c4bb8101018900360008043006a041c00880ef00ba02a40a58619005e08ac05e8d37008e005c02b808d009225dc0ac8ae700aa00341aa8d66808f0004077805d002202a4040861900a1010e008800101de017405480810c3200bc08581bf0396010c115909300b2084409a804700a30dcc05d8942808f015c37884271d82122c06d80e90095010e008800101de0174054804706e6010a023c1bf00020044077805d0152020430c80bb020224fc062845f00a100d608b82b9022e040c0828011000203bc02e80a90102011c0bb8065213a305c1b983d506ce037c08083d90069019600080ef013a109c34580e10916012a023c00101de01740408619008e05ac0b48070808f004400080ef00ba02a4023837317ce250a023c0430002045c7038103020a03bc02e80a90102122c5f38101040e03a41f083e501ae1572021c00101de01ca00cc019009100f666c812919b5002e005812919b2436c1ed8d83009601c41de816921b900d647b8034806f015c02180b48023000407780cf002202dc213845f12ee153c5738037023a3664649800101de00f409483d91b1900f60588ce0806f0004077845f0a9e01740ac8d37081a145430c802f03fa37e410981311a62088c0f084eb0866021c61d825f09fa0d8c22186d11e361aec3778037097a130c029818b0c91006e09482151acd006664282151ac90046000802701de033c00c80110812059c00d81fd021a021a00dc8e9033e1582008c0190002004408380ef004e04e402b810b007a2f0c2a3840a80330004008810701de009c09c80570216041430c802f096a0064148801b0166010e021803c8037186400080ef00ae00bc00c829100f2004408284b5020e009c09c810b0206017404080cf020200f40348bc300860f740928b7b011601c409a809b12a603c452680e305aa006c020c1271a96356c0208d6680372a0c0438c928033004408284b50002041c07780270272015c0858103019e006400d803d06ee010c1b38034807b0004077805d004e00f40238127191e2a0c8778c5e808f365466d84bb21dd00d604a8b0901d2122c06d401b800203bc02b805d019e009c0088105096a00641b8801b021600f408381390206020430c802f0a8e01bc17180f1041a0184769807100fa03f4584807f02a2061401a80c7024e12ec6ca40198c320004077802f0dfa0adc6fc821301660994021824d01250046013800101de186400880470106015c07c80a31c5a045c032815f0b1e0064816809480330004077805d0102186408981610031028e00080ef000a00bc0758123051a3a3c51e40838156047c0aa4047800203bc02b800101de017400880810c3200bc04181170072122c0388173000203bc02e802f0c32004404181170072122c389814b008e009c01e80cf19c60d5c83482bf0256047c4e98035024e36646ca84bb010d020e00080ef00ca163c0178131014629cc2984065805e0afc13881468023050c013800101de0174040802f052204d415f843300ae03e483b82f322261bf4010902700ca00444c58443022e1b540d786a70652020a067c00101de017405b84f700ae117c38140c79ea2021c67040b7800203bc298805c814f41a4079409d800203bc02b4095822a0372049c10d1239021e0438ab0811f14c4097404f836a013a046c08d190500360948d651b120fe4006405598c6323c63e8c87064a112c02a40038006222a043c5391555007605080f6800300740004051821a009a01dc4071acd000609f803b01ca05740848087014e1784028808f1ad610640138977084e2b9c0878da707b2024c4748001158e094a049c68d1959023e01d8109014e023a028c03b0a16042201dcbfd027e00ec6d38b990126033c05b8f1d027e2e64049904115ce06ac0d48154807704fc246805101a200ec0478095004e04b40a9826702f241d455b40959516103404e8095076d027609f8aa509262ada047c159018e009a01dc13f00a22a2c047803b195a1c0c063809d015610bc013403b81a2)) (q (ReplayFast.packedGroup 4 0x4bc00785550231003e007800d000e444c0978555026d003e006800700120c5c0478089001e250a008c00d0026007c1bc801100d201b4035800d000e04bc00485d1005e440c0b8848b077600e40a2814f0e65004600f801306ea0036004800d0132029418d842f004e04343d8400d800e004418f800900ae0054006809f002e04ec0b14017802e015c00680c9019a027c00a8007001204cc2138011062e01840b1801907ca001c07385d1005e00040a480d701b202e407e817701ea041c053401980c2001c18e83170ba200bc1f2824d01b20242006c0570022001c00487790242003200bc011002a001c18e8702802b001c008800900ae04cc15c800701ce055c0048057084e0c5c00a80171286001c09785090012109c2e8802f02ca05b47c18117007e093200bc00701ce055c2e88207049201c47c183db07750056003812f0a12039c0ab800900ae109c2e8802f07fe3ed408b80a1002a081c0b28f6a802b015c004868b000e039c0ab83171f0609344a140118022015c003800901ce00bc22f8b8a8023001c097850b023100362018136800f001c076800080170084017907700b1001e0008011001a03bc02e80a9000e23a4031889511961fec069804f11a9001e008800101de01740068007021605b4088814d01fe0d04013850b0062) (ReplayFast.packedGroup 3 0x2d800101de0034003812f0022003c073815702b61bf410685d1005e01ec149802509e2002c0ee80f100c20014206800302ca004c04581410011004e03083e3015e04f40b1400980c20f5403f80e3019602b2001c005000e039c0078157025e37e400684f701360104003800f0136039c0ab8c8718fa000c07d8174800b001c00780e70022055c0ad802f041a009c5c582b900260d3408b80eb000a0034003812f0022003c073815702b61bf46fc802707b213dc0048133049a08340178b8b062e0bcc493800d06c6112474786d5051e1a9c43d88ad00e9004e09b840302c5003e0069113000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27485 : (runProg 6 (evenMask 217) (s27485,get4 s27485 0) p27485).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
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
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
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
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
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
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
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
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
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
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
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
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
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
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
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
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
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
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h56 h64 h68 h76 h83 h84 h90 h91 h99 h106 h107 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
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
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u19 := (R u83 Z917 83)
  have u27 := (R u91 Z1341 91)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u83 (R u71 (R u65 Z126 65) 71) 83)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s27485 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4925 u22 22),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z897,(R (R Z5649 u53 53) u117 117),Z897,Z897⟩,⟨(R u71 Z2012 71),(R Z6562 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3260⟩,⟨⟨Z290,(R (R (R Z5063 u22 22) u84 84) u106 106),Z290,Z290⟩,⟨Z1222,(R Z5794 u107 107),Z1222,Z1222⟩,⟨(R u126 Z2377 126),(R Z6838 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3564⟩,⟨⟨(R Z519 u27 27),(R (R (R Z5231 u22 22) u53 53) u117 117),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1578 u27 27),Z6036,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2613,(R (R Z7253 u28 28) u44 44),Z2613,Z2613⟩,Z3827⟩,⟨⟨Z704,(R (R Z5391 u50 50) u90 90),Z704,Z704⟩,⟨Z1779,(R Z6310 u28 28),Z1779,Z1779⟩,⟨(R u121 Z2956 121),(R (R Z7741 u28 28) u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4311 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4973 u50 50),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z996 u28 28),Z5682,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2069,Z6620,Z2069,Z2069⟩,Z3326⟩,⟨⟨(R u71 Z324 71),(R (R Z5109 u50 50) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5834 u53 53) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2429,(R (R (R Z6865 u44 44) u68 68) u99 99),Z2429,Z2429⟩,Z3615⟩,⟨⟨Z599,(R (R (R Z5268 u22 22) u106 106) u107 107),Z599,Z599⟩,⟨Z1603,Z6092,Z1603,Z1603⟩,⟨(R u56 Z2685 56),(R Z7401 u28 28),(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z3875⟩,⟨⟨(R u71 Z742 71),(R Z5522 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1837,Z6366,Z1837,Z1837⟩,⟨(R u57 Z3030 57),(R Z7760 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4439⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5003 u38 38) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1105,(R (R Z5718 u38 38) u107 107),Z1105,Z1105⟩,⟨(R (R Z2131 u106 106) u107 107),Z6664,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3382⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5148 u84 84) u106 106) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 (R u76 Z1426 76) 91),Z5868,(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6893,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3665⟩,⟨⟨Z646,(R (R (R Z5294 u22 22) u53 53) u117 117),Z646,Z646⟩,⟨Z1653,Z6180,Z1653,Z1653⟩,⟨(R u56 Z2834 56),Z7517,(R u56 Z2834 56),(R u56 Z2834 56)⟩,(R Z4087 u107 107)⟩,⟨⟨Z787,(R Z5552 u107 107),Z787,Z787⟩,⟨Z1899,(R Z6480 u44 44),Z1899,Z1899⟩,⟨Z3115,Z7810,Z3115,Z3115⟩,(R Z4583 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5031,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5760 u106 106) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6738 u28 28) u68 68),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3454⟩,⟨⟨(R u65 Z424 65),(R (R Z5182 u50 50) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1498,(R Z5998 u68 68),Z1498,Z1498⟩,⟨Z2507,(R Z7000 u28 28),Z2507,Z2507⟩,Z3735⟩,⟨⟨Z681,(R (R (R Z5359 u53 53) u90 90) u117 117),Z681,Z681⟩,⟨(R Z1706 u99 99),Z6232,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u56 (R u54 Z2894 54) 56),(R (R Z7648 u28 28) u44 44),(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩,(R (R Z4229 u22 22) u50 50)⟩,⟨⟨Z811,(R (R Z5594 u53 53) u117 117),Z811,Z811⟩,⟨(R Z1973 u118 118),(R Z6520 u44 44),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u126 Z3203 126),Z4667⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4930 u22 22),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5659 u38 38) u53 53) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),Z6580,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3294 126)⟩,⟨⟨Z294,(R (R (R Z5067 u22 22) u50 50) u84 84),Z294,Z294⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5805 u50 50) u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u126 Z2390 126),(R (R Z6842 u28 28) u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3570⟩,⟨⟨(R u76 Z578 76),(R (R Z5238 u22 22) u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u91 Z1584 91),Z6056,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u83 Z2643 83),(R Z7297 u28 28),(R u83 Z2643 83),(R u83 Z2643 83)⟩,Z3833⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5399 u53 53) u90 90) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1790,Z6320,Z1790,Z1790⟩,⟨(R u121 Z2960 121),(R Z7745 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4383 u106 106)⟩⟩,⟨⟨⟨Z35,(R Z4985 u50 50),Z35,Z35⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R Z5689 u53 53) u117 117),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z2078,(R Z6632 u99 99),Z2078,Z2078⟩,Z3337⟩,⟨⟨(R u71 Z331 71),(R (R Z5121 u50 50) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 (R u83 Z1372 83) 91),(R Z5841 u50 50),(R u91 (R u83 Z1372 83) 91),(R u91 (R u83 Z1372 83) 91)⟩,⟨Z2441,(R (R Z6878 u44 44) u68 68),Z2441,Z2441⟩,Z3620⟩,⟨⟨Z615,(R (R Z5275 u22 22) u106 106),Z615,Z615⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6108,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2700,(R Z7448 u28 28),Z2700,Z2700⟩,Z3883⟩,⟨⟨(R u71 Z749 71),(R (R Z5528 u53 53) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1856,Z6382,Z1856,Z1856⟩,⟨(R u121 (R u91 Z3048 91) 121),(R (R Z7764 u28 28) u44 44),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,Z4496⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5010 u38 38),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1119,(R Z5730 u38 38),Z1119,Z1119⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6680,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3388⟩,⟨⟨(R u71 Z364 71),(R (R (R (R Z5153 u53 53) u84 84) u106 106) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1447,(R Z5960 u68 68),Z1447,Z1447⟩,⟨Z2487,(R Z6897 u44 44),Z2487,Z2487⟩,Z3696⟩,⟨⟨Z651,(R (R (R Z5303 u22 22) u53 53) u117 117),Z651,Z651⟩,⟨Z1657,(R Z6196 u28 28),Z1657,Z1657⟩,⟨(R (R Z2873 u117 117) u120 120),(R Z7523 u28 28),(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩,(R Z4099 u50 50)⟩,⟨⟨Z794,(R Z5560 u50 50),Z794,Z794⟩,⟨(R Z1921 u117 117),(R Z6494 u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3119,(R Z7825 u99 99),Z3119,Z3119⟩,(R (R (R Z4607 u53 53) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5036 u50 50),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5764 u53 53) u106 106) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2322,(R (R Z6783 u28 28) u68 68),Z2322,Z2322⟩,Z3470⟩,⟨⟨Z436,(R (R (R Z5189 u53 53) u84 84) u117 117),Z436,Z436⟩,⟨(R u126 Z1536 126),(R Z6008 u68 68),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2541 121),Z7115,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3756⟩,⟨⟨Z686,(R (R (R Z5367 u38 38) u50 50) u90 90),Z686,Z686⟩,⟨Z1744,Z6252,Z1744,Z1744⟩,⟨(R u57 Z2941 57),(R Z7692 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4240 u22 22) u53 53) u117 117)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5604 u38 38) u53 53) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1977,Z6530,Z1977,Z1977⟩,(R u126 (R Z3210 u118 118) 126),(R (R Z4695 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4935 u22 22),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 (R u83 Z961 83) 91),(R (R (R Z5668 u53 53) u106 106) u117 117),(R u91 (R u83 Z961 83) 91),(R u91 (R u83 Z961 83) 91)⟩,⟨(R u56 Z2038 56),(R Z6588 u44 44),(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u7 Z305 7),(R (R Z5076 u84 84) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5813 u53 53) u107 107) u117 117),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2404,(R (R Z6846 u28 28) u68 68),Z2404,Z2404⟩,Z3595⟩,⟨⟨(R u76 Z585 76),(R Z5242 u22 22),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1589,(R Z6064 u28 28),Z1589,Z1589⟩,⟨(R u83 Z2657 83),Z7340,(R u83 Z2657 83),(R u83 Z2657 83)⟩,Z3859⟩,⟨⟨(R u7 Z720 7),(R (R Z5407 u50 50) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1821,Z6340,Z1821,Z1821⟩,⟨(R u121 Z2964 121),(R (R Z7749 u28 28) u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4399 u50 50)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4991 u38 38),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1054,(R (R Z5698 u53 53) u117 117),Z1054,Z1054⟩,⟨(R Z2082 u120 120),(R (R Z6640 u44 44) u99 99),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3353⟩,⟨⟨(R u7 Z335 7),(R (R Z5128 u84 84) u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 (R u83 Z1376 83) 91),(R (R Z5849 u53 53) u117 117),(R u91 (R u83 Z1376 83) 91),(R u91 (R u83 Z1376 83) 91)⟩,⟨(R Z2450 u107 107),Z6884,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3642⟩,⟨⟨Z625,(R (R (R (R Z5281 u22 22) u53 53) u107 107) u117 117),Z625,Z625⟩,⟨Z1638,Z6124,Z1638,Z1638⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7469 u99 99),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R Z4055 u22 22)⟩,⟨⟨Z768,(R (R (R Z5538 u38 38) u53 53) u117 117),Z768,Z768⟩,⟨(R (R Z1866 u68 68) u99 99),Z6398,(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩,⟨Z3071,(R Z7768 u28 28),Z3071,Z3071⟩,(R Z4528 u38 38)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5020 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1127 u118 118),(R (R Z5741 u38 38) u50 50),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2213 u44 44),(R Z6690 u44 44),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3424⟩,⟨⟨(R Z386 u68 68),(R (R Z5166 u50 50) u84 84),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5974 u68 68),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2498,Z6920,Z2498,Z2498⟩,Z3712⟩,⟨⟨Z657,(R Z5332 u90 90),Z657,Z657⟩,⟨(R u1 Z1666 1),(R Z6208 u99 99),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2877 u117 117),(R Z7529 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R Z4136 u84 84)⟩,⟨⟨Z798,(R (R Z5568 u53 53) u117 117),Z798,Z798⟩,⟨Z1952,Z6502,Z1952,Z1952⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7832 u99 99),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R Z4627 u50 50)⟩⟩,⟨⟨⟨Z247,(R Z5045 u50 50),Z247,Z247⟩,⟨(R u83 (R u71 Z1172 71) 83),(R (R Z5777 u50 50) u106 106),(R u83 (R u71 Z1172 71) 83),(R u83 (R u71 Z1172 71) 83)⟩,⟨Z2334,(R (R Z6789 u44 44) u68 68),Z2334,Z2334⟩,Z3512⟩,⟨⟨(R Z461 u12 12),(R (R (R Z5202 u22 22) u50 50) u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1547 u90 90),(R (R Z6016 u44 44) u68 68),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2589,(R (R Z7130 u28 28) u99 99),Z2589,Z2589⟩,Z3760⟩,⟨⟨Z693,(R (R Z5372 u38 38) u90 90),Z693,Z693⟩,⟨Z1757,(R Z6280 u44 44),Z1757,Z1757⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7696 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4275 u90 90) u106 106)⟩,⟨⟨(R u83 (R u65 Z851 65) 83),(R (R (R Z5621 u53 53) u107 107) u117 117),(R u83 (R u65 Z851 65) 83),(R u83 (R u65 Z851 65) 83)⟩,⟨(R u7 Z1987 7),(R (R Z6542 u28 28) u99 99),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3233 u61 61) u64 64),Z4731⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4948 u53 53) u90 90) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z986,(R Z5673 u107 107),Z986,Z986⟩,⟨Z2057,Z6600,Z2057,Z2057⟩,Z3321⟩,⟨⟨(R u71 Z318 71),(R (R (R (R Z5084 u53 53) u84 84) u90 90) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1280 121),(R (R Z5819 u53 53) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2417,(R Z6858 u68 68),Z2417,Z2417⟩,Z3610⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R (R (R Z5254 u22 22) u53 53) u117 117),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1594,(R Z6076 u99 99),Z1594,Z1594⟩,⟨(R u56 Z2672 56),(R Z7357 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3863⟩,⟨⟨(R u71 Z733 71),Z5509,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1828,Z6356,Z1828,Z1828⟩,⟨(R u57 Z3019 57),(R (R Z7753 u28 28) u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4415⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4995,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1073 u117 117),(R (R (R Z5711 u38 38) u50 50) u106 106),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u57 Z2091 57),(R Z6650 u99 99),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3372⟩,⟨⟨(R u7 Z339 7),(R (R Z5140 u38 38) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u91 (R u83 Z1384 83) 91),(R (R (R Z5858 u50 50) u53 53) u117 117),(R u91 (R u83 Z1384 83) 91),(R u91 (R u83 Z1384 83) 91)⟩,⟨Z2454,Z6889,Z2454,Z2454⟩,Z3651⟩,⟨⟨Z632,(R (R Z5286 u22 22) u50 50),Z632,Z632⟩,⟨Z1646,Z6164,Z1646,Z1646⟩,⟨(R u56 Z2830 56),(R Z7502 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z4075⟩,⟨⟨(R Z779 u12 12),(R (R Z5545 u50 50) u106 106),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1871,Z6464,Z1871,Z1871⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7798 u99 99),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4559 u106 106)⟩⟩,⟨⟨⟨Z164,(R (R (R Z5025 u53 53) u107 107) u117 117),Z164,Z164⟩,⟨(R u7 Z1137 7),(R (R Z5753 u106 106) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6708,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3430⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5174 u53 53) u84 84) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1490,(R (R Z5990 u28 28) u68 68),Z1490,Z1490⟩,⟨Z2503,(R Z6993 u28 28),Z2503,Z2503⟩,Z3718⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5348 u53 53) u90 90) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R Z6218 u44 44),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2885 56),Z7641,(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R Z4199 u22 22)⟩,⟨⟨(R u76 Z802 76),(R (R Z5583 u53 53) u117 117),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1963,Z6512,Z1963,Z1963⟩,(R u126 Z3198 126),Z4643⟩⟩,⟨⟨⟨Z286,(R (R Z5053 u53 53) u117 117),Z286,Z286⟩,⟨(R u56 Z1191 56),(R (R (R Z5785 u53 53) u106 106) u117 117),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2344,(R Z6805 u68 68),Z2344,Z2344⟩,Z3546⟩,⟨⟨Z493,(R Z5222 u22 22),Z493,Z493⟩,⟨Z1562,(R Z6026 u68 68),Z1562,Z1562⟩,⟨(R Z2607 u118 118),Z7172,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3773⟩,⟨⟨Z700,(R (R (R Z5384 u50 50) u90 90) u107 107),Z700,Z700⟩,⟨(R Z1762 u106 106),Z6296,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 Z2952 121),(R Z7733 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R (R Z4297 u53 53) u90 90) u117 117)⟩,⟨⟨Z864,(R (R Z5634 u53 53) u117 117),Z864,Z864⟩,⟨(R u7 Z1995 7),(R Z6552 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3247,(R Z4913 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4926 u22 22) u38 38),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z909,(R (R Z5653 u38 38) u106 106),Z909,Z909⟩,⟨(R u71 Z2013 71),(R Z6568 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3263⟩,⟨⟨Z291,(R (R (R Z5064 u22 22) u84 84) u107 107),Z291,Z291⟩,⟨(R Z1229 u84 84),(R Z5795 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2382 126),(R (R Z6839 u28 28) u68 68),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3566⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R Z5235 u22 22),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R Z1579 u27 27),Z6040,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2619,(R Z7256 u28 28),Z2619,Z2619⟩,Z3829⟩,⟨⟨Z705,(R (R (R Z5393 u53 53) u90 90) u117 117),Z705,Z705⟩,⟨Z1787,(R Z6312 u28 28),Z1787,Z1787⟩,⟨(R u121 Z2957 121),(R Z7742 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4371⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4975 u53 53) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R (R Z5683 u53 53) u117 117),Z1023,Z1023⟩,⟨Z2071,Z6622,Z2071,Z2071⟩,Z3328⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5111 u53 53) u84 84) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5837,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2430,(R (R Z6867 u68 68) u99 99),Z2430,Z2430⟩,Z3616⟩,⟨⟨Z605,(R (R (R Z5271 u22 22) u50 50) u106 106),Z605,Z605⟩,⟨Z1606,Z6094,Z1606,Z1606⟩,⟨Z2686,(R Z7434 u28 28),Z2686,Z2686⟩,Z3880⟩,⟨⟨(R u71 Z745 71),Z5524,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1839 u44 44),Z6368,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u57 Z3032 57),(R Z7761 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4455 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5006 u38 38) u50 50),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,(R (R (R (R Z5721 u38 38) u53 53) u107 107) u117 117),Z1108,Z1108⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6666,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3384⟩,⟨⟨(R u7 Z344 7),(R (R Z5149 u84 84) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1427 91),(R (R Z5871 u53 53) u117 117),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6894 u99 99),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3670⟩,⟨⟨Z647,(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),Z647,Z647⟩,⟨Z1654,Z6188,Z1654,Z1654⟩,⟨Z2868,(R Z7518 u44 44),Z2868,Z2868⟩,(R Z4088 u107 107)⟩,⟨⟨Z788,(R (R (R Z5555 u53 53) u107 107) u117 117),Z788,Z788⟩,⟨Z1902,Z6484,Z1902,Z1902⟩,⟨Z3116,(R Z7812 u44 44),Z3116,Z3116⟩,(R Z4587 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5032 u53 53) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5761 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6754 u28 28) u68 68),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3456⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5183 u53 53) u84 84) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1499,(R Z6000 u68 68),Z1499,Z1499⟩,⟨(R u57 Z2522 57),(R Z7058 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3737⟩,⟨⟨Z682,(R Z5361 u90 90),Z682,Z682⟩,⟨Z1712,Z6236,Z1712,Z1712⟩,⟨(R u56 Z2897 56),(R Z7649 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩,(R (R Z4231 u22 22) u50 50)⟩,⟨⟨(R u1 Z817 1),(R (R Z5598 u38 38) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1974 u118 118),Z6524,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u126 Z3205 126),Z4671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4931 u22 22) u50 50),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5661 u38 38),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z2024 u99 99),Z6582,(R Z2024 u99 99),(R Z2024 u99 99)⟩,(R u126 Z3302 126)⟩,⟨⟨Z295,(R (R Z5068 u22 22) u84 84),Z295,Z295⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5807 u53 53) u107 107) u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u126 Z2394 126),(R (R Z6843 u28 28) u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3589⟩,⟨⟨(R u76 Z579 76),(R Z5239 u22 22),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u91 Z1585 91),Z6058,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u83 Z2646 83),(R Z7333 u28 28),(R u83 Z2646 83),(R u83 Z2646 83)⟩,Z3835⟩,⟨⟨(R u7 Z714 7),(R Z5402 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1791,(R Z6324 u99 99),Z1791,Z1791⟩,⟨(R u121 Z2961 121),(R Z7746 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4387 u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4986,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1047 u22 22) u53 53),Z5692,(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R Z2079 u120 120),(R Z6634 u99 99),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3341⟩,⟨⟨(R u71 Z332 71),(R Z5122 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1373 91),(R (R Z5843 u53 53) u117 117),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2443,(R (R Z6879 u44 44) u68 68),Z2443,Z2443⟩,Z3632⟩,⟨⟨Z618,(R (R Z5276 u22 22) u106 106),Z618,Z618⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6110,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2706,(R Z7451 u28 28),Z2706,Z2706⟩,Z3884⟩,⟨⟨(R u71 Z751 71),Z5531,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1858,(R Z6386 u44 44),Z1858,Z1858⟩,⟨(R u121 Z3055 121),(R (R Z7765 u28 28) u44 44),(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4511⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z5012 u106 106) u107 107),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z1124 u118 118),(R (R (R Z5734 u38 38) u53 53) u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2207,Z6682,Z2207,Z2207⟩,Z3390⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5159 u50 50) u84 84) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1461,(R Z5964 u68 68),Z1461,Z1461⟩,⟨Z2489,Z6898,Z2489,Z2489⟩,Z3707⟩,⟨⟨Z652,(R (R (R Z5308 u22 22) u53 53) u117 117),Z652,Z652⟩,⟨Z1658,Z6198,Z1658,Z1658⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R Z7524 u28 28) u99 99),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R (R Z4107 u53 53) u117 117)⟩,⟨⟨(R u76 Z795 76),(R (R Z5562 u53 53) u117 117),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1922 u117 117),(R Z6496 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3120,(R (R Z7827 u44 44) u99 99),Z3120,Z3120⟩,(R Z4615 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5038 u53 53) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u83 (R u71 Z1167 71) 83),(R Z5766 u106 106),(R u83 (R u71 Z1167 71) 83),(R u83 (R u71 Z1167 71) 83)⟩,⟨Z2325,(R Z6785 u68 68),Z2325,Z2325⟩,Z3471⟩,⟨⟨Z440,(R (R Z5196 u22 22) u90 90),Z440,Z440⟩,⟨(R u126 Z1541 126),(R Z6010 u68 68),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2542 121),(R Z7118 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3757⟩,⟨⟨Z687,(R (R Z5368 u38 38) u90 90),Z687,Z687⟩,⟨Z1750,(R Z6256 u28 28),Z1750,Z1750⟩,⟨(R u57 Z2945 57),(R (R Z7693 u28 28) u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4251 u22 22)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5613 u53 53) u106 106) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1981 7),Z6532,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3211,(R (R Z4715 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4936 u22 22),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u83 (R Z966 u67 67) 83) u84 84),(R Z5670 u106 106),(R (R u83 (R Z966 u67 67) 83) u84 84),(R (R u83 (R Z966 u67 67) 83) u84 84)⟩,⟨(R u56 Z2047 56),Z6592,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3317⟩,⟨⟨(R u7 Z306 7),(R (R Z5080 u84 84) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5816 u107 107),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2407,(R (R Z6847 u28 28) u68 68),Z2407,Z2407⟩,Z3596⟩,⟨⟨(R u76 Z588 76),(R (R (R Z5243 u22 22) u53 53) u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u91 Z1590 91),Z6068,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2660 u99 99),(R Z7354 u28 28),(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3860⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5408 u53 53) u90 90) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1822,Z6342,Z1822,Z1822⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R (R Z7750 u28 28) u44 44) u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4405 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4992 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1060,(R (R Z5703 u53 53) u117 117),Z1060,Z1060⟩,⟨Z2083,(R Z6644 u99 99),Z2083,Z2083⟩,Z3355⟩,⟨⟨(R u7 Z336 7),(R (R Z5132 u50 50) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 (R u83 Z1378 83) 91),Z5852,(R u91 (R u83 Z1378 83) 91),(R u91 (R u83 Z1378 83) 91)⟩,⟨Z2451,Z6885,Z2451,Z2451⟩,Z3644⟩,⟨⟨Z628,(R (R Z5283 u22 22) u107 107),Z628,Z628⟩,⟨Z1640,Z6126,Z1640,Z1640⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z7470 u44 44) u99 99),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z4056 u22 22)⟩,⟨⟨Z772,(R Z5541 u38 38),Z772,Z772⟩,⟨(R (R Z1867 u68 68) u99 99),Z6452,(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7772 u44 44),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,(R (R Z4531 u38 38) u50 50)⟩⟩,⟨⟨⟨Z160,(R Z5021 u107 107),Z160,Z160⟩,⟨(R Z1128 u118 118),(R (R (R Z5743 u38 38) u53 53) u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u76 Z2286 76),(R Z6694 u44 44),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3425⟩,⟨⟨Z387,(R (R (R Z5168 u53 53) u84 84) u117 117),Z387,Z387⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5984 u68 68),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2499,(R Z6922 u28 28),Z2499,Z2499⟩,Z3713⟩,⟨⟨Z663,(R (R (R Z5336 u53 53) u90 90) u117 117),Z663,Z663⟩,⟨(R u1 Z1669 1),Z6212,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u56 (R u54 Z2879 54) 56),(R Z7530 u28 28),(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩,(R (R Z4165 u50 50) u84 84)⟩,⟨⟨Z799,Z5571,Z799,Z799⟩,⟨Z1954,(R Z6506 u99 99),Z1954,Z1954⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7844 u44 44),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4628 u50 50)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z5046 u50 50),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u83 (R u71 Z1174 71) 83),(R (R Z5778 u50 50) u106 106),(R u83 (R u71 Z1174 71) 83),(R u83 (R u71 Z1174 71) 83)⟩,⟨Z2336,(R Z6791 u68 68),Z2336,Z2336⟩,Z3519⟩,⟨⟨(R u76 Z467 76),(R (R Z5203 u22 22) u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1553,(R Z6020 u68 68),Z1553,Z1553⟩,⟨Z2590,(R Z7132 u28 28),Z2590,Z2590⟩,Z3762⟩,⟨⟨Z695,(R (R (R (R Z5378 u53 53) u90 90) u106 106) u117 117),Z695,Z695⟩,⟨(R Z1759 u106 106),Z6284,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u121 Z2949 121),(R Z7727 u44 44),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4279 u90 90) u107 107)⟩,⟨⟨(R u83 (R u65 Z853 65) 83),Z5625,(R u83 (R u65 Z853 65) 83),(R u83 (R u65 Z853 65) 83)⟩,⟨(R u7 Z1990 7),(R (R Z6544 u28 28) u99 99),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3234 u61 61) u64 64),(R Z4907 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4967,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z989,(R (R (R Z5676 u53 53) u107 107) u117 117),Z989,Z989⟩,⟨Z2058,(R Z6602 u99 99),Z2058,Z2058⟩,Z3322⟩,⟨⟨(R u71 Z320 71),(R Z5102 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1296,Z5821,Z1296,Z1296⟩,⟨Z2418,(R (R Z6859 u44 44) u68 68),Z2418,Z2418⟩,Z3611⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R (R Z5260 u22 22) u38 38),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1595,Z6082,Z1595,Z1595⟩,⟨(R u56 Z2673 56),(R Z7359 u28 28),(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3864⟩,⟨⟨(R u71 Z736 71),(R Z5511 u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1830,Z6358,Z1830,Z1830⟩,⟨(R u57 Z3020 57),(R Z7754 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4419⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4997,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1074 u117 117),(R (R Z5712 u38 38) u106 106),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u57 Z2095 57),(R Z6652 u99 99),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3373⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5142 u38 38) u50 50) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z1386 91),(R (R (R Z5859 u50 50) u53 53) u117 117),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2463,Z6890,Z2463,Z2463⟩,Z3656⟩,⟨⟨Z635,(R (R (R Z5288 u22 22) u53 53) u117 117),Z635,Z635⟩,⟨Z1649,Z6172,Z1649,Z1649⟩,⟨(R u56 Z2831 56),(R Z7512 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩,(R Z4079 u38 38)⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5547 u53 53) u106 106) u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z6468 u99 99),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨Z3102,(R (R Z7799 u44 44) u99 99),Z3102,Z3102⟩,(R (R (R Z4573 u53 53) u106 106) u117 117)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5028 u107 107),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u7 Z1139 7),(R (R Z5754 u106 106) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2295,Z6710,Z2295,Z2295⟩,Z3443⟩,⟨⟨(R u65 Z418 65),(R (R Z5178 u50 50) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1495,(R (R Z5992 u28 28) u68 68),Z1495,Z1495⟩,⟨Z2504,(R (R Z6994 u28 28) u99 99),Z2504,Z2504⟩,Z3719⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5352 u38 38) u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1695 65),(R Z6220 u44 44),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 Z2888 56),(R (R Z7645 u28 28) u99 99),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R Z4203 u22 22)⟩,⟨⟨(R u76 Z803 76),(R Z5587 u38 38),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1965,Z6514,Z1965,Z1965⟩,(R u126 Z3199 126),Z4647⟩⟩,⟨⟨⟨Z287,(R (R Z5059 u22 22) u84 84),Z287,Z287⟩,⟨(R u56 Z1200 56),(R Z5789 u107 107),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2345,(R (R Z6819 u28 28) u68 68),Z2345,Z2345⟩,Z3547⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z5223 u22 22),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1563,(R Z6028 u68 68),Z1563,Z1563⟩,⟨(R Z2608 u118 118),(R Z7205 u28 28),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3789⟩,⟨⟨Z701,(R (R (R (R Z5386 u53 53) u90 90) u107 107) u117 117),Z701,Z701⟩,⟨(R Z1763 u106 106),Z6304,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 Z2953 121),(R (R Z7734 u28 28) u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R (R Z4299 u53 53) u90 90) u117 117)⟩,⟨⟨Z866,(R (R (R Z5639 u50 50) u53 53) u117 117),Z866,Z866⟩,⟨(R u7 Z1996 7),(R (R Z6554 u28 28) u44 44),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3257,(R (R Z4915 u50 50) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4927 u22 22) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5655 u38 38),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),Z6572,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3291 126)⟩,⟨⟨Z292,(R (R Z5065 u22 22) u84 84),Z292,Z292⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5798 u53 53) u107 107) u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u126 Z2384 126),(R (R Z6840 u28 28) u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3568⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R (R Z5236 u22 22) u38 38),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u91 Z1580 91),Z6044,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2634,Z7292,Z2634,Z2634⟩,Z3830⟩,⟨⟨(R u7 Z707 7),(R Z5395 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1788,Z6314,Z1788,Z1788⟩,⟨(R u121 Z2958 121),(R Z7743 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4375⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4979,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1034,Z5686,Z1034,Z1034⟩,⟨Z2074,Z6626,Z2074,Z2074⟩,Z3333⟩,⟨⟨(R u71 Z326 71),(R Z5114 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1368 91),(R Z5838 u50 50),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2435,(R (R Z6874 u44 44) u68 68),Z2435,Z2435⟩,Z3618⟩,⟨⟨Z606,(R (R Z5272 u22 22) u106 106),Z606,Z606⟩,⟨Z1614,Z6098,Z1614,Z1614⟩,⟨Z2694,(R Z7445 u28 28),Z2694,Z2694⟩,Z3881⟩,⟨⟨(R u71 Z746 71),Z5525,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1844 u44 44),Z6370,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u121 Z3045 121),(R Z7762 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4467⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5007 u38 38),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1113,(R (R Z5726 u38 38) u50 50),Z1113,Z1113⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6670,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3385⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5151 u50 50) u84 84) u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R Z5954 u68 68),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨Z2484,Z6895,Z2484,Z2484⟩,Z3689⟩,⟨⟨Z649,(R (R Z5301 u22 22) u50 50),Z649,Z649⟩,⟨Z1655,Z6190,Z1655,Z1655⟩,⟨Z2869,Z7520,Z2869,Z2869⟩,Z4091⟩,⟨⟨(R u76 Z790 76),(R Z5558 u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1919,Z6488,Z1919,Z1919⟩,⟨Z3117,(R Z7814 u44 44),Z3117,Z3117⟩,(R Z4591 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5034,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u83 (R u71 Z1161 71) 83),(R (R Z5762 u50 50) u106 106),(R u83 (R u71 Z1161 71) 83),(R u83 (R u71 Z1161 71) 83)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6757 u68 68) u99 99),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3458⟩,⟨⟨(R u65 Z430 65),(R Z5186 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1530 126),(R (R Z6002 u68 68) u99 99),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2530 u50 50) u53 53),(R Z7072 u28 28),(R (R Z2530 u50 50) u53 53),(R (R Z2530 u50 50) u53 53)⟩,Z3741⟩,⟨⟨Z683,(R (R (R Z5364 u38 38) u90 90) u107 107),Z683,Z683⟩,⟨(R (R Z1735 u38 38) u50 50),Z6240,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z7689 u28 28),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩,(R (R (R Z4237 u22 22) u53 53) u117 117)⟩,⟨⟨(R u1 Z821 1),(R (R Z5602 u38 38) u50 50),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1975 u118 118),Z6526,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u126 Z3206 126),(R (R (R Z4679 u50 50) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4932 u22 22),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 (R u83 Z954 83) 91),(R Z5664 u106 106),(R u91 (R u83 Z954 83) 91),(R u91 (R u83 Z954 83) 91)⟩,⟨Z2030,Z6584,Z2030,Z2030⟩,(R u126 Z3303 126)⟩,⟨⟨Z296,(R (R (R (R Z5069 u22 22) u53 53) u84 84) u117 117),Z296,Z296⟩,⟨Z1235,(R Z5810 u107 107),Z1235,Z1235⟩,⟨Z2401,(R (R (R Z6844 u28 28) u44 44) u68 68),Z2401,Z2401⟩,Z3591⟩,⟨⟨(R u76 Z582 76),(R Z5240 u22 22),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u91 Z1586 91),Z6060,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u83 Z2648 83),Z7338,(R u83 Z2648 83),(R u83 Z2648 83)⟩,Z3854⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z5404 u50 50) u53 53) u90 90) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1818,Z6328,Z1818,Z1818⟩,⟨(R u121 Z2962 121),(R Z7747 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4391⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4987 u53 53) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1049 u53 53),(R (R (R Z5694 u50 50) u53 53) u117 117),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z2080 u120 120),(R Z6636 u99 99),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3351⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z5123 u53 53) u84 84) u117 117),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u91 Z1374 91),Z5846,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2448 u107 107),(R (R Z6880 u44 44) u68 68),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3633⟩,⟨⟨Z620,(R (R Z5278 u22 22) u107 107),Z620,Z620⟩,⟨Z1635,Z6112,Z1635,Z1635⟩,⟨(R Z2713 u120 120),(R Z7461 u99 99),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3885⟩,⟨⟨Z754,(R (R Z5532 u38 38) u106 106),Z754,Z754⟩,⟨Z1861,Z6392,Z1861,Z1861⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z7766 u28 28),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩,(R (R Z4519 u38 38) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5016 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1125 u118 118),(R Z5736 u38 38),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2210 u44 44),Z6686,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3415⟩,⟨⟨(R u71 Z369 71),(R (R Z5160 u84 84) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5968 u68 68),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2491,Z6899,Z2491,Z2491⟩,Z3708⟩,⟨⟨Z653,(R (R (R Z5309 u22 22) u53 53) u117 117),Z653,Z653⟩,⟨Z1659,Z6200,Z1659,Z1659⟩,⟨(R (R Z2875 u117 117) u120 120),(R Z7526 u28 28),(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩,Z4119⟩,⟨⟨(R u76 Z796 76),Z5564,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1923 u117 117),Z6498,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3121,(R (R Z7828 u44 44) u99 99),Z3121,Z3121⟩,(R Z4619 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5041,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5770 u53 53) u106 106) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2328,(R (R Z6786 u68 68) u99 99),Z2328,Z2328⟩,Z3472⟩,⟨⟨Z450,(R (R (R Z5199 u22 22) u90 90) u107 107),Z450,Z450⟩,⟨(R u126 Z1542 126),(R Z6012 u68 68),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2547 121),Z7126,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3758⟩,⟨⟨Z691,(R (R (R (R Z5369 u38 38) u53 53) u90 90) u117 117),Z691,Z691⟩,⟨Z1751,Z6260,Z1751,Z1751⟩,⟨(R u57 Z2946 57),(R Z7694 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4263 u90 90)⟩,⟨⟨(R u65 Z847 65),(R Z5616 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1984 7),(R Z6536 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3231,(R (R Z4716 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4940 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z982,(R Z5671 u106 106),Z982,Z982⟩,⟨(R u56 Z2049 56),Z6594,(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z3318⟩,⟨⟨(R u7 Z308 7),(R (R (R Z5082 u50 50) u84 84) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5817 u50 50),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2413,(R (R Z6852 u44 44) u68 68),Z2413,Z2413⟩,Z3606⟩,⟨⟨(R u76 Z591 76),(R (R Z5248 u22 22) u106 106),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u91 Z1591 91),Z6072,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2666,(R (R Z7355 u28 28) u99 99),Z2666,Z2666⟩,Z3861⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5413 u53 53) u90 90) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1824,Z6344,Z1824,Z1824⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7751 u28 28) u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4407 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4993 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1070,(R (R Z5704 u53 53) u117 117),Z1070,Z1070⟩,⟨(R u57 Z2086 57),(R Z6646 u99 99),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3357⟩,⟨⟨(R u7 Z337 7),(R Z5133 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1379 91),(R Z5855 u50 50),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2452 u107 107),Z6886,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3645⟩,⟨⟨Z629,(R (R Z5284 u22 22) u107 107),Z629,Z629⟩,⟨Z1642,Z6134,Z1642,Z1642⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7472 u99 99),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z4067⟩,⟨⟨Z774,(R (R Z5542 u106 106) u107 107),Z774,Z774⟩,⟨(R (R Z1868 u68 68) u99 99),(R Z6456 u28 28),(R (R Z1868 u68 68) u99 99),(R (R Z1868 u68 68) u99 99)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7778 u44 44) u99 99),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R (R (R Z4539 u38 38) u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5022 u107 107),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1129,(R (R (R Z5748 u38 38) u53 53) u117 117),Z1129,Z1129⟩,⟨(R u76 Z2287 76),(R Z6698 u44 44),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3427⟩,⟨⟨(R u1 Z389 1),(R (R Z5172 u50 50) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1481,(R Z5986 u68 68),Z1481,Z1481⟩,⟨Z2501,(R Z6936 u28 28),Z2501,Z2501⟩,Z3715⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5340 u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),Z6214,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 (R u54 Z2881 54) 56),Z7566,(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩,(R (R Z4167 u50 50) u84 84)⟩,⟨⟨Z800,(R (R (R Z5573 u50 50) u53 53) u117 117),Z800,Z800⟩,⟨Z1957,(R Z6508 u99 99),Z1957,Z1957⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7851 u44 44),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R Z4635 u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z5047 u53 53) u117 117),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u71 Z1175 71),(R (R (R Z5779 u53 53) u106 106) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2339,(R Z6795 u68 68),Z2339,Z2339⟩,Z3522⟩,⟨⟨(R u76 Z477 76),(R (R (R (R Z5204 u22 22) u53 53) u90 90) u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1555,(R Z6022 u68 68),Z1555,Z1555⟩,⟨Z2596,(R Z7163 u44 44),Z2596,Z2596⟩,Z3763⟩,⟨⟨Z696,(R (R Z5382 u90 90) u107 107),Z696,Z696⟩,⟨(R Z1760 u106 106),Z6292,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 Z2950 121),(R Z7728 u44 44),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4283 u90 90)⟩,⟨⟨(R u65 Z854 65),(R Z5626 u50 50),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1992 7),(R Z6548 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3243,(R Z4909 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4968 u38 38),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z992 u19 19) u28 28),(R Z5679 u107 107),(R (R Z992 u19 19) u28 28),(R (R Z992 u19 19) u28 28)⟩,⟨Z2061,Z6610,Z2061,Z2061⟩,Z3324⟩,⟨⟨(R u71 Z321 71),(R (R Z5105 u84 84) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5824 u50 50) u53 53) u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2423,(R Z6861 u68 68),Z2423,Z2423⟩,Z3613⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R (R Z5261 u22 22) u38 38),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R u91 Z1597 91),Z6084,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u56 Z2683 56),(R Z7378 u99 99),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3866⟩,⟨⟨(R u71 Z739 71),Z5513,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1831,(R Z6362 u28 28),Z1831,Z1831⟩,⟨(R u57 Z3021 57),(R (R Z7755 u28 28) u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4420⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4998 u53 53) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1075 u117 117),(R (R (R (R Z5713 u38 38) u53 53) u106 106) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u121 Z2126 121),Z6654,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3375⟩,⟨⟨(R u7 Z341 7),(R (R Z5143 u38 38) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 (R u83 Z1387 83) 91),(R Z5862 u50 50),(R u91 (R u83 Z1387 83) 91),(R u91 (R u83 Z1387 83) 91)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6891 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3661⟩,⟨⟨Z641,(R Z5290 u22 22),Z641,Z641⟩,⟨Z1650,Z6176,Z1650,Z1650⟩,⟨(R u56 Z2832 56),Z7514,(R u56 Z2832 56),(R u56 Z2832 56)⟩,(R Z4083 u106 106)⟩,⟨⟨(R Z783 u12 12),(R Z5550 u106 106),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1897 u53 53),Z6472,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3103,(R Z7801 u99 99),Z3103,Z3103⟩,(R (R (R Z4575 u53 53) u106 106) u117 117)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z5029,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1143 7),(R (R (R Z5755 u50 50) u106 106) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2310,(R Z6713 u68 68),Z2310,Z2310⟩,Z3451⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z5179 u50 50) u53 53) u84 84) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1496,(R Z5994 u68 68),Z1496,Z1496⟩,⟨Z2505,(R Z6996 u28 28),Z2505,Z2505⟩,Z3722⟩,⟨⟨Z679,(R Z5355 u90 90),Z679,Z679⟩,⟨(R u65 Z1703 65),Z6224,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 (R u54 Z2890 54) 56),(R Z7646 u28 28),(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩,(R (R Z4219 u22 22) u107 107)⟩,⟨⟨Z804,(R Z5588 u106 106),Z804,Z804⟩,⟨Z1968,Z6516,Z1968,Z1968⟩,(R u126 Z3200 126),Z4648⟩⟩,⟨⟨⟨Z288,(R (R Z5060 u22 22) u84 84),Z288,Z288⟩,⟨(R Z1203 u22 22),(R (R Z5790 u50 50) u107 107),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2346,(R (R Z6829 u28 28) u68 68),Z2346,Z2346⟩,Z3550⟩,⟨⟨(R Z515 u12 12),(R (R Z5224 u22 22) u38 38),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1574 u27 27),Z6030,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2611 u118 118),(R Z7238 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3823⟩,⟨⟨Z702,(R (R Z5389 u90 90) u107 107),Z702,Z702⟩,⟨(R Z1764 u106 106),Z6306,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 Z2954 121),(R Z7735 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4300 u53 53) u90 90) u117 117)⟩,⟨⟨Z878,(R Z5641 u50 50),Z878,Z878⟩,⟨(R u7 Z1997 7),(R (R Z6556 u28 28) u44 44),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3258,(R Z4916 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4928 u22 22) u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5658 u38 38),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2019 71),(R Z6576 u99 99),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3293 126)⟩,⟨⟨Z293,(R (R Z5066 u22 22) u84 84),Z293,Z293⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R (R Z5803 u50 50) u53 53) u107 107) u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u126 Z2388 126),(R (R (R Z6841 u28 28) u68 68) u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3569⟩,⟨⟨(R u76 Z576 76),(R (R Z5237 u22 22) u106 106),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1583,Z6046,Z1583,Z1583⟩,⟨(R Z2635 u19 19),Z7295,(R Z2635 u19 19),(R Z2635 u19 19)⟩,Z3831⟩,⟨⟨(R u7 Z710 7),(R Z5396 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1789,Z6316,Z1789,Z1789⟩,⟨(R u121 Z2959 121),(R (R Z7744 u28 28) u44 44),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4379 u38 38)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4983,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1044 u22 22),Z5688,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2077 u120 120),Z6628,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3335⟩,⟨⟨(R u71 Z330 71),(R Z5115 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 (R u83 Z1369 83) 91),(R (R (R Z5839 u50 50) u53 53) u117 117),(R u91 (R u83 Z1369 83) 91),(R u91 (R u83 Z1369 83) 91)⟩,⟨Z2437,(R Z6876 u68 68),Z2437,Z2437⟩,Z3619⟩,⟨⟨Z609,(R (R (R (R Z5273 u22 22) u53 53) u106 106) u117 117),Z609,Z609⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6100,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2695,(R (R Z7446 u28 28) u99 99),Z2695,Z2695⟩,Z3882⟩,⟨⟨(R u71 Z748 71),Z5527,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1855,(R Z6376 u99 99),Z1855,Z1855⟩,⟨(R u121 Z3046 121),(R (R Z7763 u28 28) u44 44),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4483⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5008 u38 38) u53 53) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,(R (R (R Z5728 u38 38) u53 53) u117 117),Z1114,Z1114⟩,⟨(R (R Z2161 u46 46) u58 58),Z6672,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3386⟩,⟨⟨(R u71 Z363 71),(R (R Z5152 u84 84) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u76 Z1439 76),(R Z5956 u68 68),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2485,Z6896,Z2485,Z2485⟩,Z3691⟩,⟨⟨Z650,(R (R Z5302 u22 22) u50 50),Z650,Z650⟩,⟨Z1656,Z6192,Z1656,Z1656⟩,⟨(R (R Z2872 u117 117) u120 120),Z7521,(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩,Z4092⟩,⟨⟨(R u76 Z791 76),Z5559,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1920 u117 117),Z6492,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3118,(R (R Z7823 u44 44) u99 99),Z3118,Z3118⟩,(R Z4595 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5035,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5763 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2321 u61 61),(R (R Z6769 u28 28) u68 68),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3469⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5188 u53 53) u84 84) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1535 126),(R (R Z6004 u68 68) u99 99),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2535 121),(R Z7085 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3754⟩,⟨⟨Z684,(R (R Z5365 u38 38) u90 90),Z684,Z684⟩,⟨Z1741,Z6248,Z1741,Z1741⟩,⟨(R u57 Z2940 57),(R (R Z7690 u28 28) u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4239 u22 22) u53 53) u117 117)⟩,⟨⟨(R u83 (R u65 Z840 65) 83),(R Z5603 u38 38),(R u83 (R u65 Z840 65) 83),(R u83 (R u65 Z840 65) 83)⟩,⟨(R Z1976 u118 118),Z6528,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u126 Z3209 126),(R (R (R Z4680 u50 50) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4933 u22 22) u53 53) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 (R u83 Z958 83) 91),(R Z5667 u106 106),(R u91 (R u83 Z958 83) 91),(R u91 (R u83 Z958 83) 91)⟩,⟨Z2035,(R Z6586 u44 44),Z2035,Z2035⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z302 7),(R (R Z5072 u22 22) u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u57 Z1242 57),(R (R (R Z5812 u53 53) u107 107) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2402,(R (R Z6845 u28 28) u68 68),Z2402,Z2402⟩,Z3593⟩,⟨⟨(R u76 Z584 76),(R (R Z5241 u22 22) u50 50),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1588,(R Z6062 u28 28),Z1588,Z1588⟩,⟨(R u83 Z2652 83),(R Z7339 u44 44),(R u83 Z2652 83),(R u83 Z2652 83)⟩,Z3858⟩,⟨⟨(R u7 Z719 7),(R (R Z5406 u50 50) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1819,Z6332,Z1819,Z1819⟩,⟨(R u121 Z2963 121),(R (R Z7748 u28 28) u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4392⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4990,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1051,(R Z5696 u50 50),Z1051,Z1051⟩,⟨(R Z2081 u120 120),(R (R Z6638 u44 44) u99 99),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3352⟩,⟨⟨Z334,(R (R Z5127 u38 38) u84 84),Z334,Z334⟩,⟨(R u91 (R u83 Z1375 83) 91),(R (R Z5848 u53 53) u117 117),(R u91 (R u83 Z1375 83) 91),(R u91 (R u83 Z1375 83) 91)⟩,⟨(R Z2449 u107 107),(R Z6883 u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3635⟩,⟨⟨Z621,(R (R (R Z5279 u22 22) u50 50) u107 107),Z621,Z621⟩,⟨Z1637,Z6116,Z1637,Z1637⟩,⟨(R (R Z2714 u84 84) u120 120),Z7466,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3886⟩,⟨⟨Z758,(R Z5534 u38 38),Z758,Z758⟩,⟨(R Z1865 u99 99),Z6394,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7767 u28 28),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,(R Z4523 u38 38)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5017 u53 53) u106 106) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1126 u118 118),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2212 u44 44),Z6688,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3422⟩,⟨⟨(R u71 Z370 71),(R (R (R (R Z5161 u53 53) u84 84) u107 107) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5972 u68 68),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2497,Z6900,Z2497,Z2497⟩,Z3710⟩,⟨⟨Z654,(R Z5328 u90 90),Z654,Z654⟩,⟨(R u1 Z1663 1),Z6204,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2876 u120 120),(R (R Z7527 u28 28) u44 44),(R Z2876 u120 120),(R Z2876 u120 120)⟩,(R (R Z4123 u22 22) u84 84)⟩,⟨⟨(R u76 Z797 76),Z5565,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1951,Z6500,Z1951,Z1951⟩,⟨Z3123,(R (R Z7829 u44 44) u99 99),Z3123,Z3123⟩,Z4623⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5043 u50 50) u53 53) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),(R (R (R (R Z5775 u50 50) u53 53) u106 106) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2332,(R Z6788 u68 68),Z2332,Z2332⟩,Z3489⟩,⟨⟨Z459,(R (R Z5200 u22 22) u90 90),Z459,Z459⟩,⟨(R u126 Z1546 126),(R (R Z6014 u44 44) u68 68),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2548 121),(R Z7129 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3759⟩,⟨⟨Z692,(R (R Z5371 u38 38) u90 90),Z692,Z692⟩,⟨Z1754,Z6264,Z1754,Z1754⟩,⟨(R u57 Z2947 57),(R Z7695 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4267 u90 90)⟩,⟨⟨(R u83 (R u65 Z849 65) 83),(R Z5617 u107 107),(R u83 (R u65 Z849 65) 83),(R u83 (R u65 Z849 65) 83)⟩,⟨(R u7 Z1986 7),(R Z6538 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3232 u61 61) u64 64),(R (R Z4719 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4944 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z983,(R Z5672 u107 107),Z983,Z983⟩,⟨(R Z2052 u38 38),Z6596,(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3319⟩,⟨⟨(R u7 Z317 7),(R (R Z5083 u84 84) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1279 121),Z5818,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2415,(R (R Z6856 u68 68) u99 99),Z2415,Z2415⟩,Z3609⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z5253 u22 22),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R u91 Z1592 91),(R Z6074 u99 99),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u56 Z2671 56),(R Z7356 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3862⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5414 u53 53) u90 90) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1825,Z6348,Z1825,Z1825⟩,⟨Z3018,(R (R Z7752 u28 28) u99 99),Z3018,Z3018⟩,(R (R Z4408 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4994,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1072 u117 117),Z5707,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2089 57),(R Z6648 u99 99),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3359⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5134 u53 53) u84 84) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 (R u83 Z1381 83) 91),(R Z5856 u50 50),(R u91 (R u83 Z1381 83) 91),(R u91 (R u83 Z1381 83) 91)⟩,⟨(R Z2453 u107 107),Z6887,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3647⟩,⟨⟨Z631,(R Z5285 u22 22),Z631,Z631⟩,⟨Z1643,Z6162,Z1643,Z1643⟩,⟨Z2825,(R Z7483 u44 44),Z2825,Z2825⟩,Z4071⟩,⟨⟨Z778,(R Z5543 u106 106),Z778,Z778⟩,⟨(R (R Z1869 u68 68) u99 99),Z6460,(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7791 u44 44),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R (R Z4555 u106 106) u107 107)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5023 u50 50) u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1132 7),(R (R (R Z5749 u38 38) u53 53) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u76 Z2288 76),Z6702,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3428⟩,⟨⟨(R u1 Z392 1),(R Z5173 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1487,(R Z5988 u68 68),Z1487,Z1487⟩,⟨Z2502,(R Z6972 u28 28),Z2502,Z2502⟩,Z3716⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5344 u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z6216,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 (R u54 Z2882 54) 56),(R Z7633 u28 28),(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩,(R (R (R Z4176 u53 53) u84 84) u117 117)⟩,⟨⟨(R u76 Z801 76),(R (R Z5582 u53 53) u117 117),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1961,Z6510,Z1961,Z1961⟩,⟨(R u126 Z3195 126),Z7852,(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z4636 u53 53) u117 117)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5052 u53 53) u117 117),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1182,(R (R (R Z5784 u53 53) u106 106) u117 117),Z1182,Z1182⟩,⟨Z2342,(R (R Z6796 u28 28) u68 68),Z2342,Z2342⟩,Z3524⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z5206 u22 22) u90 90),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1557,(R Z6024 u68 68),Z1557,Z1557⟩,⟨Z2602,(R Z7167 u44 44),Z2602,Z2602⟩,Z3764⟩,⟨⟨Z699,(R (R Z5383 u90 90) u107 107),Z699,Z699⟩,⟨Z1761,Z6294,Z1761,Z1761⟩,⟨(R u121 Z2951 121),Z7732,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4291 u50 50) u90 90)⟩,⟨⟨(R u65 Z856 65),(R (R Z5628 u53 53) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1993 7),(R Z6550 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3244,(R (R Z4911 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4971,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z995 u19 19) u28 28),Z5680,(R (R Z995 u19 19) u28 28),(R (R Z995 u19 19) u28 28)⟩,⟨Z2067,(R Z6614 u44 44),Z2067,Z2067⟩,Z3325⟩,⟨⟨(R u71 Z322 71),(R Z5107 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5833 u53 53) u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2425,(R (R Z6864 u68 68) u99 99),Z2425,Z2425⟩,Z3614⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R u91 Z1598 91),(R Z6086 u44 44),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u56 Z2684 56),Z7400,(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3868⟩,⟨⟨(R u71 Z740 71),(R (R Z5517 u53 53) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1834,(R Z6364 u28 28),Z1834,Z1834⟩,⟨(R u57 Z3029 57),(R (R Z7759 u28 28) u44 44),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4431 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5001,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1103,(R (R Z5715 u38 38) u106 106),Z1103,Z1103⟩,⟨(R u121 Z2128 121),Z6656,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3380⟩,⟨⟨(R u7 Z342 7),(R (R (R (R Z5144 u38 38) u53 53) u84 84) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1390 91),(R (R Z5864 u53 53) u117 117),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6892,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3663⟩,⟨⟨Z644,(R (R Z5292 u22 22) u50 50),Z644,Z644⟩,⟨Z1652,Z6178,Z1652,Z1652⟩,⟨(R u56 Z2833 56),(R Z7515 u99 99),(R u56 Z2833 56),(R u56 Z2833 56)⟩,(R Z4084 u106 106)⟩,⟨⟨(R u76 Z785 76),(R Z5551 u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1898,Z6476,Z1898,Z1898⟩,⟨Z3114,(R Z7808 u44 44),Z3114,Z3114⟩,(R (R (R Z4576 u53 53) u106 106) u117 117)⟩⟩,⟨⟨⟨Z194,(R Z5030 u50 50),Z194,Z194⟩,⟨(R u7 Z1145 7),(R (R (R (R Z5757 u53 53) u106 106) u107 107) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6721 u28 28) u68 68),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3452⟩,⟨⟨(R u65 Z422 65),(R (R Z5181 u50 50) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1497,(R Z5996 u68 68),Z1497,Z1497⟩,⟨Z2506,(R Z6999 u28 28),Z2506,Z2506⟩,Z3733⟩,⟨⟨Z680,(R Z5358 u90 90),Z680,Z680⟩,⟨(R u65 Z1704 65),Z6226,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 (R u54 Z2891 54) 56),(R Z7647 u28 28),(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩,(R Z4227 u22 22)⟩,⟨⟨Z808,Z5593,Z808,Z808⟩,⟨(R Z1971 u118 118),(R Z6518 u44 44),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u126 Z3202 126),(R (R Z4659 u53 53) u117 117)⟩⟩,⟨⟨⟨Z289,(R (R (R Z5062 u22 22) u38 38) u84 84),Z289,Z289⟩,⟨Z1210,(R (R (R Z5792 u53 53) u107 107) u117 117),Z1210,Z1210⟩,⟨Z2347,(R Z6837 u68 68),Z2347,Z2347⟩,Z3563⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R Z5225 u22 22) u106 106),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1577,Z6032,Z1577,Z1577⟩,⟨(R Z2612 u118 118),Z7246,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3826⟩,⟨⟨Z703,(R Z5390 u90 90),Z703,Z703⟩,⟨Z1773,Z6308,Z1773,Z1773⟩,⟨(R u121 Z2955 121),(R (R Z7737 u28 28) u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4307 u90 90)⟩,⟨⟨(R (R Z887 u22 22) u50 50),(R (R Z5648 u53 53) u117 117),(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨(R u71 Z2007 71),(R Z6560 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3259,(R (R (R Z4917 u53 53) u84 84) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27485 ok27485)
