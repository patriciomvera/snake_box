import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s40540 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211569) (lf 972878685722574886) (lf 90117)) (node (lf 14966579355) (lf 1117012563684425818) (lf 14966579355) (lf 14966579355)) (node (lf 106115691405471) (lf 981890277923455040) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025179345) (lf 7453376395475658784780) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 13490004101) (lf 3375461) (lf 114361961480254) (lf 13490004101)) (node (lf 56628540153895) (lf 1035922479140667432) (lf 56628540153895) (lf 56628540153895)) (node (lf 1026930679425286276) (lf 999907976779907142) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266164902) (lf 1044919786011836438) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10805715081) (lf 1116978478555529244) (lf 1044957172628963398) (lf 10805715081)) (node (lf 130304007577741) (lf 7379535393577343860780) (lf 130304007577741) (lf 130304007577741)) (node (lf 12249124504285601103884) (lf 828753600028393480) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 958565) (lf 936838892781600794) (lf 958565) (lf 958565))) (node (node (lf 972865490509791368) (lf 15435874315) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11437512784544503578646) (lf 15301640268) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1549304248956297288) (lf 1044916486805815308) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3211529) (lf 1044943975939096608) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1138823) (lf 3408193) (lf 1044953871946547238) (lf 1138823)) (node (lf 123705863954589) (lf 94568469331996) (lf 123705863954589) (lf 123705863954589)) (node (lf 175926222913568) (lf 8265123239698251857992) (lf 175926222913568) (lf 175926222913568)) (node (lf 6913040483) (lf 936831195797438484) (lf 6913040483) (lf 6913040483))) (node (node (lf 80999653353768227677749252) (lf 3359091) (lf 1071965575314260038) (lf 80999653353768227677749252)) (node (lf 26940786663461) (lf 100061329932328) (lf 26940786663461) (lf 26940786663461)) (node (lf 8486430125394151096454) (lf 5682263782215928414216) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040681643) (lf 936839992024809494) (lf 16040681643) (lf 16040681643))) (node (node (lf 14161191059) (lf 5771689995) (lf 14161191059) (lf 14161191059)) (node (lf 7449468971) (lf 1008900880974053420) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 936845488643506184) (lf 16040714439) (lf 16040714439)) (node (lf 2039929) (lf 114361558581274) (lf 2039929) (lf 2039929))) (node (node (lf 120407194820755) (lf 1008906378532012043) (lf 120407194820755) (lf 120407194820755)) (node (lf 135802505322647) (lf 136354743648356) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765570287955625000986) (lf 7305604284502109274124) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3424531) (lf 7305676355290286866468) (lf 3424531) (lf 3424531)))) (node (node (node (lf 1409392645) (lf 3162443) (lf 891813893100847152) (lf 1409392645)) (node (lf 2886000675) (lf 6863008536317934354460) (lf 2886000675) (lf 2886000675)) (node (lf 9445602264933595545776) (lf 1117015860944044118) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 125909316706469) (lf 7231871355800711905300) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 385035) (lf 3473789) (lf 8191237178713918963774) (lf 385035)) (node (lf 11611234467) (lf 109956263641128) (lf 11611234467) (lf 11611234467)) (node (lf 114912455614601) (lf 936831194992132104) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676909) (lf 114361558548502) (lf 15906676909) (lf 15906676909))) (node (node (lf 10537312389) (lf 94563771711499) (lf 10537312389) (lf 10537312389)) (node (lf 35737416622121) (lf 119858981978166) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728707) (lf 7969849198544423469064) (lf 1728707) (lf 1728707)) (node (lf 1121531562716496056) (lf 6125057710773940551712) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10478164982626875817996) (lf 105562176667712) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1414164371814629418) (lf 900819986804178998) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510321741) (lf 7969732107153134878732) (lf 6510321741) (lf 6510321741)) (node (lf 3375389) (lf 972878685588357156) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1105927) (lf 3391835) (lf 936857585955946544) (lf 1105927)) (node (lf 24741763391493) (lf 85767678951452) (lf 24741763391493) (lf 24741763391493)) (node (lf 14161600707) (lf 909815093511405600) (lf 14161600707) (lf 14161600707)) (node (lf 128108608643271) (lf 1044943975133790228) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1695879) (lf 10469212171) (lf 936859786321412164) (lf 1695879)) (node (lf 11068532859376786292748) (lf 105564659515436) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8560262142083443753096) (lf 8781343808202534502408) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 958547) (lf 972891878788366358) (lf 958547) (lf 958547))) (node (node (lf 10805764233) (lf 622603) (lf 10805764233) (lf 10805764233)) (node (lf 1466419) (lf 12885606464) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 1044953869933281288) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248821441) (lf 855785095008075808) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214846491) (lf 126453166161996) (lf 2214846491) (lf 2214846491)) (node (lf 12685107357) (lf 8043645209526441345082) (lf 12685107357) (lf 12685107357)) (node (lf 123160269373646) (lf 7305703363693911605260) (lf 123160269373646) (lf 123160269373646)) (node (lf 3260711) (lf 1044957170347261988) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 155659) (lf 3522871) (lf 936853187238281254) (lf 155659)) (node (lf 1318945) (lf 1117018060974129252) (lf 1318945) (lf 1318945)) (node (lf 105015911309471) (lf 8412697187890150195264) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025113761) (lf 8781541968785162420236) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 106507) (lf 3506533) (lf 1071961177267748926) (lf 106507)) (node (lf 88859811084653856798556166) (lf 12885426216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 47834058006599) (lf 122059750285406) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835915977) (lf 7305631311597431685142) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14027071633) (lf 327691) (lf 1071975472529522776) (lf 14027071633)) (node (lf 8707709976289488486564) (lf 864785692227010604) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449731147) (lf 7969741112153366380552) (lf 7449731147) (lf 7449731147)) (node (lf 8121147479) (lf 828753601236353050) (lf 8121147479) (lf 8121147479))) (node (node (lf 972878685320413320) (lf 837769590141796363) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 101717107957927) (lf 15033172054) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885001) (lf 7010438364923710062604) (lf 16711885001) (lf 16711885001)) (node (lf 3326217) (lf 127557308776480) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204363) (lf 3522881) (lf 855785095679164458) (lf 1204363)) (node (lf 12953329821) (lf 8412490002516081475612) (lf 12953329821) (lf 12953329821)) (node (lf 106115691389105) (lf 1008926169741606988) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789603) (lf 7305604288900155785236) (lf 15369789603) (lf 15369789603))) (node (node (lf 95118293049477) (lf 3408249) (lf 122059750834270) (lf 95118293049477)) (node (lf 1333091880732508196) (lf 864793387331960872) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1646665) (lf 6493920521460625080328) (lf 1646665) (lf 1646665)) (node (lf 130857723052202) (lf 7010555464011580047382) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 12013756563) (lf 125353386082344) (lf 12013756563) (lf 12013756563)) (node (lf 11879702699) (lf 1116987273641639980) (lf 11879702699) (lf 11879702699)) (node (lf 123709085524113) (lf 8781442887394336833544) (lf 123709085524113) (lf 123709085524113)) (node (lf 206716307144792) (lf 7305766421785276301338) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 8043492070650799079562) (lf 1116992772206690358) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9076653869361651925142) (lf 837769592020877366) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066955) (lf 8191048000041778364428) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293461) (lf 7010555471708161441828) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630683653) (lf 3375437) (lf 999900284157935664) (lf 4630683653)) (node (lf 11208532131) (lf 8412535038512355262492) (lf 11208532131) (lf 11208532131)) (node (lf 9445602263833815416992) (lf 666609718516678668) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 130307497435301) (lf 7305703368091958116372) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 647215) (lf 3383707) (lf 1044943977952362558) (lf 647215)) (node (lf 12550758563) (lf 119852807847976) (lf 12550758563) (lf 12550758563)) (node (lf 128107132035269) (lf 6051225685288554807304) (lf 128107132035269) (lf 128107132035269)) (node (lf 909391) (lf 7305766419586253045782) (lf 909391) (lf 909391))) (node (node (lf 10256777044238822162438) (lf 1116987274916986924) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362477613) (lf 136351656640566) (lf 4362477613) (lf 4362477613)) (node (lf 14564352197) (lf 1044942874816839688) (lf 14564352197) (lf 14564352197)) (node (lf 208914994790492) (lf 936838893184253984) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 88521223397517) (lf 1008911876090232843) (lf 88521223397517) (lf 88521223397517)) (node (lf 105016045559979) (lf 1026920777310109750) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690034775) (lf 936839991353720844) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522845) (lf 8191210142822503530532) (lf 3522845) (lf 3522845)))) (node (node (node (lf 581639) (lf 3539291) (lf 8781541988576371720240) (lf 581639)) (node (lf 88255274378863047984037892) (lf 8265123215508996046876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8338874188302428700867) (lf 101166210785318) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777063) (lf 999913476418420756) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7600842271574581133446) (lf 837755296490422283) (lf 1071971073677705284) (lf 7600842271574581133446)) (node (lf 103915728511147) (lf 119858310889516) (lf 103915728511147) (lf 103915728511147)) (node (lf 12175256455500754599946) (lf 6272631650169745866760) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 974899) (lf 8191327228716233981974) (lf 974899) (lf 974899))) (node (node (lf 14563860617) (lf 1138774) (lf 14563860617) (lf 14563860617)) (node (lf 12550856883) (lf 126456722931776) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151126) (lf 6051198665889813790732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195139) (lf 114361558630432) (lf 3195139) (lf 3195139))) (node (node (lf 2080595991) (lf 119852807929867) (lf 2080595991) (lf 2080595991)) (node (lf 864795044787617948) (lf 900822185156345914) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123160269275294) (lf 891813890684928012) (lf 123160269275294) (lf 123160269275294)) (node (lf 3457321) (lf 828759099599880230) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 548883) (lf 3473723) (lf 936857585284857894) (lf 548883)) (node (lf 53330676293661) (lf 819740897712603164) (lf 53330676293661) (lf 53330676293661)) (node (lf 864796144299262110) (lf 8486511185782886891584) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 141302345441441) (lf 999913475881549836) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 1155211) (lf 3457383) (lf 999906881764573252) (lf 1155211)) (node (lf 100617059360931) (lf 14630469672) (lf 100617059360931) (lf 100617059360931)) (node (lf 98531217821732469624815622) (lf 6051162634893771505672) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136355080093896) (lf 6125057705276382412822) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1543675923) (lf 100064886702120) (lf 1044957173836922968) (lf 1543675923)) (node (lf 8707709976289488437388) (lf 8486367059599694495788) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448523) (lf 7305676339897124077576) (lf 14027448523) (lf 14027448523)) (node (lf 974903) (lf 7010528444612839030810) (lf 974903) (lf 974903))) (node (node (lf 85232590831888008332066826) (lf 900819990092513334) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 101717107859607) (lf 123159932829786) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272265) (lf 8781325796003048243212) (lf 15101272265) (lf 15101272265)) (node (lf 3293453) (lf 6272640672762163413028) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597587) (lf 3342661) (lf 999900283755282474) (lf 1597587)) (node (lf 123708011454621) (lf 109961632350236) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197744817) (lf 1026943867054456908) (lf 141300197744817) (lf 141300197744817)) (node (lf 1859779) (lf 7010483405318030360596) (lf 1859779) (lf 1859779))) (node (node (lf 774704907479523466) (lf 3506553) (lf 127557845844056) (lf 774704907479523466)) (node (lf 90067113590792198824411146) (lf 900825483422728232) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933166948361) (lf 7969660047360073564168) (lf 48933166948361) (lf 48933166948361)) (node (lf 893029) (lf 936845489583030294) (lf 893029) (lf 893029))) (node (node (lf 1243008891726479364) (lf 136348502523944) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 11745452199) (lf 9150566939844758159404) (lf 11745452199) (lf 11745452199)) (node (lf 123159329751184) (lf 114361558433800) (lf 123159329751184) (lf 123159329751184)) (node (lf 136905775456441) (lf 936857584479551514) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1286173) (lf 102260353220619) (lf 1286173) (lf 1286173)) (node (lf 12953526455) (lf 7379562420672666271798) (lf 12953526455) (lf 12953526455)) (node (lf 122060489244874) (lf 7010483400919983849484) (lf 122060489244874) (lf 122060489244874)) (node (lf 3277079) (lf 936845490522554404) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074084997) (lf 3359063) (lf 7453340386469849055280) (lf 11074084997)) (node (lf 11476983971) (lf 8412553052910864777244) (lf 11476983971) (lf 11476983971)) (node (lf 5033746499) (lf 114358605488140) (lf 5033746499) (lf 5033746499)) (node (lf 1062975421309026468) (lf 114361558532116) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1302673) (lf 3506559) (lf 999913479236993086) (lf 1302673)) (node (lf 26941055131661) (lf 123151745466408) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107668971721) (lf 828747002958528520) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911023) (lf 1044939577221431318) (lf 16040911023) (lf 16040911023))) (node (node (lf 12282159251) (lf 12483354682) (lf 12282159251) (lf 12282159251)) (node (lf 91880723694654925561987088) (lf 12482953274) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14497235140) (lf 1044943974328483848) (lf 14497235140) (lf 14497235140)) (node (lf 17181802684) (lf 936839992695898144) (lf 17181802684) (lf 17181802684))) (node (node (lf 88521223348365) (lf 1026930675263766600) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911211163) (lf 1026920777310191670) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376087639) (lf 7010528436916257636364) (lf 6376087639) (lf 6376087639)) (node (lf 3277089) (lf 1044943976207532068) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1630343) (lf 3342687) (lf 127557308907568) (lf 1630343)) (node (lf 125355869642914) (lf 819749693805658152) (lf 125355869642914) (lf 125355869642914)) (node (lf 11953832472922519257092) (lf 972874284387729456) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407143526567) (lf 1044953870738587668) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3288473613) (lf 85771235721244) (lf 1044946177512521798) (lf 3288473613)) (node (lf 95119232770189) (lf 136350985551916) (lf 95119232770189) (lf 95119232770189)) (node (lf 981897982089117834) (lf 7231862342004387381256) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023651) (lf 828750302701420570) (lf 2023651) (lf 2023651))) (node (node (lf 12416360585) (lf 15033171975) (lf 12416360585) (lf 12416360585)) (node (lf 12550824083) (lf 119860189937736) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769431) (lf 828743704692031500) (lf 66526963769431) (lf 66526963769431)) (node (lf 3285391) (lf 936853186835628064) (lf 3285391) (lf 3285391))) (node (node (lf 6375596055) (lf 123154631229526) (lf 6375596055) (lf 6375596055)) (node (lf 4362592311) (lf 1026922976333365306) (lf 4362592311) (lf 4362592311)) (node (lf 53332690051105) (lf 127555697999884) (lf 53332690051105) (lf 53332690051105)) (node (lf 3244331) (lf 7969786164642314584102) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138821) (lf 3244351) (lf 972891879862108198) (lf 1138821)) (node (lf 10625756967207516225552) (lf 85767007567900) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 35738356162593) (lf 1035937872303718472) (lf 35738356162593) (lf 35738356162593)) (node (lf 1153045214564909216) (lf 1044953870201716748) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 1155085) (lf 3441009) (lf 114362498351174) (lf 1155085)) (node (lf 1035923583015338118) (lf 16643981352) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127007083520195) (lf 936825697433911304) (lf 127007083520195) (lf 127007083520195)) (node (lf 16040960171) (lf 7969732112650693017622) (lf 16040960171) (lf 16040960171))) (node (node (lf 82814444134824463330082835) (lf 109960223064104) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228259887) (lf 8412616112101741101100) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 7010555456314998652936) (lf 13893198023) (lf 13893198023)) (node (lf 16712130791) (lf 1044931880908357658) (lf 16712130791) (lf 16712130791))) (node (node (lf 102814874558611) (lf 100064886964278) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015642841239) (lf 125359358771296) (lf 105015642841239) (lf 105015642841239)) (node (lf 52233044189259) (lf 6272586616372495335436) (lf 52233044189259) (lf 52233044189259)) (node (lf 3244303) (lf 7305658340891777351716) (lf 3244303) (lf 3244303)))) (node (node (node (lf 872488965) (lf 3260743) (lf 936857585553293354) (lf 872488965)) (node (lf 8265006124671624773776) (lf 123155772080156) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115288670369) (lf 1026940568519524438) (lf 106115288670369) (lf 106115288670369)) (node (lf 13134604257418382426148) (lf 6493992585651732906004) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 385041) (lf 3375485) (lf 130857454469230) (lf 385041)) (node (lf 10994520702000933650442) (lf 1008911876090232872) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 128106595147973) (lf 6124994647185017716744) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693613) (lf 8781442895090918227990) (lf 7315693613) (lf 7315693613))) (node (node (lf 10537312403) (lf 819749699509993516) (lf 10537312403) (lf 10537312403)) (node (lf 16040452263) (lf 105565330604086) (lf 16040452263) (lf 16040452263)) (node (lf 6107619411) (lf 1071957875511640072) (lf 6107619411) (lf 6107619411)) (node (lf 136904835801273) (lf 999913476821073946) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 18143888187405) (lf 1026922978950807610) (lf 18143888187405) (lf 18143888187405)) (node (lf 136352328261814) (lf 8265006136212335362102) (lf 136352328261814) (lf 136352328261814)) (node (lf 999919527894007962) (lf 6493992581253686394892) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195163) (lf 8781442902787499622436) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221601413) (lf 3227993) (lf 1044939578966261808) (lf 13221601413)) (node (lf 15235113123) (lf 8412580074508629049372) (lf 15235113123) (lf 15235113123)) (node (lf 13624713411) (lf 909809595953266710) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219142) (lf 936856484565254164) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1433739) (lf 105562176487435) (lf 1044957172092092478) (lf 1433739)) (node (lf 59926403964941) (lf 1035947767908483112) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262142083443769540) (lf 936833394015420424) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 24696963120) (lf 8191246163922941165590) (lf 24696963120) (lf 24696963120))) (node (node (lf 10805764245) (lf 12885426187) (lf 10805764245) (lf 10805764245)) (node (lf 105564995961004) (lf 126456320278586) (lf 105564995961004) (lf 105564995961004)) (node (lf 14497120404) (lf 999913475613114376) (lf 14497120404) (lf 14497120404)) (node (lf 210014640521278) (lf 7010555469509138186272) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 846764701413228684) (lf 119856096297036) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 846779546229620890) (lf 8486529194683838267446) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6376054815) (lf 8191120057635816423436) (lf 6376054815) (lf 6376054815)) (node (lf 3309861) (lf 127557308809252) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205138888510980100) (lf 3473761) (lf 8781623053369664536624) (lf 9740205138888510980100)) (node (lf 125355869642884) (lf 94563771711528) (lf 125355869642884) (lf 125355869642884)) (node (lf 15369543875) (lf 107764488511556) (lf 15369543875) (lf 15369543875)) (node (lf 9076870068535266394310) (lf 7010456384819777716246) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9731940489) (lf 981870486713761803) (lf 1071971073811923014) (lf 9731940489)) (node (lf 103915728511141) (lf 819749695282135084) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124504285601153092) (lf 8191093033839028895752) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1859763) (lf 6125057707475405668378) (lf 1859763) (lf 1859763))) (node (node (lf 14563942537) (lf 15301927012) (lf 14563942537) (lf 14563942537)) (node (lf 34638307581975) (lf 136352864600136) (lf 34638307581975) (lf 34638307581975)) (node (lf 1549291054346977352) (lf 7453151215494289850380) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3482023) (lf 7305793446681575456800) (lf 3482023) (lf 3482023))) (node (node (lf 12819112095) (lf 1008926172627337306) (lf 12819112095) (lf 12819112095)) (node (lf 4228309023) (lf 900825483691229248) (lf 4228309023) (lf 4228309023)) (node (lf 12986944728738600517664) (lf 7969849200743446724620) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3391789) (lf 882806693175001126) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 155653) (lf 3309873) (lf 999900283486847014) (lf 155653)) (node (lf 12819095703) (lf 1026943867054456843) (lf 12819095703) (lf 12819095703)) (node (lf 106115691372719) (lf 1008911876090331200) (lf 106115691372719) (lf 106115691372719)) (node (lf 141302345490649) (lf 936857583540027404) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 13490069641) (lf 3391845) (lf 972881985465417790) (lf 13490069641)) (node (lf 30239724199971) (lf 1116987273641295912) (lf 30239724199971) (lf 30239724199971)) (node (lf 1630279) (lf 114362766237770) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 6051252714582900473878) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879456905) (lf 1116978478823964700) (lf 1071984267951456326) (lf 11879456905)) (node (lf 103915460010125) (lf 837764093791649836) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 7010510420318724866056) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 7969732114849716273178) (lf 2023543) (lf 2023543))) (node (node (lf 972878685320429716) (lf 16644104312) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 11437512780695877238806) (lf 15435874380) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101272265) (lf 8781316788803793485836) (lf 15101272265) (lf 15101272265)) (node (lf 3227913) (lf 8781541979780278698016) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204359) (lf 3440961) (lf 1044957170481479718) (lf 1204359)) (node (lf 12953329823) (lf 774704902915325980) (lf 12953329823) (lf 12953329823)) (node (lf 106115691421881) (lf 119852807929932) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504023779) (lf 8191029990041315360788) (lf 15504023779) (lf 15504023779))) (node (node (lf 81000833945388945089052676) (lf 3391859) (lf 114362766786634) (lf 81000833945388945089052676)) (node (lf 22542605918217) (lf 1008906378532012072) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035937878814244998) (lf 5903624711100845686792) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15235375275) (lf 7305676347593705472022) (lf 15235375275) (lf 15235375275))) (node (node (lf 10403111059) (lf 119856096297000) (lf 10403111059) (lf 10403111059)) (node (lf 4228243495) (lf 1026915279751970860) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 7969786148149640167432) (lf 16040845519) (lf 16040845519)) (node (lf 1693419988264583256) (lf 972878684917268506) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 120409073901723) (lf 1008906381418037302) (lf 120409073901723) (lf 120409073901723)) (node (lf 135801968320663) (lf 136354877866086) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765570287955624935450) (lf 7453178237092054122508) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3178773) (lf 936842191987621924) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483134469) (lf 3195211) (lf 909828291610361904) (lf 2483134469)) (node (lf 3422871587) (lf 7084369465202851627036) (lf 3422871587) (lf 3422871587)) (node (lf 9445602264933595545760) (lf 8412724223781565628506) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 130307766132933) (lf 936839991890591764) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 385031) (lf 3506557) (lf 936857586895470654) (lf 385031)) (node (lf 12550774955) (lf 109956934729768) (lf 12550774955) (lf 12550774955)) (node (lf 128107668906183) (lf 7969669054559328321544) (lf 128107668906183) (lf 128107668906183)) (node (lf 1957999) (lf 972878684648833046) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 94567328825388) (lf 1237015) (lf 1237015)) (node (lf 4362477615) (lf 123157516910646) (lf 4362477615) (lf 4362477615)) (node (lf 1728659) (lf 8191210127429340741640) (lf 1728659) (lf 1728659)) (node (lf 1153058409375531192) (lf 6493992592248802672672) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10478164980977407000588) (lf 105558888153099) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1414164371814629402) (lf 8265042165009354391606) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510321693) (lf 6272640659568023879692) (lf 6510321693) (lf 6510321693)) (node (lf 3391773) (lf 999900283352629284) (lf 3391773) (lf 3391773)))) (node (node (node (lf 73735) (lf 3440987) (lf 7969885249331675054128) (lf 73735)) (node (lf 55528357437477) (lf 1026906483658948636) (lf 55528357437477) (lf 55528357437477)) (node (lf 15235342531) (lf 114359947665440) (lf 15235342531) (lf 15235342531)) (node (lf 128108608643239) (lf 8781541973183208931348) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1433759) (lf 10470121500) (lf 972891881875374148) (lf 1433759)) (node (lf 11068532857727317475340) (lf 109962706092076) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1663051) (lf 936836692550352904) (lf 1663051) (lf 1663051)) (node (lf 958515) (lf 999913476552638486) (lf 958515) (lf 958515))) (node (node (lf 12416458903) (lf 1138764) (lf 12416458903) (lf 12416458903)) (node (lf 3959873587) (lf 119859653066816) (lf 3959873587) (lf 3959873587)) (node (lf 47834326425623) (lf 5534689831825006821388) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303889002688) (lf 882806692772347936) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 2214846487) (lf 136348502523980) (lf 2214846487) (lf 2214846487)) (node (lf 12953559213) (lf 8265006138411358617658) (lf 12953559213) (lf 12953559213)) (node (lf 1008928926708908190) (lf 7969786150348663422988) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309863) (lf 828755801064947750) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 286731) (lf 3359035) (lf 7969849215037097885734) (lf 286731)) (node (lf 35736342749213) (lf 1117019160485757030) (lf 35736342749213) (lf 35736342749213)) (node (lf 7084410014100092207262) (lf 8486484164185122619456) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 141302345490593) (lf 8191264172823892541452) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 221195) (lf 3539301) (lf 891820490707484740) (lf 221195)) (node (lf 88859811120682653817520134) (lf 13422362664) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630687899719) (lf 15570960501) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835899593) (lf 936836693489877014) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14027202705) (lf 1138728) (lf 127558248693854) (lf 14027202705)) (node (lf 8707655931444491223180) (lf 8043645201829859950636) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375989319) (lf 8191102041038283653128) (lf 6375989319) (lf 6375989319)) (node (lf 8121147447) (lf 7305658335394219212826) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 837769595577647158) (lf 1269787) (lf 1269787)) (node (lf 101717107957911) (lf 15301640278) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777865) (lf 7453160222693544607756) (lf 1777865) (lf 1777865)) (node (lf 3178765) (lf 1071971071261786144) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335435) (lf 3547567) (lf 909828291207708714) (lf 1335435)) (node (lf 15100813469) (lf 100066027552796) (lf 15100813469) (lf 15100813469)) (node (lf 106115691389089) (lf 1026940568519524428) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892579) (lf 936833394820726804) (lf 1892579) (lf 1892579))) (node (node (lf 6346382602072256233604) (lf 3424633) (lf 15570960568) (lf 6346382602072256233604)) (node (lf 1333091880732491784) (lf 102259682132008) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 48933166964805) (lf 828743704423596040) (lf 48933166964805) (lf 48933166964805)) (node (lf 129757540335786) (lf 7231916392896497319958) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 14161240211) (lf 125353654517800) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 8265123224305089069100) (lf 11879702695) (lf 11879702695)) (node (lf 123159329751240) (lf 855785093397463048) (lf 123159329751240) (lf 123159329751240)) (node (lf 141303956300009) (lf 7969849208440028119066) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 8043618172539944263818) (lf 864793387331960843) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9076626847213796245654) (lf 8264979114614571089974) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066907) (lf 1044919785340747788) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162391) (lf 7231916400593078714404) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630814725) (lf 3391821) (lf 127555698294832) (lf 4630814725)) (node (lf 11476967587) (lf 7084387479601361141788) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 792710508083281932) (lf 1597507) (lf 1597507)) (node (lf 1062977070778040516) (lf 936845489448812564) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 81605370723245044590002182) (lf 3408255) (lf 7969903271426765963326) (lf 81605370723245044590002182)) (node (lf 6862972516324592599178) (lf 123151745384488) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912455598217) (lf 6125012661583527231496) (lf 114912455598217) (lf 114912455598217)) (node (lf 909359) (lf 936853186164539414) (lf 909359) (lf 909359))) (node (node (lf 10256777044239291965446) (lf 12214919222) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 3288702993) (lf 105565599039546) (lf 3288702993) (lf 3288702993)) (node (lf 14564352149) (lf 936857583271591944) (lf 14564352149) (lf 14564352149)) (node (lf 2105581) (lf 8191093047033168429088) (lf 2105581) (lf 2105581))) (node (node (lf 86322065875085) (lf 1035933476472012864) (lf 86322065875085) (lf 86322065875085)) (node (lf 103916399583387) (lf 1035927976699068470) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510338139) (lf 8191102043237306908684) (lf 6510338139) (lf 6510338139)) (node (lf 3178785) (lf 936857585150640164) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1122439) (lf 3162463) (lf 936859784979234864) (lf 1122439)) (node (lf 125905692565667) (lf 8412697168098940895260) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613893) (lf 101166881873968) (lf 1613893) (lf 1613893)) (node (lf 135805324288199) (lf 127557308678164) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1187857) (lf 837755301926486044) (lf 8191327254005001420868) (lf 1187857)) (node (lf 97318390292621) (lf 123156845821996) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198019) (lf 6493992579054663139336) (lf 13893198019) (lf 13893198019)) (node (lf 811059) (lf 1044953870872805398) (lf 811059) (lf 811059))) (node (node (lf 14564139159) (lf 14630838362) (lf 14564139159) (lf 14564139159)) (node (lf 12282388643) (lf 136352327729216) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038389123694614) (lf 6124985642184786214924) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3227907) (lf 999900283084193824) (lf 3227907) (lf 3227907))) (node (node (lf 4228112411) (lf 119856096297046) (lf 4228112411) (lf 4228112411)) (node (lf 1564735) (lf 102260353368122) (lf 1564735) (lf 1564735)) (node (lf 122610177917086) (lf 909828289194442764) (lf 122610177917086) (lf 122610177917086)) (node (lf 3522857) (lf 7231916401692590342182) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 548899) (lf 3506491) (lf 8191246172719034187814) (lf 548899)) (node (lf 53330676293649) (lf 837755296490520604) (lf 53330676293649) (lf 53330676293649)) (node (lf 864796144030826654) (lf 981894675969966152) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 141302345375905) (lf 127557308612620) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1269899) (lf 3285391) (lf 127556503666756) (lf 1269899)) (node (lf 127005338427555) (lf 15033172008) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821735768226848774) (lf 6272523563778688778248) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136355080077512) (lf 6493992586751244533782) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1812111379) (lf 102263641554984) (lf 1071984269562069086) (lf 1812111379)) (node (lf 1433647) (lf 9150449846254446313516) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 936842190108573704) (lf 14027448519) (lf 14027448519)) (node (lf 7986798679) (lf 936842191316533274) (lf 7986798679) (lf 7986798679))) (node (node (lf 85232590957989897410068490) (lf 100064886882358) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 135802102669479) (lf 125358956118106) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711950553) (lf 5903651734897633214476) (lf 16711950553) (lf 16711950553)) (node (lf 3326221) (lf 6494001601647080685604) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597603) (lf 3162439) (lf 127555698245674) (lf 1597603)) (node (lf 12953329809) (lf 10469605404) (lf 12953329809) (lf 12953329809)) (node (lf 141300197744801) (lf 1117015860944044108) (lf 141300197744801) (lf 141300197744801)) (node (lf 1859747) (lf 7305631310497920057364) (lf 1859747) (lf 1859747))) (node (node (lf 774704907278172292) (lf 3539321) (lf 1071975470918910040) (lf 774704907278172292)) (node (lf 10994466657705893576714) (lf 105558217064488) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1477229061188648968) (lf 8191020976244990836744) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 893005) (lf 7969786155846221561878) (lf 893005) (lf 893005))) (node (node (lf 1243008891726479364) (lf 11543085067) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12819226795) (lf 8412724198492798189612) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322158224) (lf 972878683709308936) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303956185305) (lf 8191246166121964421146) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 18143888236565) (lf 981886979388424203) (lf 18143888236565) (lf 18143888236565)) (node (lf 136902151184567) (lf 864791189114060854) (lf 136902151184567) (lf 136902151184567)) (node (lf 122060489244826) (lf 7305631306099873546252) (lf 122060489244826) (lf 122060489244826)) (node (lf 3293463) (lf 7969786163542802956324) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221568645) (lf 3408215) (lf 936853187909369904) (lf 13221568645)) (node (lf 12013854883) (lf 7379562406379015110684) (lf 12013854883) (lf 12013854883)) (node (lf 5570617411) (lf 999876090942701580) (lf 5570617411) (lf 5570617411)) (node (lf 1062977070777794724) (lf 972878684514615316) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 1433745) (lf 3539327) (lf 127557309022270) (lf 1433745)) (node (lf 59926672416811) (lf 125351037157416) (lf 59926672416811) (lf 59926672416811)) (node (lf 119311039013001) (lf 7010456377123196321800) (lf 119311039013001) (lf 119311039013001)) (node (lf 131407076245678) (lf 8781505945485701529622) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12282224791) (lf 12482723851) (lf 12282224791) (lf 12282224791)) (node (lf 106114751783085) (lf 119859250413626) (lf 106114751783085) (lf 106114751783085)) (node (lf 14497235092) (lf 936859782294880264) (lf 14497235092) (lf 14497235092)) (node (lf 7449862207) (lf 1044926383752790048) (lf 7449862207) (lf 7449862207))) (node (node (lf 103914654638221) (lf 1035937874518523976) (lf 103914654638221) (lf 103914654638221)) (node (lf 855787295844221098) (lf 1116992771199778870) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 52232909938719) (lf 7305676342096147333132) (lf 52232909938719) (lf 52232909938719)) (node (lf 3293473) (lf 7969903257133114802212) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1122313) (lf 3375457) (lf 1071971072335527984) (lf 1122313)) (node (lf 1026915284114751620) (lf 837764092583575592) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681079912863791333380) (lf 999895882152001584) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805726941383) (lf 1044957169273520148) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 2214731785) (lf 85770967367708) (lf 972891882009591878) (lf 2214731785)) (node (lf 130303739125925) (lf 6863008545114027376684) (lf 130303739125925) (lf 130303739125925)) (node (lf 42336231399437) (lf 7305649318299359805448) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023635) (lf 7010483408616565243930) (lf 2023635) (lf 2023635))) (node (node (lf 14563844233) (lf 15033491552) (lf 14563844233) (lf 14563844233)) (node (lf 837769598262853778) (lf 123158724870216) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526426882121) (lf 7010429357724455305228) (lf 66526426882121) (lf 66526426882121)) (node (lf 3318163) (lf 7969849211738563002400) (lf 3318163) (lf 3318163))) (node (node (lf 6375858207) (lf 126452897726550) (lf 6375858207) (lf 6375858207)) (node (lf 4228341815) (lf 1116994970222952506) (lf 4228341815) (lf 4228341815)) (node (lf 53332690018337) (lf 7305766414088694906892) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260715) (lf 1044931881713664038) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1204357) (lf 3309887) (lf 999913477626380326) (lf 1204357)) (node (lf 10625756967207516209168) (lf 85767678656540) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 175926223028272) (lf 1117002666804346952) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153045214564843680) (lf 1044957168736649228) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 42333143965709) (lf 3457393) (lf 972886383511928902) (lf 42333143965709)) (node (lf 1035927981061849222) (lf 837769590141796392) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127007486189767) (lf 7969624018563054534664) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906463915) (lf 1044925283570057238) (lf 15906463915) (lf 15906463915))) (node (node (lf 10134659219) (lf 109960491499560) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 9150485875051465343020) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 7231916385199915925512) (lf 14966972619) (lf 14966972619)) (node (lf 16712130743) (lf 855785094605422618) (lf 16712130743) (lf 16712130743))) (node (node (lf 120407060603027) (lf 981884780365135879) (lf 120407060603027) (lf 120407060603027)) (node (lf 100617327796375) (lf 126458870415456) (lf 100617327796375) (lf 100617327796375)) (node (lf 52233044189211) (lf 6493947545257412608012) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260687) (lf 936839992964333604) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1409359877) (lf 3293511) (lf 8781541985277836836906) (lf 1409359877)) (node (lf 1335331) (lf 125354795368476) (lf 1335331) (lf 1335331)) (node (lf 141300197695665) (lf 1035947767908483158) (lf 141300197695665) (lf 141300197695665)) (node (lf 13134604257418382180388) (lf 936838892378947604) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 647185) (lf 3391869) (lf 7305793463174249873470) (lf 647185)) (node (lf 102816082665643) (lf 1026926274868150312) (lf 102816082665643) (lf 102816082665643)) (node (lf 110514274869385) (lf 6493929528659879837704) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315497005) (lf 855785094336987158) (lf 7315497005) (lf 7315497005))) (node (node (lf 10537312389) (lf 837764092583575563) (lf 10537312389) (lf 10537312389)) (node (lf 16040583343) (lf 109963377180726) (lf 16040583343) (lf 16040583343)) (node (lf 5839151171) (lf 7231979435594699227144) (lf 5839151171) (lf 5839151171)) (node (lf 1153058410315186392) (lf 127557308727322) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 51129505521685) (lf 1035930178205564986) (lf 51129505521685) (lf 51129505521685)) (node (lf 1531963) (lf 8412580088802280210486) (lf 1531963) (lf 1531963)) (node (lf 6510321755) (lf 7010501415318493364236) (lf 6510321755) (lf 6510321755)) (node (lf 3244315) (lf 855785095276511268) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074183301) (lf 3277145) (lf 7305793455477668479024) (lf 11074183301)) (node (lf 8338730055520019054755) (lf 900805692481929244) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 114359276576790) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012121219110) (lf 1044942875622146068) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1695883) (lf 9060401163) (lf 1071984267414585406) (lf 1695883)) (node (lf 26941055082509) (lf 1035951066443415592) (lf 26941055082509) (lf 26941055082509)) (node (lf 7969930299079227113608) (lf 7969687068957837836296) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 24696946736) (lf 1044943975268007958) (lf 24696946736) (lf 24696946736))) (node (node (lf 10134659209) (lf 12886040640) (lf 10134659209) (lf 10134659209)) (node (lf 97318457409680) (lf 136351925076026) (lf 97318457409680) (lf 97318457409680)) (node (lf 48934106587207) (lf 127557308579848) (lf 48934106587207) (lf 48934106587207)) (node (lf 210014103650366) (lf 7305703374689027883040) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 846763051944411276) (lf 123151745384459) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 855786745484361882) (lf 7379562422871689527354) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 105784551419033653416149022) (lf 8781415867995595816972) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162407) (lf 1071971071530221604) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79791760605864921497911300) (lf 3490145) (lf 882809992917844030) (lf 79791760605864921497911300)) (node (lf 1368103) (lf 981879282806915112) (lf 1368103) (lf 1368103)) (node (lf 15369576645) (lf 13960151157) (lf 15369576645) (lf 15369576645)) (node (lf 9076870068535266394278) (lf 7305604289999667413014) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10805715085) (lf 981870490002604060) (lf 8191327255104513048646) (lf 10805715085)) (node (lf 97318390243469) (lf 8043600165833586163756) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124496039062568972) (lf 1044925282630533128) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1728691) (lf 6272631660065350516762) (lf 1728691) (lf 1728691))) (node (node (lf 14564139169) (lf 15301640203) (lf 14564139169) (lf 14564139169)) (node (lf 65425170161687) (lf 704588) (lf 65425170161687) (lf 65425170161687)) (node (lf 1549304248956297302) (lf 936830095748923404) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3547567) (lf 936856485370560544) (lf 3547567) (lf 3547567))) (node (node (lf 14966595743) (lf 1026940571136852058) (lf 14966595743) (lf 14966595743)) (node (lf 96111964126363120197550110) (lf 900825484362317888) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1585320401457348640) (lf 8191210129628363997196) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3457325) (lf 891813892429758502) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 286725) (lf 3359031) (lf 127555698212902) (lf 286725)) (node (lf 14966579351) (lf 1035951068658057312) (lf 14966579351) (lf 14966579351)) (node (lf 106115691372703) (lf 1026926274868248640) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025179297) (lf 8191246158425383026700) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 900799099506311300) (lf 3424613) (lf 999903583229689918) (lf 900799099506311300)) (node (lf 56628540203047) (lf 12214255656) (lf 56628540203047) (lf 56628540203047)) (node (lf 47833655337027) (lf 999910175803162698) (lf 47833655337027) (lf 47833655337027)) (node (lf 136904835916005) (lf 828750302432985110) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14026940553) (lf 327687) (lf 999917878491463768) (lf 14026940553)) (node (lf 130303739076749) (lf 7379562415175108132908) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214727) (lf 7305658325498614562824) (lf 5302214727) (lf 5302214727)) (node (lf 991351) (lf 6272640667264605274138) (lf 991351) (lf 991351))) (node (node (lf 972878684649324680) (lf 16643981323) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 93696104730988573316399126) (lf 16643981388) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16711950553) (lf 6272568601973985820684) (lf 16711950553) (lf 16711950553)) (node (lf 3260681) (lf 972891879459455008) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335431) (lf 3473729) (lf 7305703380186586021930) (lf 1335431)) (node (lf 15100813471) (lf 774704903586414620) (lf 15100813471) (lf 15100813471)) (node (lf 106115691421873) (lf 123151745466444) (lf 106115691421873) (lf 106115691421873)) (node (lf 1876195) (lf 828747003763834900) (lf 1876195) (lf 1876195))) (node (node (lf 81000834017446539126980612) (lf 3252619) (lf 999910180299456586) (lf 81000834017446539126980612)) (node (lf 26940786663433) (lf 1026920777309929512) (lf 26940786663433) (lf 26940786663433)) (node (lf 1035941177416278150) (lf 6051198663690790535176) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 130857723248842) (lf 7969759134248457289750) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 12013723795) (lf 123154362794024) (lf 12013723795) (lf 12013723795)) (node (lf 7449468967) (lf 1116987273641558060) (lf 7449468967) (lf 7449468967)) (node (lf 8781650092566125297862) (lf 8191147077034557440008) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 206716307161204) (lf 999900282681540634) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 120409073868947) (lf 1026920779927552054) (lf 120409073868947) (lf 120409073868947)) (node (lf 7010591510958326464662) (lf 7379535399074901999670) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765561280206010400794) (lf 936833394283855884) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3195157) (lf 7969759141945038684196) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630618117) (lf 3244363) (lf 114361558761520) (lf 4630618117)) (node (lf 6644097059) (lf 819740899189112860) (lf 6644097059) (lf 6644097059)) (node (lf 9445602264933595480224) (lf 9150593986731289870426) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 130307766132901) (lf 7010555462912068419604) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 385055) (lf 3539325) (lf 7969885257028256448574) (lf 385055)) (node (lf 11745452195) (lf 1008916274136809512) (lf 11745452195) (lf 11745452195)) (node (lf 128106595147913) (lf 8191029983444245594120) (lf 128106595147913) (lf 128106595147913)) (node (lf 909415) (lf 999900282413105174) (lf 909415) (lf 909415))) (node (node (lf 10256632915856606773254) (lf 981879286095626284) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35737416605737) (lf 125356540198966) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569923) (lf 1044939576281907208) (lf 14698569923) (lf 14698569923)) (node (lf 958557) (lf 7305649331493499338784) (lf 958557) (lf 958557))) (node (node (lf 10478164982626875768844) (lf 981890277923356679) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1414164371814563866) (lf 8412616117599299239990) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6241755165) (lf 828753600296828940) (lf 6241755165) (lf 6241755165)) (node (lf 3473693) (lf 127555698196516) (lf 3473693) (lf 3473693)))) (node (node (node (lf 188423) (lf 3473755) (lf 8191246178216592326704) (lf 188423)) (node (lf 55528088969221) (lf 1035913683047907356) (lf 55528088969221) (lf 55528088969221)) (node (lf 14161633475) (lf 999887086058979360) (lf 14161633475) (lf 14161633475)) (node (lf 135805726957799) (lf 936859783100186644) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1695903) (lf 819740897712504843) (lf 999913479639646276) (lf 1695903)) (node (lf 11068532859376786243596) (lf 11543347244) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 99739700883462732043010058) (lf 1044923083607244808) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974947) (lf 127557308694550) (lf 974947) (lf 974947))) (node (node (lf 14563942551) (lf 1106006) (lf 14563942551) (lf 14563942551)) (node (lf 3959840803) (lf 123158187999296) (lf 3959840803) (lf 3959840803)) (node (lf 52232641372183) (lf 5682263784414951669772) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 891813892027105312) (lf 3162371) (lf 3162371))) (node (node (lf 4228128799) (lf 136348770959436) (lf 4228128799) (lf 4228128799)) (node (lf 12953559197) (lf 8412580091001303466042) (lf 12953559197) (lf 12953559197)) (node (lf 123160269373598) (lf 1044931879968833548) (lf 123160269373598) (lf 123160269373598)) (node (lf 3326247) (lf 936842192121839654) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548875) (lf 3391803) (lf 1044939578295173158) (lf 548875)) (node (lf 53328528793629) (lf 774704900767809564) (lf 53328528793629) (lf 53328528793629)) (node (lf 864796144299327662) (lf 9150566950839874437184) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 141302345441489) (lf 8781559983183671934988) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 352267) (lf 3359079) (lf 114362364133444) (lf 352267)) (node (lf 88859811120685952419553286) (lf 622632) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98530627489893313900199942) (lf 999917872384557144) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136355080093924) (lf 8191075027137100775446) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 7674638256168252833928) (lf 100064618266664) (lf 1071978771064406110) (lf 7674638256168252833928)) (node (lf 8707709976289488486540) (lf 8265006130714777223212) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449731143) (lf 1044926382142177288) (lf 7449731143) (lf 7449731143)) (node (lf 974951) (lf 6494019610548032061466) (lf 974951) (lf 974951))) (node (node (lf 50031738724379) (lf 864791193073483830) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015777091751) (lf 15435874390) (lf 105015777091751) (lf 105015777091751)) (node (lf 2040025) (lf 936831195260567564) (lf 2040025) (lf 2040025)) (node (lf 3195149) (lf 8191327234213792120864) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597579) (lf 3178821) (lf 114361558712362) (lf 1597579)) (node (lf 106113677893777) (lf 102265050841116) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197744825) (lf 1035947767908483148) (lf 141300197744825) (lf 141300197744825)) (node (lf 15504007363) (lf 7969687075554907602964) (lf 15504007363) (lf 15504007363))) (node (node (lf 702640716170477700) (lf 3449251) (lf 130855843856494) (lf 702640716170477700)) (node (lf 1400875) (lf 102260353220648) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 7010429355525432049672) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857051963562) (lf 7305703369191469744150) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 7748434236364146507923) (lf 126450682626055) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819243183) (lf 8412697176895033917484) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322158224) (lf 882806691161735176) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303956299993) (lf 8781505947684724785178) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 8043618171440365453450) (lf 900822189115768890) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9076653869361651826838) (lf 8412553067204515938358) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245001371) (lf 8781343810401557757964) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211543) (lf 7305703376888051138596) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9463472261) (lf 3457357) (lf 1071957878195994672) (lf 9463472261)) (node (lf 12013838499) (lf 837755297698627612) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 101164465954828) (lf 4765294659) (lf 4765294659)) (node (lf 1062977070778040484) (lf 1044931880505704468) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1187979) (lf 3441023) (lf 1044946176975650878) (lf 1187979)) (node (lf 1417261) (lf 125351037075496) (lf 1417261) (lf 1417261)) (node (lf 128107668906181) (lf 6272586614173472079880) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927759) (lf 7969849206241004863510) (lf 7449927759) (lf 7449927759))) (node (node (lf 84023517546408279781031942) (lf 12214255627) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362477609) (lf 109963645616186) (lf 4362477609) (lf 4362477609)) (node (lf 14161584277) (lf 7969885227341442498568) (lf 14161584277) (lf 14161584277)) (node (lf 2105533) (lf 828753601639006240) (lf 2105533) (lf 2105533))) (node (node (lf 103914386186389) (lf 1116998269764829248) (lf 103914386186389) (lf 103914386186389)) (node (lf 105015911276715) (lf 1116992771199696950) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510338135) (lf 1044926382410612748) (lf 6510338135) (lf 6510338135)) (node (lf 3211553) (lf 7969885242734605287460) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1237127) (lf 3211615) (lf 972891880533196848) (lf 1237127)) (node (lf 125905692565637) (lf 8412724189696705167388) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336097181763) (lf 891809491094913072) (lf 42336097181763) (lf 42336097181763)) (node (lf 135805324288167) (lf 1071971070456479764) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1140957193) (lf 864776894657298443) (lf 1044953873959813188) (lf 1140957193)) (node (lf 130304007577771) (lf 125355869110316) (lf 130304007577771) (lf 130304007577771)) (node (lf 14698537163) (lf 828752500516749320) (lf 14698537163) (lf 14698537163)) (node (lf 679987) (lf 8781623039076013375510) (lf 679987) (lf 679987))) (node (node (lf 10805747849) (lf 14630469643) (lf 10805747849) (lf 10805747849)) (node (lf 12282388627) (lf 13422395464) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 6272559594774731063308) (lf 1777753) (lf 1777753)) (node (lf 3252619) (lf 127555698163744) (lf 3252619) (lf 3252619))) (node (node (lf 6375596059) (lf 123154362794070) (lf 6375596059) (lf 6375596059)) (node (lf 35738356244535) (lf 981886979388571706) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843297) (lf 114361558466572) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 7305703377987562766374) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 1044943976341749798) (lf 77978150488493595035746308)) (node (lf 10625612834976808796176) (lf 864776894657396764) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 860289795624386718) (lf 1008916274136842312) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1153045214564909264) (lf 1071971069919608844) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 1400971) (lf 3375473) (lf 1071964475802632260) (lf 1400971)) (node (lf 127005875298467) (lf 15301640232) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217821735768159698950) (lf 6493884492663606050824) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040960227) (lf 7305649325995941199894) (lf 16040960227) (lf 16040960227))) (node (node (lf 1812127763) (lf 102258474024971) (lf 1812127763) (lf 1812127763)) (node (lf 3288719403) (lf 900814488574951468) (lf 3288719403) (lf 3288719403)) (node (lf 14966989007) (lf 7969759126551875895304) (lf 14966989007) (lf 14966989007)) (node (lf 7986798647) (lf 7305703371390492999706) (lf 7986798647) (lf 7986798647))) (node (node (lf 102815008792731) (lf 100064618528822) (lf 102815008792731) (lf 102815008792731)) (node (lf 135802102669463) (lf 126458467762266) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711885001) (lf 6051225687487578062860) (lf 16711885001) (lf 16711885001)) (node (lf 3162383) (lf 828753601907441700) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 7453340383171314171946) (lf 7158066364012550996100)) (node (lf 15100813457) (lf 10469687324) (lf 15100813457) (lf 15100813457)) (node (lf 106115557171377) (lf 1035953265466703948) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876069) (lf 936836693355659284) (lf 1876069) (lf 1876069))) (node (node (lf 139275) (lf 3187075) (lf 127558248497246) (lf 139275)) (node (lf 10994520702001000833034) (lf 105558888153128) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 114912455614661) (lf 5682272789415183171592) (lf 114912455614661) (lf 114912455614661)) (node (lf 892973) (lf 8191147084731138834454) (lf 892973) (lf 892973))) (node (node (lf 10537312403) (lf 11543863340) (lf 10537312403) (lf 10537312403)) (node (lf 16040452267) (lf 9150611975841031946284) (lf 16040452267) (lf 16040452267)) (node (lf 123159329702032) (lf 999900281473581064) (lf 123159329702032) (lf 123159329702032)) (node (lf 141303956185273) (lf 936859783502839834) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 18143888236557) (lf 981886982677020730) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622839) (lf 864791189785149494) (lf 16711622839) (lf 16711622839)) (node (lf 122060489179290) (lf 936836692818788364) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326231) (lf 8191147092427720228900) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10000375941) (lf 3424599) (lf 7969849220534656024624) (lf 10000375941)) (node (lf 15235080355) (lf 864776895462899740) (lf 15235080355) (lf 15235080355)) (node (lf 6644359235) (lf 1071933684980760588) (lf 6644359235) (lf 6644359235)) (node (lf 1892455) (lf 127555698065428) (lf 1892455) (lf 1892455))) (node (node (lf 1695889) (lf 9060024331) (lf 8191327250706466537534) (lf 1695889)) (node (lf 24741897609229) (lf 136347495612456) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035209) (lf 7305604282303086018568) (lf 128107132035209) (lf 128107132035209)) (node (lf 24696963180) (lf 936856484699471894) (lf 24696963180) (lf 24696963180))) (node (node (lf 100615985488019) (lf 12483387450) (lf 100615985488019) (lf 100615985488019)) (node (lf 106114751766673) (lf 123157785346106) (lf 106114751766673) (lf 106114751766673)) (node (lf 118761350267028) (lf 7969903241739952013320) (lf 118761350267028) (lf 118761350267028)) (node (lf 210014640652382) (lf 7305676353091263610912) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 720662262378037388) (lf 1117002667811340360) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 855787295844221082) (lf 8412724203990356328502) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6376087631) (lf 7453250294686092181516) (lf 6376087631) (lf 6376087631)) (node (lf 3178789) (lf 972891879727890468) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40134926016521) (lf 3408225) (lf 8191327243009885143088) (lf 40134926016521)) (node (lf 125355399856260) (lf 900814488306286632) (lf 125355399856260) (lf 125355399856260)) (node (lf 11953940559313576148996) (lf 127555160940592) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 135805726941351) (lf 6272586621870053474326) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3288473609) (lf 85767678558219) (lf 999913479773864006) (lf 3288473609)) (node (lf 103915460059277) (lf 7084369473998944649260) (lf 103915460059277) (lf 103915460059277)) (node (lf 51132458688525) (lf 936838891573641224) (lf 51132458688525) (lf 51132458688525)) (node (lf 2023603) (lf 7305631313796454940698) (lf 2023603) (lf 2023603))) (node (node (lf 14564139157) (lf 15033524320) (lf 14564139157) (lf 14564139157)) (node (lf 1499191) (lf 125357748158536) (lf 1499191) (lf 1499191)) (node (lf 66526963769417) (lf 7231790286609372577804) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326211) (lf 8191210140623480274976) (lf 3326211) (lf 3326211))) (node (node (lf 10805829787) (lf 136348502523990) (lf 10805829787) (lf 10805829787)) (node (lf 4228341791) (lf 1026922976333447226) (lf 4228341791) (lf 4228341791)) (node (lf 53332555800609) (lf 7453340366678639755276) (lf 53332555800609) (lf 53332555800609)) (node (lf 3309867) (lf 8781442903887011250214) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 127557308825638) (lf 1335429)) (node (lf 10805829789) (lf 1008892084880736284) (lf 10805829789) (lf 10805829789)) (node (lf 175926223028256) (lf 981894675970048072) (lf 175926223028256) (lf 175926223028256)) (node (lf 1153045214162190496) (lf 8781650055176219508748) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 42333143932933) (lf 3482023) (lf 999907981276201030) (lf 42333143932933)) (node (lf 1035927981531652230) (lf 864791188308672552) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127007486173379) (lf 1044912088490803208) (lf 127007486173379) (lf 127007486173379)) (node (lf 16040878283) (lf 6494001593950499291158) (lf 16040878283) (lf 16040878283))) (node (node (lf 10403094675) (lf 9060319272) (lf 10403094675) (lf 10403094675)) (node (lf 3154468903) (lf 94563771973676) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 7305703361494888349704) (lf 16040714443) (lf 16040714443)) (node (lf 16577781943) (lf 891813891624452122) (lf 16577781943) (lf 16577781943))) (node (node (lf 120409073885339) (lf 981884783653765174) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015642742935) (lf 136354475212896) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 828747003226963980) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293455) (lf 7969741127546529169444) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483101701) (lf 3342663) (lf 855785096081817648) (lf 2483101701)) (node (lf 2617548835) (lf 126454307012636) (lf 2617548835) (lf 2617548835)) (node (lf 141300197630113) (lf 1117012562409111638) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108474425541) (lf 6494001592850987663380) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 90119) (lf 3416479) (lf 936856487383826494) (lf 90119)) (node (lf 11745468587) (lf 1035933474257109032) (lf 11745468587) (lf 11745468587)) (node (lf 119311039013063) (lf 7010438362724686807048) (lf 119311039013063) (lf 119311039013063)) (node (lf 1941733) (lf 882806692101259286) (lf 1941733) (lf 1941733))) (node (node (lf 1286293) (lf 837764098019508268) (lf 1286293) (lf 1286293)) (node (lf 1450033) (lf 12214435894) (lf 1450033) (lf 1450033)) (node (lf 5839151123) (lf 7305766411889671651336) (lf 5839151123) (lf 5839151123)) (node (lf 1153058410315186360) (lf 8191327230915257237530) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 51129505521677) (lf 1116994971498381370) (lf 51129505521677) (lf 51129505521677)) (node (lf 34638576115739) (lf 8486367065097252634678) (lf 34638576115739) (lf 34638576115739)) (node (lf 6241869901) (lf 7305649320498383061004) (lf 6241869901) (lf 6241869901)) (node (lf 3277083) (lf 891813892295540772) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221666949) (lf 3342681) (lf 936856486444302384) (lf 13221666949)) (node (lf 1351717) (lf 8043681221830785957916) (lf 1351717) (lf 1351717)) (node (lf 15235326147) (lf 114359545012250) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012120989734) (lf 936857584076898324) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1302663) (lf 774704907143184412) (lf 936857587298123844) (lf 1302663)) (node (lf 11068532859376786292772) (lf 1117019159478976552) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8560262138234951729288) (lf 8191047997842755108872) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 974965) (lf 8781541974282720559126) (lf 974965) (lf 974965))) (node (node (lf 12416376981) (lf 13422878792) (lf 12416376981) (lf 12416376981)) (node (lf 105564995960976) (lf 109964048269376) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232775721031) (lf 1071971069651173384) (lf 52232775721031) (lf 52232775721031)) (node (lf 17249018081) (lf 936845490254118944) (lf 17249018081) (lf 17249018081))) (node (node (lf 846764701413179532) (lf 125353386082380) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12953559227) (lf 864793388137316410) (lf 12953559227) (lf 12953559227)) (node (lf 123710025195727) (lf 828759097855049740) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211559) (lf 8191327236412815376420) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740205152082650513412) (lf 3514795) (lf 891817192172601406) (lf 9740205152082650513412)) (node (lf 30239321546787) (lf 1008900880973791272) (lf 30239321546787) (lf 30239321546787)) (node (lf 13490495621) (lf 114361960931390) (lf 13490495621) (lf 13490495621)) (node (lf 8781695141208057757862) (lf 936833394954944534) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11879456909) (lf 1008892084880637963) (lf 1044953874094030918) (lf 11879456909)) (node (lf 130304007577765) (lf 8264961094718503436332) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124504285601153036) (lf 6272640657369000624136) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 135255098540210) (lf 6493992588950267789338) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14564139145) (lf 15301959780) (lf 14564139145) (lf 14564139145)) (node (lf 65424633159703) (lf 14630469708) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549304248486510664) (lf 7969660049559096819724) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3383707) (lf 936857584882204704) (lf 3383707) (lf 3383707))) (node (node (lf 10671579287) (lf 1117012562409111559) (lf 10671579287) (lf 10671579287)) (node (lf 106115691405495) (lf 8265042170506912530496) (lf 106115691405495) (lf 106115691405495)) (node (lf 1585320401457315872) (lf 1044939576550342668) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3522861) (lf 909828290939273254) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 548869) (lf 3424567) (lf 1071957877524906022) (lf 548869)) (node (lf 14966841503) (lf 1117015861950873696) (lf 14966841503) (lf 14966841503)) (node (lf 105015911309487) (lf 1035933474257207360) (lf 105015911309487) (lf 105015911309487)) (node (lf 141302345490641) (lf 1044943974596919308) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1138699) (lf 3457381) (lf 127556101013566) (lf 1138699)) (node (lf 88858040197222780681601030) (lf 12482723880) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56629748359235) (lf 118761215402072) (lf 56629748359235) (lf 56629748359235)) (node (lf 128108608659657) (lf 7010483406417541988374) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 11879587985) (lf 1105960) (lf 127557846040664) (lf 11879587985)) (node (lf 6936768500368374268044) (lf 864785691555921964) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6375989323) (lf 936839991085285384) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 6494001596149522546714) (lf 8121147495) (lf 8121147495))) (node (node (lf 972878685320429704) (lf 16644137080) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 105015777091763) (lf 14630469718) (lf 105015777091763) (lf 105015777091763)) (node (lf 1843417) (lf 828744804203675660) (lf 1843417) (lf 1843417)) (node (lf 3293449) (lf 999913477223727136) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597575) (lf 3506497) (lf 7969786166841337839658) (lf 1597575)) (node (lf 10805813393) (lf 8043555121041219354652) (lf 10805813393) (lf 10805813393)) (node (lf 106115691421857) (lf 136347495612492) (lf 106115691421857) (lf 106115691421857)) (node (lf 15369789635) (lf 7010456383720266088468) (lf 15369789635) (lf 15369789635))) (node (node (lf 95118293082253) (lf 3375481) (lf 118761215950936) (lf 95118293082253)) (node (lf 26940786647049) (lf 1035927976698888232) (lf 26940786647049) (lf 26940786647049)) (node (lf 1035941177349128326) (lf 6124985639985762959368) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130857723248810) (lf 1044928582104989718) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 14161207443) (lf 123151745089547) (lf 14161207443) (lf 14161207443)) (node (lf 7449600047) (lf 1026915279752052780) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573321) (lf 1044931879700398088) (lf 123709085573321) (lf 123709085573321)) (node (lf 1693419988264583256) (lf 7231979445490303877146) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 6862900449933387776138) (lf 1035927978913873974) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9076653869361651925158) (lf 837769591349788726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765570287405265141786) (lf 7969687071156861091852) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227925) (lf 828759099465662500) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483200005) (lf 3342667) (lf 972878686393663536) (lf 2483200005)) (node (lf 3422904355) (lf 8043600157037493141532) (lf 3422904355) (lf 3422904355)) (node (lf 9445602264933327044768) (lf 999873891919446024) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 128108474179749) (lf 7231916391796985692180) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 647199) (lf 3359103) (lf 8191246185913173721150) (lf 647199)) (node (lf 12550791339) (lf 1117002666804314152) (lf 12550791339) (lf 12550791339)) (node (lf 119311039013061) (lf 1044917586049024008) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449927727) (lf 127555698081814) (lf 7449927727) (lf 7449927727))) (node (node (lf 10256777031044682629126) (lf 1008900880973791243) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3288703017) (lf 126456051843126) (lf 3288703017) (lf 3288703017)) (node (lf 14698569875) (lf 936856483759947784) (lf 14698569875) (lf 14698569875)) (node (lf 893021) (lf 7453223284083444187168) (lf 893021) (lf 893021))) (node (node (lf 88521223397525) (lf 981890277923356683) (lf 88521223397525) (lf 88521223397525)) (node (lf 1414162721943142426) (lf 981884780365316150) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1826911) (lf 7453232280287582666764) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 1071957877390688292) (lf 3490077) (lf 3490077)))) (node (node (node (lf 319495) (lf 3490139) (lf 1044943977012838448) (lf 319495)) (node (lf 10773096719422698307588) (lf 1026906483659030556) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15235375299) (lf 792723702222815268) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777095) (lf 972891878654148628) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1695919) (lf 819740903416971292) (lf 127557309071428) (lf 1695919)) (node (lf 97318390292645) (lf 11543429164) (lf 97318390292645) (lf 97318390292645)) (node (lf 12175202411205714526218) (lf 6125057697579801018376) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 974931) (lf 1071971070590697494) (lf 974931) (lf 974931))) (node (node (lf 12416376969) (lf 704523) (lf 12416376969) (lf 12416376969)) (node (lf 3959840787) (lf 125357211287616) (lf 3959840787) (lf 3959840787)) (node (lf 103367511432038939215151174) (lf 5903624713299868942348) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3187075) (lf 909828290536620064) (lf 3187075) (lf 3187075))) (node (node (lf 6375612447) (lf 119855827861590) (lf 6375612447) (lf 6375612447)) (node (lf 12684992669) (lf 8486367067296275890234) (lf 12684992669) (lf 12684992669)) (node (lf 1008928926708908190) (lf 855785093665898508) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408169) (lf 1044928583178731558) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 286739) (lf 3440955) (lf 936856485773213734) (lf 286739)) (node (lf 53328528777233) (lf 10469310492) (lf 53328528777233) (lf 53328528777233)) (node (lf 864796144299327646) (lf 8412724209487914467392) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123709622460577) (lf 972891878117277708) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 614411) (lf 3424615) (lf 972885284000301124) (lf 614411)) (node (lf 88859811120685952352403462) (lf 704552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 5460866824533992112136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108541542600) (lf 1044923084546768918) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1204243) (lf 100059182333963) (lf 130857454665838) (lf 1204243)) (node (lf 8707709974640019669132) (lf 8412580083304722071596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449862223) (lf 6494019600652427411464) (lf 7449862223) (lf 7449862223)) (node (lf 974935) (lf 828755800259641370) (lf 974935) (lf 974935))) (node (node (lf 85231410240267290920763402) (lf 864791188308672523) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015777091735) (lf 16643981398) (lf 105015777091735) (lf 105015777091735)) (node (lf 136904298930377) (lf 8191029985643268849676) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244301) (lf 1044953871543894048) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3195205) (lf 972878685991010346) (lf 1335443)) (node (lf 123705863938193) (lf 105563585773596) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691323553) (lf 1117012562409111628) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007331) (lf 828750302298767380) (lf 15504007331) (lf 15504007331))) (node (node (lf 774698310208405636) (lf 3473785) (lf 999917876880851032) (lf 774698310208405636)) (node (lf 32438747504683) (lf 1008908577555300392) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933166964745) (lf 936830095480487944) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941613) (lf 7453277321781414592534) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 126452897726504) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 8486484153190006341676) (lf 16040468655) (lf 16040468655)) (node (lf 114912791167120) (lf 891813890416492552) (lf 114912791167120) (lf 114912791167120)) (node (lf 141303956299961) (lf 936856484967907354) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 8043618172539877081226) (lf 102259682131979) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9076653868811560468630) (lf 8486340043499488362550) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 828750301761896460) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227927) (lf 7453277329477995986980) (lf 3227927) (lf 3227927)))) (node (node (node (lf 10000343173) (lf 3490125) (lf 7305766433879904206896) (lf 10000343173)) (node (lf 15235063971) (lf 8043618171436002656284) (lf 15235063971) (lf 15235063971)) (node (lf 5033730115) (lf 855760902866583564) (lf 5033730115) (lf 5033730115)) (node (lf 1044961022799544484) (lf 855785094202769428) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1187975) (lf 3473791) (lf 972891881472720958) (lf 1187975)) (node (lf 26941055131685) (lf 126450682921000) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595131529) (lf 6493947543058389352456) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911055) (lf 8191210135125922136086) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671546515) (lf 12214951990) (lf 10671546515) (lf 10671546515)) (node (lf 4362477585) (lf 12482871354) (lf 4362477585) (lf 4362477585)) (node (lf 14564237461) (lf 8191246156226359771144) (lf 14564237461) (lf 14564237461)) (node (lf 1941693) (lf 7305658338692754096160) (lf 1941693) (lf 1941693))) (node (node (lf 103914386186381) (lf 109960223178824) (lf 103914386186381) (lf 103914386186381)) (node (lf 105015911276699) (lf 1008906378532274230) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510338079) (lf 828755799320117260) (lf 6510338079) (lf 6510338079)) (node (lf 3244321) (lf 8191246171619522560036) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1368199) (lf 3318163) (lf 999913478297468976) (lf 1368199)) (node (lf 94569074278532) (lf 11543085096) (lf 94569074278532) (lf 94569074278532)) (node (lf 55530505183301) (lf 114361021407280) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608413863) (lf 8191327227616722354196) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 2214731789) (lf 85767007469579) (lf 936859786455629894) (lf 2214731789)) (node (lf 103915460059301) (lf 126455380754476) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698504387) (lf 7010501413119470108680) (lf 14698504387) (lf 14698504387)) (node (lf 13651122103079349665842) (lf 6051252716781923729434) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 12416458901) (lf 14630871130) (lf 12416458901) (lf 12416458901)) (node (lf 12550824099) (lf 13422477384) (lf 12550824099) (lf 12550824099)) (node (lf 53332287348809) (lf 6493920523659648335884) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260675) (lf 7305766425083811184672) (lf 3260675) (lf 3260675))) (node (node (lf 4228112407) (lf 123151745466379) (lf 4228112407) (lf 4228112407)) (node (lf 4362592315) (lf 1008908577555447866) (lf 4362592315) (lf 4362592315)) (node (lf 53332690051161) (lf 999900281742016524) (lf 53332690051161) (lf 53332690051161)) (node (lf 3195179) (lf 936845490656772134) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1106053) (lf 3162431) (lf 936859784308146214) (lf 1106053)) (node (lf 10625756950164884652048) (lf 900805692213231644) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1581121) (lf 1026930672914759752) (lf 1581121) (lf 1581121)) (node (lf 1013431976446263456) (lf 8191327223218675843084) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1663115) (lf 3408241) (lf 909835988728627270) (lf 1663115)) (node (lf 819750800901554310) (lf 15435874344) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 113812943986883) (lf 828739306377019400) (lf 113812943986883) (lf 113812943986883)) (node (lf 16040960203) (lf 936838892513165334) (lf 16040960203) (lf 16040960203))) (node (node (lf 3422740499) (lf 102263909990440) (lf 3422740499) (lf 3422740499)) (node (lf 3288719399) (lf 8043681230626878980140) (lf 3288719399) (lf 3288719399)) (node (lf 16040730831) (lf 828759097586614280) (lf 16040730831) (lf 16040730831)) (node (lf 7986667575) (lf 7969786158045244817434) (lf 7986667575) (lf 7986667575))) (node (node (lf 120407194837147) (lf 100061329932299) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642841255) (lf 136354072559706) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794139) (lf 6125012663782550487052) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 7010510435711887654948) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1089541) (lf 3227975) (lf 8191210146121038413866) (lf 1089541)) (node (lf 15101075617) (lf 119857237147676) (lf 15101075617) (lf 15101075617)) (node (lf 106115557105825) (lf 1117018059967332428) (lf 106115557105825) (lf 106115557105825)) (node (lf 13134604257418382426180) (lf 6125057704176870785044) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 253969) (lf 3219847) (lf 1071978769453793374) (lf 253969)) (node (lf 10994520700901422022666) (lf 981890277923356712) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 119310502125765) (lf 6051207670890045292552) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315693645) (lf 1044931880639922198) (lf 7315693645) (lf 7315693645))) (node (node (lf 1220755) (lf 819749693805658123) (lf 1220755) (lf 1220755)) (node (lf 12819226791) (lf 102266795671606) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 127555697967112) (lf 1728595) (lf 1728595)) (node (lf 141303956054201) (lf 972891879056801818) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 15944730714125) (lf 1008908580441292858) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711688377) (lf 8043645207327418089526) (lf 16711688377) (lf 16711688377)) (node (lf 120410617757850) (lf 8781370831999322030092) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162395) (lf 1044931881579446308) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074117765) (lf 3178841) (lf 8191210149419573297200) (lf 11074117765)) (node (lf 12013887651) (lf 8043645193033766928412) (lf 12013887651) (lf 12013887651)) (node (lf 13356277955) (lf 909808496441638932) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 7305766418486741418004) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1302667) (lf 1105931) (lf 1044953873557159998) (lf 1302667)) (node (lf 59926403964965) (lf 1008926169741606952) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668906121) (lf 7453178234893030866952) (lf 128107668906121) (lf 128107668906121)) (node (lf 202317522370608) (lf 936857584211116054) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 819742003734659206) (lf 12886007872) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 864788446912544912) (lf 125356808634426) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14094467220) (lf 972891877848842248) (lf 14094467220) (lf 14094467220)) (node (lf 210014640652350) (lf 828759099197227040) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 846764701413228692) (lf 119852807847947) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 855787295844155546) (lf 8486511180285328752694) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6376054863) (lf 7969759128750899150860) (lf 6376054863) (lf 6376054863)) (node (lf 3195173) (lf 999913477492162596) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740061023700435124228) (lf 3440993) (lf 1044953872617635888) (lf 9740061023700435124228)) (node (lf 1026915284114751620) (lf 94563100622888) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490495683) (lf 1071953476190060592) (lf 13490495683) (lf 13490495683)) (node (lf 131407143297191) (lf 828747003898052630) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288604689) (lf 85771235803164) (lf 127557309087814) (lf 3288604689)) (node (lf 130303739125901) (lf 7379517379178834346028) (lf 130303739125901) (lf 130303739125901)) (node (lf 51132458639373) (lf 7969732104954111623176) (lf 51132458639373) (lf 51132458639373)) (node (lf 1859795) (lf 936836693758312474) (lf 1859795) (lf 1859795))) (node (node (lf 12416458889) (lf 15301640199) (lf 12416458889) (lf 12416458889)) (node (lf 30239992635415) (lf 126457259802696) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691900407449987498056) (lf 7305577262904345001996) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3449251) (lf 1044939577892519968) (lf 3449251) (lf 3449251))) (node (node (lf 10805829783) (lf 1008926169741606923) (lf 10805829783) (lf 10805829783)) (node (lf 4228309039) (lf 8412724206189379584058) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348696) (lf 936853185493450764) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3375405) (lf 855785095410728998) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 8191327237512327004198) (lf 1597573)) (node (lf 106113677910173) (lf 1026906483658653724) (lf 106113677910173) (lf 106113677910173)) (node (lf 1441187619047604256) (lf 1008916274136924232) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1859683) (lf 7231799298206673846292) (lf 1859683) (lf 1859683))) (node (node (lf 42334217805837) (lf 3539313) (lf 127556637884486) (lf 42334217805837)) (node (lf 8486322024707295297670) (lf 900819985864507432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 927851487757353094) (lf 5534689829625983565832) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040878251) (lf 828753600967917590) (lf 16040878251) (lf 16040878251))) (node (node (lf 12013707411) (lf 9060401192) (lf 12013707411) (lf 12013707411)) (node (lf 4228243499) (lf 981879282807177260) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 7453277314084833198088) (lf 14966972615) (lf 14966972615)) (node (lf 136356019617974) (lf 909828290133966874) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 102815008776339) (lf 1008906381149601846) (lf 102815008776339) (lf 102815008776339)) (node (lf 135802505322663) (lf 126459138850916) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765570287955625001034) (lf 7010456379322219577356) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3326223) (lf 1044926384021225508) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630585349) (lf 3457353) (lf 882806693846089776) (lf 4630585349)) (node (lf 2885984291) (lf 136349911810076) (lf 2885984291) (lf 2885984291)) (node (lf 7121298999747529801888) (lf 1026943867054456918) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 128108474425509) (lf 828753600833699860) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 253963) (lf 3441021) (lf 7969876249829001691198) (lf 253963)) (node (lf 102815948431523) (lf 1116998268757737512) (lf 102815948431523) (lf 102815948431523)) (node (lf 128107132035271) (lf 7305586267904576503816) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941677) (lf 891813891356016662) (lf 1941677) (lf 1941677))) (node (node (lf 1220741) (lf 864785690750451723) (lf 1220741) (lf 1220741)) (node (lf 35737416622125) (lf 12214517814) (lf 35737416622125) (lf 35737416622125)) (node (lf 1794259) (lf 936853185225015304) (lf 1794259) (lf 1794259)) (node (lf 1153058410315055288) (lf 1044953871141240858) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10478164982626875818004) (lf 105558217064459) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 34638576050203) (lf 900819986133090358) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241869853) (lf 936838891842076684) (lf 6241869853) (lf 6241869853)) (node (lf 3293467) (lf 114361558663204) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221798021) (lf 3359067) (lf 7969876242132420296752) (lf 13221798021)) (node (lf 55528088969251) (lf 8265042150715703230492) (lf 55528088969251) (lf 55528088969251)) (node (lf 13624729795) (lf 999883787524096026) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777123) (lf 8191246162823429537812) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1433735) (lf 10470088732) (lf 1044943978355015748) (lf 1433735)) (node (lf 90673421184014633310388236) (lf 100067101294636) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8560262142083443769480) (lf 1044919785072312328) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 958563) (lf 936859783234404374) (lf 958563) (lf 958563))) (node (node (lf 14563860629) (lf 1105996) (lf 14563860629) (lf 14563860629)) (node (lf 105564995944592) (lf 12885524544) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232775720983) (lf 8191327221019652587528) (lf 52232775720983) (lf 52232775720983)) (node (lf 17249018049) (lf 1044931881311010848) (lf 17249018049) (lf 17249018049))) (node (node (lf 1302559) (lf 125351037075467) (lf 1302559) (lf 1302559)) (node (lf 12685107373) (lf 864793388808405050) (lf 12685107373) (lf 12685107373)) (node (lf 123710025195679) (lf 7010555458514021908492) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227943) (lf 1044953871812329508) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9740205152083120300038) (lf 3539297) (lf 909831590682116158) (lf 9740205152083120300038)) (node (lf 30239724216359) (lf 1026915279751708712) (lf 30239724216359) (lf 30239724216359)) (node (lf 15369543813) (lf 114362497802310) (lf 15369543813) (lf 15369543813)) (node (lf 9076843046387410583718) (lf 7969687076654419230742) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14026940557) (lf 1026906483658555403) (lf 8781623065464292442182) (lf 14026940557)) (node (lf 103915728511117) (lf 7084387488397454164012) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939107644646129676) (lf 6494001586253917896712) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 991349) (lf 7305649328194964455450) (lf 991349) (lf 991349))) (node (node (lf 828750302433935496) (lf 15436144742) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11437512784544503578662) (lf 15033172044) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12691900407449987498056) (lf 8191020978444014092300) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3178761) (lf 8191246169420499304480) (lf 3178761) (lf 3178761))) (node (node (lf 12819095707) (lf 1117012563415990362) (lf 12819095707) (lf 12819095707)) (node (lf 106115691405487) (lf 8412616123096857378880) (lf 106115691405487) (lf 106115691405487)) (node (lf 1585320401323098144) (lf 936856484028383244) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3178801) (lf 114361558679590) (lf 3178801) (lf 3178801)))))))
set_option maxRecDepth 524288 in
private def p40540 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a8e3ca80ca84f309e414448a3917a228c37752a187de2a6a94fc063054600f403b51f181e60a9418b87e380c6487c43787e3050e003c00291f0a43f018c3c387b3243d4846908828ca3ef032c8fb8218a53b0b341ab529ba42a1eea8fec015019647f43b447f590de1fd294cc24b061920f640e883c8fb71f6c065529780ae0bc494ac24b04dd1e5e3cb80caa52703f41ab5291a4860852903c249240d4a3e02d924ca51b1e0c3c7528b822a0512158c3bf05614a262dd85390b9216828efc06f23bd4a1e0ff9285865a1042941c0e324e14a0604682b0a4ff497415487e9115d497637f925ca4fb041c21c926aa4f70fbc20d527986120c3c07e926aa4ef232c406c8bd10191eae3d588b50f4604ca93ac06301e6078c10a814524e748543e7527181a20d72937c10706b9127e038851308ae127a936c7f510de1e42935c32b06b948d604880fd05f648d2934c2370c39499e40f8822a4cb0cac14b52638e4a49863a488a9117a22ea3f4c89d0fd1497e2c38552a3bf0cac8ef525d8e0a1c9292dc8cb10c322f443052598d0a19328cac6c30cf522ae1a6841a903f22b4455479d8f3a032a3f6c7ed232a0d42405c41b103e202a92bc2310889495638785cd0eb1494e0ff8414a4a30d8c1f983c2918f232446391c2a49f145c074477381f21dca926c24904dd492e0be81710aa54926033879b0fc2032c366828e8fdf0acc06591fd0fdd491e45a87eca48b090432b828e8fbf22943ef52438f9e1e0e4528782a477019c152923aa48308ac2f3523f80ca032c909814ca47b2324405523b807601da3c6c8b70f1948e63be8758a46f1bfc3be91c2a46b015c0555225811a019c1209225056648ce3ee9231916e1fba908d2110fbd48be0339224a41f07840da80cb01461f6e3ca88b50f151dce048804d01551d9e3ed87e30ece1dcc3bf883b241d48b63cc80ca8edb032c3ca87990ece1db43bf8837241f483c03d522b8196123c3cc9229914a20da913c7e310de20ea912c2410511488e22885650929488608a8770a43f01dc0018144a43b01448b9480181420d443c688b71001486e04b92198a2203a290bd21301951dc63b880caa42b22943d752138f5e484645287988ee31dc43cd48038ee6200a907c007091d483645a87aa84c309841328aeca417019401e80f3241301dc8f2c0cb23ca1dfa903c33700de0e3414b47bd91261ef23d8c4cf09ae15423b8c7710f6205128f6d1ed0fb548160f48144a4071a1c13a5201916a1f6a3dcc8b70f7147fe28d85ea906722d441951fd916e1e5a8fdc7cb042d47e607b8215019647de8f287ca8357024c0d551f581a20d5a8f9c7b111261f828f8c14500ee47be3d591ed916a1dfa8f5c8b70f4947a63b987e284f31f8c06587730f3909c6138801d04f106be04981aea3cf090414341af824606ba3ffc35101961ffc8f2c8b50f29478e06880d308294786037833723bf092414b51dd80de0cdc1248298a3b7233c44dc6d70ef31de444d51d98e0a1d5c898d1310e45475e03884570945475600f803304dd45560299154a3a71d5c3bec8c70efa22e645c8748a3a311ec2a851cf812606ba8e6c51f0bd544ce3829132881f0ed439f440d881e038c20651cb81ca1042404c57523391dee3bd8808a393094c12a86fca38f16248e2c6890e75470e3828758a35346a4405477791561ddc411841aa383042411c51bf8a7e154a8d8c7490bf646c445d51bd8e361d7c1d9873ea377460c01a51b98ada154a40fc77d103d46de3888758a36b207c402c8c9100946ce07385e8a36322f443a51af844e46b609e81d6a357219c43e881290bf232442f51a99192229a8d3c2310c3921464648850a34b0ccc16551a38b0a1d7439d51a18eaa1b548cfc8c7119222528cec723233717dc29ac8ab115a21da295c52b01aa14d28ccc24d04960f628aec45f22b9465e3ae8742a32b22d43ff519387be0f6240bc8b5102d46461f18750a31f01c424f518d9072462e44987b0a3131284330c6610cd61bf28c3c0db01c200d28c2c749110a22b445f5183849a093c37e518180e2146424f517f80e21cec38c84a6a2fb148c0744e239cde388c2b08e5ea2f707ec2f151798e321d028bbc5cb0bf521ae45a886aa2eb033c06e8238a2e701ac26a8084a2e3163c3a1516f8c1245b628a8532a2d70d748b4c0e30471459e349868f0e321bf28b2c06b020602128b1c06b099e02128b0c10708720d728afc32f0da5457604b851909e1456e3098750a2b3181c3a851578ec21d428a8c09708b245422f2c51300e212d422b84a08bc3179407285e0a29b144c8a6515580d604142658084a2a707ec30485150bcd454628884f0a29f144c260849ea29b1304299514b8e92106c45d88bd104145261f38750a28f0f943a851458b3e1d2442f88c91171450e12882caa2831bfc3928639227f22a4441c8bd110544f63a487fb113a230289dc6fb0de607f40ff83a8a27316ec2d05137824204ac0eb45278a4e14a407451358dfe1c1434186c322671c943ab9131914e44be46488c6a25b1d741da912b8b261cfa894c12b0351449e37b86f30cfe19e419c8296a24b1bfc2ba87288e4f1bfc3858726a24715042a18034a2431ad488fc3490db544761b183ed0781446e1288331053d44662dd85c90a72167a88bc6b30b8213e288ac3490d6a0b72391c6ff0e45) (q (ReplayFast.packedGroup 6 0xcb410392dca6eb081c8be53738da64dc631586aaa6df1134246536d8d7e0c3a9b5c11b02ad4c3e101806d261d4da610b80a326cf1e343e65365807206d494853638a464cc29b0c51f094d45f619d917ca6bf147c252535d8c4a1aaa9adc62b0cfd4d6622b93578a3e463a9aac03901da49b29a9c375081545ce0829172a6a300e403b534f836e04ca9a6c481006609d29a5c513231d4d268c18274a68f051c9a2d1f3051d4d0e289852ca68303ec297533f8b6e17aa182c0d301a21042181c30506061d4299ec7390caa1a4299dc42d0ea14ce622b918ea66f00cc24053358aca05328fdc84123f54cce3008532a3334664137533186761b4a997d24524594b7e96f8216a65b081c2f1532b88ae129a994c02504dd4c9e16680aea64b09049009247050e0ae41ba93238776102a990d2b105654c7e8c18276a63b148422b84a0a63706c40995319a4764c5e01d87a486171afc184430786161d3c18353158d6221f297ac33b08214b8610a92dfa48a1f3a966c7a500f14ae63238270a56b03fc05752a98f4a01da951c6bf061949b6050926d05651fb604682cf047e1fb2924c78f248b1e9c09952278e9220a420e445b88ba116c37e522580ae0c14057522380ee47bc90252118676104a907c8bb10f617da400c0f100860b6c40043ad909e22ea1d2c3a50dea0eb2905d227091d1e6603787988fdb0c543f64801811220023edc0890fb509e60338278a3e3019c9085189864a49228b5c0ef241d232603891888ecf01a43b348c583c6482a158c08d0561230e04792cc91830c8c95c48bf80d2491245ec507244522de083916a916b078c97a48ad80e24b82452c07125bd22860f192a8913b078c8f8489381124ad2448c31d2449223e02d826e80f7018c03d407780c601da03ec06300f901e6031807880ff018c03f418f8116063a143c067050d029604480a4856f023415b42b3811a0aca0c8c08b0321064e0458192892301a4248448f80d2123a050c0890141139e04784e6891b01a4246449580d21252249c06909250a2e033828a851f019c147428980ce0a22146c06705190536032814c828f01940a3414980ca05220a5c06502950516032814489cb023c27240a38112028a15cc08d057113a604784e88e4b1bfc39247298dfe1ca215ac08d056918ee380863a8c6f1c0431b46398e0218e208cc8ad02312236456888e90ab22b442a4807915a201a442c8ad110921f645e88a0909722f442547f9917a1fe23e1c8bd0f851dae452876a90b3229442c47a7914a1e9a420c8b525451d9645a8764905722d44204829905620a240ac82b10291ff641587fc8fd720ac3f547c990561f2243dc87d10f5219e43e8866909f21f442747c790fa1f1a443c89d1121213644e884c907f227441f4871913a221a377c8c90ddd21be464888c903b2074438485d903a2172418c81d10611f6643787d890b7224c42d47d191261f423b4c8b70ed120be45b882e8faf22dc3eb4749918a1d2245dc8c30e91228645d87488f4323043a44775917e1d22377c8a10ddd04663d08118802b1dd400a476f8ede00523b5c76b00291da63b480148ecb1d9400a529181e6018c9485313877e07ac18f83faa3cf019c8f35205822a0194902530983c24c22968c51325a149960379264a38f1c648e351a5812a46928a7c071229d4536082914ca62304248b744f1812e13c2059c091016502be04880ae852f01bc14b429f80de0a7a14dc06f05350a660378298853b01bc14e42cb812a0b2a8a1c0952285128603884a082af01b40ab40ad812202b2055c091015502c604880b0810b01ac0425129812644a20d4c0930351069e04981a6835b024c0d644a380e2128a252c0710949460622f9180a2cb01448b2521d820a487288dc06f22354c3e19d924e8fdb1fb415947a58f0222dc3d28132a61b189c2345291a52201da985c2cd04dd4c2604581130366063a983c63100691fee44e87faa47703d491d5305863203dc20c8350a4e707ac945927304294c0e06986d28f5f1fc445287af251707ac033837925154c063238480894f01c425352ff83f617aa97ec60525f707ec2f452f987be0f5a40dc1090a5d111e437881a887f111c3a6843e908f207442347b7916a1eda97bc08901e20b6c02180a0a5eb04440a252f3861e4bc607e835ca5df042c1d8835ca5db024c10092dca5d7047401a52e983ee03a2973c15102594b9606880d50bd54b8e035805101091e6e28f868281971e6c06552e1898a021296fc10b0a2603a296ec10b1497145407447db8fb60292520ca4107e2292a952c32f06b91e6603180cb00c61e6445287af254a051296dc41904294b66046923ea5af20cc3bf52d5913e20ac4148420a5a71ee441a52d180de12fc33784a4a59f49cc10c52cd88a213a2908d2110195479e18e91e6a597042c96352c9906a210e45b8842a58f025419480e88f2b018c0658795116a1dfc03d800504f1484e0659213028d20de06587950f3222d4452877f106e01e4003848ca58b03f4961c06f065603a295cc1eb01164ae2960c0d501ce0d6a95fc5150bd54af628a86010bcd4aee1bc87e2a573045495bc379247d4ad601c80a4a56703541ae52b18f061fc2957c0cb0f321e0c03d52ad8c1e14ca3cfc79f01954aae166835aa553018c0a352a781a2038c1ad52a586ea0a5a3b6c0630ed9) (ReplayFast.packedGroup 6 0x27c6e18d8506f23742478c3b7130e53f416680190056248c1378efb059a0364066835b29da23c4385950311cd23c604b809526ba23ec47849d9a6e61aa2478c8f1031a276247dc6bb24c623ec4fd54ed81b6035c04b80930bd216d277dc2cd003200ac77d94ed1b3609bc6ca4efb81b20b340668091012a024c6cc94fb1df60b6c1ad8f0c9b37024404982d5059e366a6ddcdbb05a23ea2491d4fd11c6248c21a950b12df4ea44b7550b859a0064015826f012e02540c68d9526ba5426485826312f950a6a14880e92471d8416680d901ae03341ad8415088923ee048926311f6248c04f834704c636e2931c6ff0b7a498aa76c2cd29d9541e11881d8aa0b08a409e81d4aa0706344ce550194024ea604b8093275153fe2e087749b2b024404a80931b2a3bec1688efca9fb0f94048809304520762a7dc019005609baa7cc0d70052055aa7bc8d110f617ea32fc65f0df953d63d094f38ef21b52a74c7a110e218da718c30d01b203341ae4e27803200ac13a489b91361e826d8cdb11c4d1dee385877a9b6353a471881b71b61389e7138ef29ee71acc45d477b87021c8c3bd88b2934b025c04a86b9134937e67958f73036a37e24d2d35d134953c6048809304560762a77c1b903663692a76c0d9019a0d6aa75c7790f41389e71381b91b3d53a60d981b51ae5539e1988251053153968f78144a9c70caca6e54e180b202ba12bc25704b21bf2a6fc08d062a1e72a6ec2490531536e95a83e7015953662f494d781a214c2a6ac50508a21254964d2c909d1534e0858530a9a3019c11e8764a71f115c9c754cf8a12114432b8494a99b045490954cb811e141c42054c981ea3ec2a63c0fd05d602baa62c1ff29870f440d354c18e1a1d5aa5fc10703f203a2a5ec43906b152ee29084a4a9730ca41ad54b78a2614baa5ac32905ce52ce12582caa9631ac4a3248c7918e229a89fc63b227e1c92a57c349229552b636b94ab8ef222ba9e6d3cd091952a692d85a0a94f13c435654a590ba1e22a51c10901f635ea0c7c1e9022a063aa50c32d0815527e43d88baa93b1824296549b809204caa4cc095066603a2a4bc337052d4b3625892cca92b044408a8d64a92704a48e754918ed21e02909c06524254a6e08881b703d2063c94d8146a91f4ac4940548d85a2522e1209280a913017ca43c64704e9521602f8034a90708fc16a9280a90318b438e86fca8ff194436080b2a8fb0c5411f82cf056551ee07380d505320074042547983fa048c0ab544d8a32513290bc1e3242e052aa3bc1ff07a20ccc205547587a24692a39c3eb28e30ab41e9546f81fa02ba1afc6050b650d661af80d306b151b61fe836907a5519ea338448a8d71b1436b54698b26465aa24c2372891519e9bb861ca8cb188431c546390f62342a30c5930c31517e3af8750a8bb04740d3545b8d6222e2a2cc6f70c95515e1998412a8ab14fc2a854538b0a46faa28c5230da5513e07f8530a89b117c250544b8f92070aa24c61d0c3211249bb8442a88f1b043a854458d7a1d42a21c3e728831afc3a8543f8f421de436d543d915249722d3c5d10b4d50ee29f8556a8730fbc1e254378d661dd2a1ac47b0ab150ce3b08614a8630b0c8c9542f8b8e16caa16c70528571bfc9315429903e1c92a13c6250d4950961188442a8470fac1ea54218f8e22eaa0fc8750bed50762358550a83706742d945a38b96168aa0cc6b309f9505e0a08556a82b18a43138034a7ef170c9fb54138a7e16c2a08c19d281f14fc2d952678de21942117d26708390886117822101d1503609e8552a8170d24170540987be1d42a03c58323a1501616186a6a807219c2d254018c4a19329ffc3dd0ea14ff616183d2a7f7023c04484fca7f3498439153f7811602249fac21103814fce9448863103e1c8a9f8c33307a2494a41dc067107648a48f493efa45a002c14453ed811e142442053eb812203ec07453e9803609ba25bc457096e463a9b3c21526ce02829f3c05901594f9602d8274a6ff04249bf53e3891e4b5c03d4ddf86360c9c6ef53e183f6042452553df80ca159445e918d02994f76020806501de4f6c45a920d0f154f6e0dc80a0a7b30c6420c83faa7af18ac35253d5863210643ce844707f54f4e07884f3008a02929e8c0f109e601143ed53cf807e12b424793cda5ae01e29e5c04702614f2602680aca78f07f409181a6a78b16ac89453c381aa18ac99853c18b22185a9dfc0a126ce085a9dec10322c7014c8b153bb83de0de40a253b9823a07d40e381a6a4db0c74120926ca6bb1af49ae53b786b64ed6073852ea767042c1ad53078c664c1a9d8c5970bc54ebe30093ad8a2a17a29d5c5970bd54ea629f85b6a74f0c0421b446388c6118437e53a58c1e14aa9d1d1f302894e86196842927214e7e32a84a2887b4e7c21bc43d086e1d429cfc1d322b60d749cec0e70a6110c628984a0884b10942188750a7370c040575399897a463a9cbc5c9042d4e561ba8412a72708f494f91ed050d4e46085835ca71f12e4250538d836a08529c5c06d040603a29c4c4350ea14a3603c928d014546d68da841aa70f1894325537b8822104c1f0937aa70b0cbc1ad538389ae060a974c06d25d14e06085852ea6ff182411c537d877e0c7c3db924726fa003c15c537d877e07ac0c7537b86d20f629bcc32d06b9100620080e8a6ef))) (q (ReplayFast.packedGroup 6 0x191ca9252498372492277ad56b1dea06dc6d9556b837206cc6d055698e0a1d52ab3c3790646485aab2c5750ade27d2a66c3e1082134960f494cc9a1701bc0358d0b19f20a8469255638c861202924d2490145558646d9212aabf004c00293e2aa6f0f84a9b447388e620bc3c048dd8d72237239ec71b07661cf2aaec34d0841556e2b08e90a79f11349e7555980e201bc0358d052aaf3e641538fecaa9314fc2f1554780de01ac6838f9b054e3fbaa96c56f123d267ea96899f0d0a551a4cfc99f0ade5522a96d52d2a8f005c012827501be033c038806d06ba555c15182a51f5a3a4c7d885612a8e5522a96c6850d1654b2aabc0cf01be0d740358017004a09d4aab8ceb19ea551c4c68281069a272a4c6c34d1319555e03582a11a42551c4a5828112fd555615082a31a45554606e807100da3b8487983790cae433c9089108940b0d74836499f933e0a04502554781c2033caa34d4faa8a353aaa3c6890a65353eaa383b70b1a5544037901f00da3ba488289651a9e551c06f80dd076a5554486837908264352aaac2a52aa74e4483a555180da554477180e1019e14c2aa8d547076e01bc03889650ac2404c87a858d1a9e551c06f80dd076a554448683790826431aaa8c06f00e2404c06f82a52a9f4e448324d4f80e201b40358d5f198a15846a7554d8d1609d2aa3c58d2a8a551aaa5c06d00e203840678533220a3b8c87a84af0ac2273aaa3c06d00e201bc85790a9213a3b1480185612a8e1c6438d954993e62654140891eaa8f42bc038909d00da3b142b080df0e7e1d7c4e09391123e0d34824554581c203742f45113a046440432b9112aa87427432b90b6aa831b143aa553f87e246dca9ec41b2a7720a446955398542349aa9bc19d03ad54d606f80cf06b954ce037806b2a63356c80e82a31fb154be15282a31f4d54b64c8828113a554ae038806f2a53188c33f5527854a4102a92c017004a09d2a91c0e1019e14ca9ecc1e527b1548618b82788ecf1d9c144551f8252047c0eb551d87be0f52a8dc44d09561232a8cc23d2a2f0c941445515803e009c016803322461552a89d1870941544629084a0aa1f18ac3564f5f8cde53727a9cf5f054a3d4aa86c6cf0c5619e2a85c45909e1542618d80f12459541e2d591ceaa0b472414b550387c21d42a7ec59d032553ee0f48115029951b607d81c90155512e23386fca853033c066845900ba00d29b8c5ad22b94d9618e828ea4c7049c0ab52578b2e06c41dd818d035633628c8c0f901093c3623f805b0ca107360e6945c9df70f74a364dc380da01ac11b818098bf01bc14c802b01d1280645488830c6d27ae35b89ea93f31d848c849f18ab2150424049eb88de18da4dec74f0e96495a4ddc1f9293126e60ec81d7136f015405748f78c4623da444c84f111126d63d0884d0a0126962dd85cb0b3d268e2e083ad222d262e1f8841c929f161c8df494980b202ca4a1c097012a4dc2445cd011ff212b47fd47eb91161fac154493d910a226249cc281200923ae38c873d8ebe1cf2473c75f0b1a1cfa16cc2d911ce26f44c5870b0e4a23ac37f893d129e4982481c47b09b923ae49c89b713f623ac2df8902927316ec481d3a91369239e16c898b11e21d7c473894312061cf449c89bb012e02549ae89b9127a036406680190056245c1ad8273068e098c1408f92927324f406d80d9019a006401586890d0a245c1ad8533137209cc1a382631f6110be428856885b323c4217876112720b624a1c8f10ec224e6895890381b6036404b80950de21c644a242d9885e27ec16c88f11292240c048809313ca027c9d48a01031a367247bc6870c952376131863a885f23c446e89a311ee0f9406d80d70122025404993a903b2250c2f18def1e4a40c41df82d1210a10bc82448f79346237447893a911ee036c06b809313d6178c49c49a3a75223744f585cb13e1267604b80930b6926669c28448932707849b248dd91ba23c406d80d901ae4ea42f1841513260fcc84249938ba217344fc496f88a247f249cc18d1e49239e06c802b052d238e1b986fc91bb23746e180910126238ca8288e691c706344d185bb0b2e24e44d280db01ae024c2f18999251217244338c5f117523764788dc313f6239c0c688e312710b6647888dd29fa0b6447393a9133a0634471c0910126367404f899285b353e447888dd29fa238c4b786ff01b2024404a802b012616fc0c683631e1e367473b82d90e9220541e18379052e3c22717d12f0ead389636186ac928b1b4c35649358d861d5a47dce2f1c4a06d46b848dd91e20364048802b01264ea44a2829711ba24e41b1870b29f2024c0c68e771e120de447d48ddaa0a2372478c8f1126936ee385942a926b36ec49a4dc3a75226726ddcdbb0d7e0f8c0488019012a00ac13a830e9b7736ec21d83e3288d36ee1f18d9b8122025418683070d82389a4aac5830aa123c647889549b2b0244049813d03b527ee1f280910126541a4a7c097012a1ae49ae89b892471bfc1f991329223512c3a448fba8520f0a478d4f9059a025c00c8095005623c421c842b02ee23ec4888d9b1b2a4d74139491181b200ac14b8095012639d47828f0d1e2233341bc891091f753f447d4911854a244247dc42b087203640158297059a025c0488019012a09bc471894f11f60efc9ae95091b7523ee048809512c6) (q (ReplayFast.packedGroup 6 0x11aca1d536983724da2acdc06b2b2701b40c052498de6154a720c04101de4922340c6f70aad0dde25480e1019e1a04299837700d634c41bb8e40ab2301ac671552380d6356a720ce412b211a062c386809cb701b40358cc086ef1a042c3845306ee1a04038909902ea3972723c379113939060ba86809c3f0b6c0524c798c1e548a46dc6230c950df6457872886ef12b41be95930d0212a407080cf00e2387c720956f0a6601bc7fc8c790aca07c4285856d00c2183c7b1859301e6236cacd89f506ee1ca4a5586d89c830df425486812b2612b470f806f02ea390472d87392b46566c7234e1f80da3af40ba8e1eab271a0425480e1019e153cac98e6b2b3f161c29655938d0212a401380170a9e1204acf837d01c2033c03586470b0e14b4657806f00da38847218e3b0aca564aad3c8352b4b210c27355a3940a4e26a9a843b88764e22acfc0712b3e39742a786808cb31b1432c55a18d8a0fc4a60559f8d0256662c38452ab2b1c2439155938546247a340c37d00d61a04ac295872b2656646ab959f0b8e01ac2ae95a113da05bcaca559f80e201ac6a5559980e201b4acf89252b463b5c830855f2b31568e03890f2ab4305bc30b559f80de01b425790191dc2566c836559d81ea0a9418b884124261dfc0018076ab371594accc2a5123d565e2af891e8d031a04ac2959380e2564472e84af1ccd56460358cae8d030df434095912b26561aacac5f319c5564e21a9534ab231d343a785c70952038406f80cf0a66186421b93908d0312a434082452b0d563eac2958780e2561c84c84af214d43b60358cb31ab51a061be8681087654d286fd0df096243f2739c4ad095e43b2340c5c70ea205bc30c86812a6932ce25791068d0312a4a91806b085232cc739958f076e2814340558f80d6355aab3c56513d939ce285806f00da01842578f8520323b8486780f30aca236cab34cb38952548c03890f7076e2812340c4af1ab5181e120827886fb0df43408cb31ce6181cac7558984d218d424046078c0e56142579589214d563e1be8681196639cc30380712b0a562484c558d863a48baaa9c2a32725553e19e82a52ab1181e06f80710ec25634aa9958f0c0e553aac7c0712a6a4182aa9c76101be12bcaa986072a6a41b2aa9d5532209563625480e1019e01bcac684af2b1e56442979104ab231d8406f80dd00da182c3038f851dc222741ba83790826433aac7d01f0c0e4062ac6c07100de563480986071249563618b82a52b1a03d4ac781ef2575563e3ae958b12615636038806d1db2181c76b4e7399661a041be807100d656146a5806b1aae561c0358e7300de01b401284ab1a0e33046ad8d470ac255ec67a95890ec21d74305953519c63484150893101ee0184382925d114e44bc3aa87590a1a106446c9566ab17231c92e558982de1872ac3c06b1a6156162548244ab070f7c0d34d499aa212ac6a4557d886a4e42ab8c2a12a4155961f18310aa97078c10c554999e632dc2b08cf6a6670b546874e7389520384067806b0a5e356272fc0df019e0d6a659c5870d0132ae846860121211a061be8681195612a407080cf00d655f4340817506f932ae2a78caa99630a8c7df46818952038406e86810bd2552a340c0e101ba01ac34085e91abd32ae25480e1019e01c40ba9570993f55242a846818d02353c64f8a0699470de48614c9f8ae627b2492c07100de40421bec07106fa3974035807106fa397c03684530c0218240c044538952548a1bec4a901c2033c64f84af06fa39c473593331ce50df664f868109520df4a9184ad1cb2114ca928e3a88a701bc72182a312490df62548c9f095e0df422985871ccd114e07080dd0c0246fc2f5437d9cd2091607080cf0a5d090e12282430ddd0dde32b8325245a48a424a801108aa114c91f837d06ee1c8c37788a6993f01ac659806d193e32ac3409565194605ec6588561195e18244f6556580d601b410481810b0e01acaa28cb28d0312a407080cf00d617b434095650a6632baabac8392452462c9168009028d55962f68d4f2aca1a0425480e1019e01acaba957d8a6634c2abac1750d0201ac07080cf095214cc6ab55398c461932686d5391a1955ce4808211139945ae34986910c461942502c0df019e1a4c360835a923b022c8b546818d0224740ba9572923b247434084a9004a55d4257957d0e5222c443d85fd0bee16ec2e18a052af651544b5558190861f72abfc3232575281607980e101be033c037806d0a663b8480c8fd503c600f4151823d00ee4a443bf841724022814037901900da3b8418b889d2aa30a241ba9550aafb55d425784ad123a1a042548d4f01c2033c03780250a664064871957b1faa0a8c498557b8c8e4f92abacd4f2aca12a407080cf00e255ea48ec6812ae62474aba557b8a6643caabacd4f2aca01c40ba90fc923b1a04ab984ad095e24740ba90ec923b12bc34084a901c2033c2a78533220d1a0625480e1019e24742998e6a8cfb1a04378867c923b12a407080cf00e224742998e5c923b12a425684af2a46396448e8d4f0d2524760378e431a9e191c71d82a31262247439485c1233555ce25480e1019e55cc2998e50aae755d425480e1019e55cc6a79564aaf342c4abbc4af213d55d625480710a9e548cab755738a66429aab8c5332adf4264ab6c4ad211955ae0068494aa4b) (ReplayFast.packedGroup 6 0x1dfc9068cab0bd2384243fc73901e612a401d8111037221fc95495a32a8d21fe39c80f3095200ec0888061090e1f6491d881dab463ec23ecc1b92469121e04484868f5312a4256803b022201bc0308f7b1ea23e243d48db5011203b4a928f49090f08f4243929f090a52423d4c7a92a4a3d223d4c06f1ea200ec1518613847a1ea2243c23d05460224076929f0efe483490094d1028e121c06282888bfb0ddc236812f00de184c25784ad0bfa5614876901921c6370ca9a906d01ea48ec15283170efe4804a928fd5272608f4aa845fd86ee184c236803b0222181409780dd019e01b403587d90bfa159465587ad13ea06048f583b7263608e22fec46d0fb220742548613095e0ddc0888605025e01bc036806b1a9e060410485fd10fe20a422990ed203223cc4e695a320da48ec3bf920d27761072479c06f203210e483682a51261207650395671a9d1f6625480e1019e14cc2368613095e0ddc09780e101ba1f642b29105237e178a3ecc3770c2611b401d84af022204bc036806b13da1ca40c088b1041221ec2fe85ff1956170c3d5461388da01bc03587d90ac2184c8768d07103a27b42ba860513da27d41db83b5133e54b240ec46d0fb2184c1bb8561025e56ac09780dd019e01b40358023002e279c0c0822b11e606a492b8cd9253602b464c461386ee1f642368561025e01bc036881d0412114c2f686130c12370c4e0892513ea154c37986fb194610741f583af07e22652651c8231937207c92e49258ac2044409780df0e42247c2bd85530ab2215c379920d0e7632ac9c895251a152076097959a8fb30ddc097806d00d606040358d5708da0ddc25480e1019e14cc08880dd019e01ac01180170bda18246af81f10a16159465587b50456207447985db0b2e06a466d81b7015a326a302c06b0c0a3af469846058c0a03cc07a80ed09521f648228ddd1ede3d5a3ecc4a901c2033c297860501da37b407989251ed11ea60678027002e120405790f10c6a0b343d487d904d1249606f80cf06ba4e9c1ad460580e201bc30295852ade3ffc855929f2a4a3efa302c4a901c2033c03886052af242ac95695ba8c0b1dfc906878108da0ddc037806d194656ec75e95871d823ffc08893bb210224943028cab215124961bb806d1d82044425491eb007603740138023002e120487886431bda04cc9a781b122ea3c8421989249d7b56ec25480e1019e4ab4ac74db380da0612655c1f10aca051a651c77f241a11b425684af06ee01b4847908d1d7a0444651860f19563d8c2b288a0994711b42568453211924969ff81a688db328c038892508da12a463c909899470ddc036892500d604bc0c2492588da56c425480e1019e01c40368027002e328c6d98f55124a418c756906120ce14b424086090c8e4194aa79596924b3d542548db308da0ddcad8803b1ef2044481c8f6f124a48ec880c78123d643c60678017263602b281ccf7901ea04bc25480e1019e01c40378061245e43dc922901521e20c5c91d877f293a40e48805245a37e4542917c03b095201c41228925054a48ec3c087d72a4a3f2c701823d004e005c16d9588a07307c4a654f7980e212a403682451dad3dbe07093409eab05ec2364e8985b602826d9c46d2b620ddc0388e8902f636ca7a7c34908413a2609784a918f215626d9d0f309624372651c4392a691e960f7957e83a7074c3a8446dab620ddc0388ca31eca40e47ad846d0f23397c180938888db01c40368e89022201bc7a7803b1b6603b423687910f1e028416693291e8a1e9494f479188da01c40368e89022200ec922446d80e236cc076806d1d1204440378f4f0076037c06e80cf004606c477a81a707761e447b781ef06460de49dd92bb0f660a8c2238f4507f6105c1ab82cd05ce11b47aa4791804603740d383bb01be033c0388429298a3d5494e846d80de01c47a78241063a03b404484a900c2009c00b92810fe21fd43c1876b0f224a7c4498f4508da3e049808f78a0730ddc038806d19463a24088806f1e9e56c406e802324760c5c3bf9247241a4eec7b79039036248bc6d98ef5298a069c7aa83bb291948be1bb95b1194601c47b29039036201b47448111025e01bc7a7923b0efe48349dd8f6f0f0e200c9008317054a03d425480cf002e02ac1668351082e3e0403780711e9e01ac03693171e8a0bc47aa8181267a48ba98bc0df01ba4e549c9503980e201b4744811100de4c647a74ca3ab6a40e465195b106ee01c4037806d20223b5c83092352475328e81c95b52b620ddc038806f00da42648088ed7022254d420b8429194649d291ac111262d40e6ada95b106ee03cc06e80cf00e201bc0368023002e06c40dc81b320223b5c7018f3103c602ac0d382cd0776522c91a82eb1f9640e494f823d063a523aa45c02301ba069c1dd806d00e23b5c037901120c256fc91d82a525761dfc8619247298a522c81c55bf80e2008c18b8323063a413ca629024ab7b161c30e55bb86ee04bc036806b02fd560e06e80cf0046005c0e79583015556e63008180ab6b12a407080cf2b6a14caaacc31b27d9553eaa780712ab256de1518facab6b0ddc097806d00d6161c0c05329802e4ca2ad9c0df019e10ec1ab55b180e201ac25482451a9556b60dc95acab5f02341208768ab5b03bc05155ab8ada46fa9a7c041269d1e9e3d387baab53)))) (q (q (ReplayFast.packedGroup 6 0x437e03395ae9ce739cc86f53db83da53f29e6c22b28c14f2608594b6a78b0cb4a5f53bb80824f6a2d3c5390b4d168e2dd85a2a74f1acc9fd42b1863e0ac29cdc505118522fe19088be917b01a445e51338dfe44ca8bbc5bb22ed4a6e129929a9c27017c7094a018402280243fc20110fd4e5602095aca7270cbc8b048e7876e239a9c4c3f1236d4dfe1039210a6d303fca6d536783f64dfa9b2c0ff273522d603288b4915b040c456489381da224a8b8c75d22e14d3e35e94269eaf08047ab5191809a46429a0c2012789450e1989142a67b16ec2e089d6a65f195c3b3532d833a16d2994c19d264f16cc37d83d8a637148c98cc33501d14c5e1248296a61744f4170530186d20e9a16fc2df0d7e24cc1a3890892f71bcc39d42df92121abc044808d0d7e1af4499897b04c60b7c3fe889f0db54aee13186b928c94aa6195829ca53b00bc00d8274906f20dc000800d27994a6e1c4829aa4af092414d524d8d6218da91dc6250d7a193291ac0c9092548be36d94ab0e51489607a8766a3fb1bec1d551efa3de01e28bec051249912462268490a2634dac0c4510181fe02c2878c2cf26091d9eaaf8766a1db148c996503984824d927bcc71d0c4619e27b7c10306b932ce6ad8cb321ed3d8e49e86d69eaf04aca834f5580d603e48be4ebd809a13548c84e89847a0c8c1434e5b81f24f22709c2e70c8e37fe12582729bbb0804a2e4dc38dfa116c6dfc62f0069121e38284869abb105420983dd07b1344e333951085df191c02f82730d260bbc17987330ea1342e09585af239d3266aab82a52b6d280628d85ad0bcd27b65078a2104c628ea4cfc2c3061124963628757119a201c446837f0dd6196a479c32b05311d963eb87dc8c0b1adc31b446d8e0e1884500872488a71adc8a043778cae545a030c37700c211b40368453095e12a41228ee088a701b403584a9048a33021bbc0610c0a161c1bb84a901c2033c299806d02f63a2a1bbc58700c21814236837708a612a4079803b00da0384067806f004e005c29687651d423b9424087390c6a191cad18e971d620a8c11e929f0f021e343eb88d904d24c9c6c6445380d60184036858708a6330246cc1b91d11235e1528317241123563bf80768ecb01b472d84ad1da917f60e480ac890f44c43aa428380824da213fc23d2ae102ae3ee828880c30ddc23686050bfa09fc055817b022201bc0358061090e022402095991aa6341c671850508a2078c0dc80ef0266267c3d1920d0eca0a0c45a4791a93e17fa243c4a9090e1e42450c60127611e460bd806b19c6326445087911a4122860358d530a0a023c0378d0702220c5c30985651ab2161caa240ab84fe17f4302817b06ee0444236812f09520384067806f00d6009c00b848709e2341c67181e30156348446a831701ee326405780ad07ce075c2d68d590a161594ab040ab802e12a4055802709021af445048d58082165c0888ce303c606e409987a3241a1edc65581911ab216b466c48a1a712181243fc5ad0351207621685328c27078c07b9212815717f4acc80aa885b18343a840ab84fe01ac055842d0112022c64c958319b110b6055846d04fe184c035881d1a420c5c2fe860502f6564407b81e306ee0444030842d1a8e21fc22680492b5d21fe03580611a8e344c22680490ed208f467a82ef265110b63d6887f0f2d02ae236827f00d6207469085fd0c0a0ddc4928c9911aa184c18b817b2b2203dc0f1811101ba01ac01180ab27760de43d99215088e1f3c9ec8215077606c40d981a719b102ae0358d4700921134a91873902f656440f18613022212a40308d3f11b210b434986910c4602ac10a88d7114102ae0678017036202ac181947e91b3078c088806b00c223644508219042a17b44f688f31a2656bc3cb48d580d609fc23685fd11aa143428585051aba35646a988f30c061a5c3a848d580d609fc40e846d1a4217f430288d506ed281e94087f529bd28161ba947691ab05ecac884190c260c5c07b81e3022201ac0308d471a7e113402488d50f2e56bc689899f13db01ac01181b10366531466c48d5869a23524cfc111265d2496236827f0c2601ac40e8d21062e17f4302817b2b2203dc0f183770222018404480410372228410b85ed265e23ce03580e101ba142c2f48d5891431f3c3e59215108221fe2448146903b09fc2fe860502f60ddc254806b2b0a5644a9181e30e72281472f953522d60b3420b82fb193201043ecc1b901de4d9a3d4d18d0929184e037806b1a0d121e07080cf2b3d09fe13f95990bf909fe23684ad06ee00ec2fe860502f612a403785870f5203cc13f8487203a403c39c887f00ee568ca929546890f03cc25480610fb2121c309873910fe4a7c40e487f807604448804613895a00ec08884a921ce54cc3098fd8890f01843ec80cf090e489483882fb2b651f660f180f3022248ec15283170efe1e0c90692011142122c24493ee890f078c07984a9095a044403087392a4a568c82e923b054a0c5c3bf878311aa48b49068489114109fe256848704fe37fca928e1284ff12b4037827f203a5494807427f83720224079803b00c2005c01287d900ee09fc3d6878d2616028213fc1e301e600ec08888b5114209fc13e8485091247f2243c0f300760444037806111e621fc80e84871fb123ce07980e101ba01bc6e48dbf253e) (q (ReplayFast.packedGroup 6 0x1aac353851d2dae5b6437d83e7012e13c4013845908020f5c0ca80e906a6582c186440187fe1002aa2d6d707ce067499383d72a8a4dd2b6dc6bf13f15b6604b83e723260f4c0ca819d07fe03a401384f0adaf0f9c053835506195876235961cadab06742db56d38de615428d6c3e123595b4606980d108255b3e115861cad9b0cb420947778e121ddab65c3f108355a36b4688b897a71c3c3888bd2ad9354ec3ab56c78e321d742c791c4a9531c3c2e8853929521d52b62c46f11b95b0e23584dca8cb1bfca325473a8e6106ab60c56d28195afe37b85412c6136fe3168dbeac7b0facb1e85a0a847174445488a710c244bca1185a0918f1c1446353f383164fca1bec37d0c7110be21788a6a7e715c49f9437d90e20df2503c315140d0b7615682dc9c5f38bc44a56bd8e1e14e42e894a90eb12b5e56585bd15ad5aee38c88e6ad73171c91c513991ce1bccb5746e78dce44e2b5bc34d0dad5ad643e96b390423d3ab58c70f0e222cfab57c13d2d5b16342a956abad361b6a96ad2d50db55aa61a491212d36106ab53c93d0db55a96140865aad47118c25356a1868e1b62b4fc3392a095a76325805f04dd5a6e3bc8824a7e71c249f9569981ca14b2b4bc34d245d2c161a68b04a3b71b148ed9540ad2b0d241a38ab6ad270d1c36b516b88d645aab48c347245d5a3e8f5883491370d2444d568d90be1682b45c5cd2a8129ee1a68a7aad1301640ed5687876a1d02b42d6630b6d515e1ec945707a95a0e1a486d690df21bc44a546b912e51aab40d67b161a0d3453e567b869259eab3fc3452a7d59f6124867eacf70d1c55c567990fa232c3aa5677917244bcab4567586720a5a327c6230c9d59ce0eb81db01f602bab38c3490eed59be3888756acdb0d1c16e49258e222492b35c3450835008604980212cb559a6b2a83d2accf04f48d7d1af29c2076ab32c57116dd598e28d85e8a8b315443a59458acc317342e58b86acbf1bfc930565d8b8216ec5be565b87aa0f5c04a9654acb3024c04a83d6acaf43442f98f70acab0dbc1b88034aca7089c0ee80f9030159462e085f6ac9f0d2420d564d8e121c2c5e7564b8b82483aa0fc5c9283e4462910c065244159263428740ac8f1d7c8e35645827a162c2ac5643a14a42442798deeabbb04f4aee56418d8a4682b1fc56d0ab158f60c583d4ac771bcc2a4873aac7354f43ab56378ba255a2b1ad4ad24b958ce36286d4a8e30da4a3856318cfe19ecb17c521231d58b68c1826eab5f14e4ad7562b8b1a5872b14d1150ff6209420d56278b2a45e2b12c87d1042108227ec09f09f9588e01a836f1b8558863af93feac3f439487a84ad1ab1587609e8558837f170c0df561b8d7211b261cc5cb187158662e085bb1855585e1f89254ac2b58542de85bb1865585662285c1185d584e09e8556ac231c7431786fcac1f17442e58c40ac1b2dfc2de8b90ac071bdc3799602ac17072c2ab5609ac1228e42df8b90ac1316ec2e18a36ac0f3ffc1528d30ac0b30c42de8c42ac070a5434153f98dfe4fe2b00c0e5035157fe37c83d2abfb1164afdc05d090157e68c0867cabef0da420383d2abeb162c2a94a6d94da17042e18a62943b171450e4a6d9862171453655f38e3a370aaf8c211131557beaf78b7f0b8a28e2af7c5c10b8628caaf6cb810b8a28eaaf5c53f2bd3017c02d8556a847470c0c59422abcf0fc48a555e5868a452aaf1c3690e361bf23bbc7770e49466e8cd8728abc30da41ed55df8d7221f2aeec22903b9576e14b8682abb3174461f55d79aee15946bf55d5803a4992ae9c5cd0ea945063108707228157462d786fcab9f1c1c39255cd80ae02caae5c2370c314ca61f09328a8971194a2555c982160d5aae3c3dd06d20ff41ea42e3a27a0b8aae2c0611321570e02b80aca7eb0cf4184441f8f9220a410883df23260f4c0c583eb27ea107c04c833d0619570607f80acab7f1adc23655bba3260f4c0ff81a8ab6f1f0c4105185a30a18e2adac7190d0556ce1088f8cab63025c89185510aa6116409c8034ab5f17442cf55ad8e1e174491c55aba8c617da973c13725cd568e0728412a5d7025c2a8855308b24baa61cc5cd1871567e1f1945eab371bfc3808ba0a9a30fb4a6849d580c22752accd16b0ca5565e37f8982a8cb1c24a3255918666563e0ff8410a83f2184a0f5589820a0212ac3c75d0ea1561619e8420ab071c441f88756aaf3087407455718dca1c8a233c46708b2192a12cc25904961932ab7d5411937326c4665567875255860fe81230351557e0848532aaaf1a14311954ea9d3188435894e891b71a1446d55418e1a5502aa8d4b10dae0a8432d554f8e3219e2aa3cb5d07e22ceaa9ac223076e110aa99c59509b154b61f5958aaa4b17448425523803e09d2a8bd131030d54261aa8310918f231c39155078d0619ec344918ea9fb037c01a54dfa25e52faa6dc6890cf55366382870f171d53461178726a98309b432854bf8d8a5302a1ec87d2879485e0329216a93f1b14243549d87620e92a48c6b10e912576030895ca91f0d34a1f548b86520d720dfc211037d51fe1f58444a4c3498439454658ae24fe23c8c2110f214efe07793bea8c308140ab48d981ee2362141c0ef050519663868658a84f0224a8453fb81e6085a9f7c51529b14f7e0f893de9eab02447aa499f8d7e267a70fc0431c3d) (ReplayFast.packedGroup 6 0x55d2905c65724160ddabcbc1e32e6d1f863f0878500ee00141444d2581163492aefc7012bbd5e562fb94630eb15e4e380887caf230d541a980e8af1f16f43ba578d8b061862bc5c5870c315e26084924e845f08bc39255cb8b0e572a2fcc2110b8617e2bc3c5cb236d54260539508af0b1a9c8a18682af075d041ad578187de58e2bbfc093012e16dabbece731ac15dee0a883aaaef31bcc37a812caeef0f84049809501ae03649bd8020aeeb03e4057565dacba5832bb9c62708f2192abb8c153030d5dbe1f78b4ca9fb0364a7e576d8df21bc41d4576b8f721e02bb4c6750df95d9e1f2823103b95d961038410aec71c7433f5719acaa5c62bb0c5c128c95d7e29f8543239d5c66891971900695d76314826b0c995d6e0fa91ceaeb30db48e757579fee0a8c6955755806a0664b2d50219fbe35841519020aea717349075751827a08ac2c3861903aa3d5c2a9574f951615d4549574d810a06024a7c13d129d507e2dd941eae9711e42a08556ae93024c04a83d8ae8f1d340ee573987de59aa813c0972e713e962f38a011bc7081c1ea4dd79bae409c6f182d51f65375e7d282cf05b6375a7d2cdc105a23e92579c3f107de2bcaba2c3ef07855d0e9d685b4add7066cb75574186520cbc353569981a25a62b8fc6252e3d5cfe81e8de705b63eeab8fc64d2e3e5cf602f864aa3eb038c8fa52618d764982b4ec6f9049a5a72b9dc1ff239d4fa601793e8ae73116401a57378222051ab9ac46509e131162c38558935b18944d64c3dac1e30f42e68c44ae6734cc82382a520015cc619b8298ae5f07240e58188ae5b1594692572b87de1072b94c4ef269d5c9e84190af0ea642cab92c1970b655c66b83813907c20664096816503ad2b7632b8adcadfb1bccb18552f8e3a5c6c37e4ba587de2e92950d71925422a72676d6fd19da54bc7ca572387565c8609386fcae235c44854571f8c4a1aac94a864cae370dacb8d56ef80de037cb77571d80b24ad2b87c205030d5bf6b8796fc935b26b4353571b86da00d282cd0591a8a0a94806571987e20fcc554491980c22462b8bc33905315676033959cae2b17042ff571387de1d6493b83c4ae1b1784b8685e8ae2342b43a99080ae1f0a9c1508d00ae1b065c10e81d6ae1734dc8259709854a4012b83d123006a04e42a9570583ba076c10e91ceae071bec1d34ba987de0fc45d4570187de0f02b7fc34d15255bf67f4952f1a2d5bee1b9845a906f01a441b56f9840a0e92b7bc1970b6d5bd640388cc823f047c09086fc97a71c145e956e18d0a1c6433f560b8aa605ec0ee5579844e55e2a95c1f908214d561da83a6935b1afc31293550c9a09ac325805f0d5611644d6851d012e0f9cb6f96e10ea21d8cb0586250e321b44a9586fd006a047ca8f812903b616cc0fd93eaac1726b435f86250d564d54325864d00be09acb6f84592dc2147404b86d301be038c01a819b2c155bce1a6953eadbf11649e0c51d09e14d5635f9355135a1afc1f386472782236c3b18750a783189435f86ab0a3a1b4c136826b135a189435f86ab0a3a025c06f80e3065e4f0427780350336151cb05c5e90b654f0635f86250d5613c423286bf07ce0c34323960b27815b661f794beac175b643a853c18ec60c0a4d6c6250d7e1aac28e809707ce1d449aa826b04da26b49e0864b08b213c4b6f871d0da254acb0556df8c96116428e84f12dc2025c36980df006a066c2d986032b614f0635f86250d5614749aa802704da09ac36186472dbe1b4c47b93c0ade316f4ad64c6f98de50fab77c06d01ba10441d2560b87ce088401a960b03365bb605381d8add30d3448c560badda03a29e0c6bf07ce561c9e08b5b2c162dac1f7841b2d361b629e0c95d012e0f9c35f925d2dd20cf418680a701d24f0427796ed832e177c01a96eb8a8e16cab74d6e916be1accb1a56e9915e22cc3bc88290dae1accb72c41b07de2d3a9e0d6e5069a2a3c9e08a90adcb5ba464d56df8d7e1894355851d07ce1d449aa864704da09acac380df0da21a44b6f96e4add32d8c2e88b60adcf1acca1f56e589e211944aa56df812e13bc01a819b0a8e16cc30596e2a783174464d535587ce0c3c18480a7254926b6013840d0d7e0f9c3a895870c4a1aac28e81b104d609b41dc89ad0c96116427896e12dbe4f04368829726a95b8e09c81d6a6ab0b348029033210e412c120832305f63dbc6f893551a6d5b8628e80970de6151c01a80df2a561b4a9e0c3e70d7e0cf418680a70c4a1aac28e82cd004e561c3a8826b04da26b4325845909e20ee404b96df0caa1b4414b93c1200a40cc69b82a511214f060359155010a088407485df27815b7659c83f3169526b628e80970c4a5b7427796e10de6151c01a806f00e2037c03086d30d0e27544c889ad07e644d2b70c4ef0a3a025c31296df0da2199437e83732a3e008c11056df8a3a025c36980df006a066c2d9860b0e3e547c37e56dd8a3a1894278803108ca0dcc37e86650e3d5b5e1408b36a64f1acca15402787ce189435f82c30d4e009cb6b819d264e0f5c19d820726f55b5eb6b80270c4a1afc16186a70d561474278846508b2192c1f387510ec65b663998550adaf1afc31282c30d561a9c28e84f108b21194aa2560b96d60d3454c4c9b993655a2aa2c5870aa1009e31286bf05861a9c35580972db6551416186250d7e))) (q (ReplayFast.packedGroup 6 0x5f9c22d86fd0c6600d2729c1b11ca5600621197ff82ba39e2bfdc7612fc206d410497f50a9e18640d893ff1bba27e402e8ae32ff6333c16882db199a4a5466457fd88a2141424757fb88763342bfcccd12fef00e403c57c181de336c73f803903c65f0410c57f5afc20824bf74b198d6a1ac458c57f38e161c245e057f181a2039429757ef8ec2161c0c486190302154c1d897ed840a498abf5c2090ec256f258dcb1b013e306abf1c01b2fc50f0e1b183c2afd308040d357e781b64ea42f5427780be00d423c8276afcb02340458d9881570c7405547ed9ade35a43f68d6cafc700c424056fb806600c4b7d52cf83c64b3c0a257e184121d842c397dfa2aa1872beec23d05115f6e7fd837920f95f66028827504de5f5e360864aafab0f9cbe6c6bf2b0d5f263ae861cacaf595c86752598c464962be2c25106620a5abdec10324d55eee28c845f094d5ee62608084af6b20ec247970d801a004c13c553da97e0d34a9e55b3865e4acc8af55978a1e17da4d1c6bd134502ae86f80aa9e470ce414e4e53837206d47298ddd1e4509de02f827690db176c0c887b910d92fde23786d5127a18125eacbf707e62f52ab9d1230aa1527e1118405880a10fa443c887119d527627785b0a87b0ec4114843ea7e71bfc2e2943ca68b017c81353358e9a04f4b8652cd8cae427a912c317244948660fa809302124862957c1f5034d1dbe227804b0edd4a3603192aea2eb472414d50238cde4e3a809c03b022606cc07981912ed601e27bfd29b094e5a8c019839305353ba60f8855f2e6d3a36285951a949704140358207149539be04a833101d1353e28284510919282625a935893ff044c0f0819093cf12c4279928c93c7048c43f443380764b32213c433084e1d424eac1f12669273e22684ab08e127362698105138318048b649a981fe1444056801f09e1268e31286a692e70a0432e4563a0020de48414243af8e090a29ac5c3101110be3159404848710bc07080dd0bd225cc038806f00da26a437f87050a6a1ca4453912f1346173492a90fb203e3ba471197c90646158cbe2811103de05141219344934726a429a842f01c203742f489a300c201c4037806d21f6407c7748e6f090e231cbe2850d092604440f788392316051a29ac9a90e0a25cc217806d00d615c48df97bd13ce06042dd82090e4a14d42fd49a992e610bc036806b135217346a7959713aa06048df820913fe16ec2ac847b13c6282435b91b0935310bc4fa8d4f134746fcbde49958d66268a217c96513525ef407080dd0bd210ba4b5c6c32f9910be3878d4f12e601bc4c1896b0ae214e480f842f1296265409e88de932b25ac4b980dd004606c40d48f3d031a2544ae38994935325cc07080dd0bd201c4037806d0a7e16cc9f98d4f12ca1c3c4c1857121f6407c7748563085e252ca0688df293a26568ba95b312ad17e637989952d5e404c8ba8973132a353c2fc856d00da01ac0c3873100c25eec4e7499592e617e44ca857112c926562fc90130de625cc4ca96c12ae5265680985f9132a45d44fa897301c20374038806d2f7217a474685611efd26562fc86f32d812406a9d972a8bf3404c4ca89cd1a9e27542c580e101ba17a46a7897313821bcc038806f00da43ec80f8ee91352234443d85f9281a24024e6d013132a27044b980df01ba408c4fa871b08265ed41f88061139e1624841873121ad27064b989cd1a9e17344e04995932a4fce4b985cd12c9272e2e0887c932b25cc809870301c2037439188a7225e2654a4f871d0bd24fccaa089caa7e71c0c39188b110f617e437a86f311be231c1f783eb12a20f84a0d83d527e625aaa4fc7030e46229c897949f2712252aa4fd01312ad2656809949f0e061c8c453912f13824e244ca549f8e3a527c4f957d3a112195c83e57d187c20f52be7c50d047a482abe6c4e30d495f26037806d203e0de4774549d81ba01b40358023076252741fe81a7045204f40bf549d80de01b4a4e57c3831a4a2272fce5f088957d609e95f4a04717344b95013af8625cc4b2857101c203742f485cd204601bc038901300da3b64463909d06f20ec44a5502392e625942e680e101ba17a4be1857100de5f2480f902300de2574268901aaf931c0cbe2897f0e3a252c21785632f915f2e3618486af9301b477497c78b162572be2c657090d10be4638379085e5652be1c973130625942e68d4eaf83490c03c49a98e061d643aa83790cae26a438e8a0aaf7f12b487357bd92e617342e589e6939f17344e757bb81c2033c038806b0a62137abdcc5cd13e95ede06e802327fe1d441f281a6af6b17344ca57b38006051abd8d4ab0e495ebe2b29002af5b162cbcf57ab80de01b437c86f107555ea668086571a5d5e9e2668556af4b0d8c1f6837eaf4701c4037806d0e3a5d8c37c83aea7fb0f7c9fe56e18c4601c403796e0aaa3188435888cb119a233c441888d0ef25542340c6c10d021942bd0d405058657fab1ac3470d6a58d2a02c6bf28095e7e23d9454af3b1b1436c579b88f623dabccc6772e2d54d63af953491b3010446c4021803200827aac2071ea9267e1ef899e9c3f03c470f53cd8eba4f329e4c4bf27914eee07793baa74f17049d3575d8d825d72896c71b22590bbe26482ee8ee301943b854498ec251229eac1e527a910f607f843ca64b0c74992557580ca) (q (ReplayFast.packedGroup 6 0x8140ae81cd012e1164813863326d65124b8d874f0dfa0e8421f8cd1ae824b720e6c7610a9e1864102806d0a9a3344bbf85b728920f740e64cd18ec2153c30e8619040a4afa666c4a908f65fdc2bc89ed19ed330e02192f72666028265ad2e501d132861f281d8940f095c16543ff8a3616b4a85427784a219a414c402180425fd20dec5970351008613b97e1036206d401084a92fd608243b084170bda01742a7854d0c321454103938119420eec1ee93ff07fe0ff4224824502ba0fec049811d298a06a41e7887f0b2e127c34c8a07037a331c321848108b61cc434941bd8b8e0fac0de80ef082e552c3e787cd10b248c44218cb51a3e4e6c68e4cb58d5e32d42b08d1105a20c54a41928119e608ec32493e4996b48dc2bd4a0781de330c6a68d551a46345403281e30a0a0b44503823b04820a5c684469982ba01742548cb50d3200e40778ccd095e552c03b82191d5a3a8c3c380c505a2200c1a84ccd807203bc03b82190f0e03140f188031d663a941688350996b00e407787cf0f0601dc02e84a90d331a6458dc6bd0d5a1174240469989524d8c6e186bd0d7e199433a8481006609cc64c84af20410fee0ae84a90a2a017407785ed07f601940f182190f9e1f343e5878324621a6499c8b1a8d33333c65a8ccd0d361a6466b955919c132d61688315056932863b097eb00425f840d881b504ee08242a786191bba32842118a0919a206d472984af1e3932863b082090a9e18640d88ddd2fd6008425480ef2fc206d413b85152702017420b85ed0ea211240ae83fb03c608643e7878310b2127c58d8cd519b632d42b086430af61c843494b1b80ba12a401c8b1b196a12bc3218e7f090200ccabd4b1b807201dc78a8b1b054a481c78543fb89520fec22b95631d0109de01097eb04121d8413b843f2fea153c30c851502161796254852e84ef1d8410482772f150dee33186fc84ef008425497eb037206d40d897e10c0209dc2a9849f268238a465084af1c5909de3b082092fd6008425481b10a2a4e0422283dd1bba1d8410497eb004212a4bf081b50a2a4e04222805d07c61d3c3008061037a105c2f6827708f20dec74d8e7b27d2193473b86230bc939ee0ae83e30e9e23c4314864d251e463c66a8e7b1e2a3ca47238f0a9d3717b420b97e1036a06f401097eb0c021d8425485152702082422283e304ee0dec0ae97eb004212a40da80ef2fc2105c2f68e9b0f9e0864aa581e51cf13a6e32384790f064d2c58d448986f2052a1bdc0ef090632d4323815d07f612240f1800304321f3c3e68783242a21643c68e7f095e15846678cc919a6052c2bd8e1f06f64c9a73fccdb1e2e100c7814e77821e046c24448f187ba00d41d888f084ef017403084a901de105c2408033005a00c422b8277076e05741fd81e304321f3c3c18b1b0d2632d679f84af19bd1226077808907f601940f182190f9e1f443c19215028e2c6c2b084891e563c5c18c80ca9637335477f8f150072100e153807687f732d473f84af1cf50086bf3874f2fd61d8410497f50a9e18640de81b501de5f842f683fb004211240ae8403196a39fcbfb878510b6160458d84c91d012c6e28a85c728fd100e10487612fce1d3c01084492fea11140ae854f0c32081c1f597e100ba0fecbf586af0b8e06f40d8809901260474a2e94c507fe0edc201852716361b049a68306963748dc58d440381de0094122847b09924f9466397f70efe491c75b8ea728fa3a6a010c5ed082e03bcbf097f500ba153c1fd97eb2fce1d3c35787610412186428a81bd036a06c4044810b0a5e11dc26484b500425fdc3c287d10432079420180932cee05742148ed08807105c3e8821903ca100c21497fe8807100c73b56778886061c196938a8043008466a8cbf012601b40ae944880431d8410486190a2a042c2f68021065a10a466880930fa74e2c0c340218412105c2219677004237740ae8cb4804300843e980dd0402596ab3bc15d19791f4e08585152586079410c87cf0fa221643e9831306464b740368cb88fa701a42e380cb0a0a14343e985810dfe59da3e9ccdb1986278c6aa43fbafd65f9c3b082092fea153c30c85150b8e06f40d880ef2fc2022420b85ed00ca050c0f197c10126080408e945d10fe0eec0c383b104321f3c3e687d30f961e0c42c9231088e5fdcbf9847b0a5212d4c01842925860fecbfd8d411aaa3424282832310810fee6828d3d06460de41fd5803823a024c3a786af088a0fac20094c5004a4f94c0092370b0160066918d1528fa33dabf9c7610c3221fc032874f0d5e145404485ed093e14bc0858445298a5fccbfd8d231aaa3454282831510815fee2b08578afe735342c097f3285551fe3a786af0a5e48dc085947eaf83078c0a181b501de5f0410c87cf0f062164bfb85790ac23354bfcc4b5093d5f9ebf5876104125fd42a786190a2a06d40d880ef2fc2105c2f693ff1bba1d44bfd8529096a5f9cbe098012a961f3c3c188592fee15e42b08cd4afcf06c46ee81b501de057420187852ff1100e10284170fa208640f2936b1e36081420197e72715600620b81b501de32d4bfb87850fa208640f298011ced5fee3b080ef2fc206d410497f50a9e18640d893ff1bba1d4420b85ed2ff65fdc3c287d10432077c0f281e330023c6c3b0854f0c32153402e8137030e01b49b583990742) (ReplayFast.packedGroup 6 0xb4416a8cea8f23170c3c8557b87be0c32ab2c3f32471251606d80d9012e02544a25563836a085aaacc0db01ae17a297cc0950126343a969c09501264be2687c3dd07ad33a645e92d327b5324e6498ce905b6343aaa4c35d060d5306019803106e5525e2e2887ca8ff16dcbf485b0a8930f7c175832d07b207fc074540187be069415f9668834b00d40d2965aa7eb189401882c306e250149ae91930a3a0694278537d812a025c9ae535b8d8211fca60533785860f7c4cf9333861e03f4056532f87de5b24b9552e78b8621f296fc2eb0ee549ce19d86a6a46f1474998519582ca0ea28bdc5ad22f505260888148851708f4151828aa27f2a4c5cc826315d5421e358913e91131adc28088890c7541664198856a0430674ae34ff38d8650127f3d2d71a9d3f6e11886189f3f0b0c77d4f99862e0a227cbc1ef2e6d3e4607f80f909bd273e02489ce9ebb1c741d74f298d7e3c6631586a69e2f1c54b524f15a00a3b1c1bc90869e170fb488e841b055a4fd2783c3372a093c0e08f80349dff16dc6ee85b09d4b1bf434191c91d493bf615f91929df333d42578fca9d4f007499b4ea5866e0e5c14b4ea380aa02ca74dc27b23293a6636095649d235a9c31d4e818a46146c9eb4de38402378a73fd71b2be5343673f8d0d19f539fe73f82a505463eda73fcf9f054e3fca65fc06300ca01a465f4e7b9f9614347ed4e7781e63d72729c0330056009400e83e12cd138ce12493e49c5b14fc1b481a525cd38a62e595689b9b06e402080ef01421aec9ca4daf8222078c96f4d55809a5dd26a6c2ed06b1347e02e85509a2b0fcc1b183c099df57441ec46998e161c9222eccef08ba1a62688c11d024216ca681c6c50e1a468267ec095066a5e22677c1b90d31339e0dc81b31b2d2f9e3799702977b2f9c1f98bbc99c309241ce949699b714349974cd588724a92239c03f089e13cc23980ed00f5334638a82812f49333e28984a4901744741f6880a99933f1482582a120091b9e2e5912f10be1b9c3aa498baa76262a663c615021218624dec9bd1aed330e9ad86d296374d2c00f8084937b38cc0da8e2891e3143422684ab24151a666d781b31b3911760db8ef0886b098c5d04403af621b6a1fdcb4504c62b7a15bc0512c5909161528dcc839b00f4201418f807a01e2010c021031e1d843a882092fc25fd40e684351992153c12282b7087e018402e86ab08ba18cc09b88f0856f108c0c3421b853a0a641c991c88043063c4fc87610ea2082407797e100425fd40e684170bda086c3e787cd0f1a10d46648ccf137a153c30c878327fe377412287df0a9a01740c3842300c204dc1d883b7056e08ec12b8cdb0caa1c7a15bc095006a0b2c22e83350d4909162a7843b030d063e4de8ccf1992331c21a84170bda0084077821b0f9a1e343dc81cd04121d84bfa854f0c3a186428a854d2fc21d3c12293810892111466a83bb07fa14bc0668b1b056e4bdc668818f07f604741e783d10d32330a668ceb3197612bc75642b78a2a01741dd87b90a9a153c07782b727e20fec0c78e99196e12bc74a4b1b80ba19249a642b7856e1af424042b78776081c58d9331056e3344332845b0bd60f3c2db42b78f1a48c4050800500720adc6744cdf805a120266ac7610a9e186430e854d1bba16dc66a4cd780720282668c09919a2375a66ac51525ca14ba668ccfb095e3f424deccc7086a08243b097f50a9e187430c85150a9a017404c813907ca27ec65082010ea24e0412289bd08921afc35e84810a5e00cc069947516364cc46688415070e57ca668d6d525c9333e66382090ec25fd42a7849f0c39332e08a81469993008466397f5027a28c2663c4170bda0084077821b0f9e21643c181cd04121d84bfa854f0c3a5f8425484c9096a5fdc6638d612ff6354233ac6250d7a334221ac20901321d84bfa854f0c3218748a885ad1942116420b85ed004203bc10d87cd0f1a1ee491887cf10b21f7c3c181cd0a2a153402e97e1026e061c1d883b7086a19d4bdd8cc908f613246668ccb0d36095c9ff89f9204e037c1654ccda3064f92665c4a92fee11ec2f68ccb0d7e27b4aa48ccc999712a4bfb847b0bda27e421d89ed199a331cc00856119e5332622c84810d7a18949ff86fd06e6460c34894008ceb03bc20b86550c561bf433a849f2702120435e93ff0ea20dcc211823b04ae47248c18cd519ae33247488f971f223be41df818e8ceb132425a867f2d3e19e221ad7f50a9e0734bf08209030e0edc1d8813701321d8430c861d22a216b4650805d00421c7c46f86f10dea1d8410486190c3a45442d685df0b2e116404b9027086a1d4435f86bd0d36120413885270526096a21ac23b0caa1bc420b85ed01de086c3e6878d0f721f3c3ef92150f061f2c3a783e307ba10d421182c50a4e127c66d86a70cca19d46658ccf1e0e3a740f081150321333e0778ccf007201dc82c8eb724e63c62667cd19199e49cc65d4ccb99960c5c14482a5198e35149458cde9997338467e8ccb26fa340a670c03901420b447f34cdb81de450c94a8cd519ae33246738f9d1f3212bcbfb4cc9862e0a241528cef196e49cc6644cd79d263ea477e92731f25335607792f719aa34646678cbb24e633fa66ac0432fee01dc94f8c99095e3fc2162c6d1058a1a9a0e6c76104125fd42a786190c3a153402e806d0236))))) (q (q (q (ReplayFast.packedGroup 6 0x60ac9c88d7a80eb3604647806303be034407186550cd219bc3368d831aee143403a8d63040607f40fb8d731aca359c193808b01e64f3c3cb8d752462063c14b97c5047635b415882cd068e0d6c6b7418f81ba035c14a984f07360554a428d6880eb36043348d830cde35dc2868c8f314e01d46bf820703f6063ac53cc8f01a2038c14b82491ad20a9c6b7835d3057323c6b882a71ade10e4214818f831e359a03acd770aca360c32a81df06ea052c3da883d3136125403a800d00221dc41938321305635cac52d18d0295628e071986b05314db66c0936d1add62862308556b13f14342848d771af635e4c4ec4bd2301626e2b28492a55b134495648c586ea5f146b68321011a038c14b82491ad2007414e80d130c62312c4cc4d51b01231664788c51b0214343378d76831f360464780f31ae6077c071806331320dd498b82972f8a0a746b4825504a635b432a866f0cda19a437e8d771b06143455c93cf0f0635d40c784af0a9235f2c4ccd81191e03cc6b980e5312635a41538d6f1ae24db46c198971aee19bc7bf536d81a2038c334938506ba539c1f1936cb12f077c193850d312a15946bf82011aca52540458770b12b55d490b808d001a35b424a865529cd624e6c08c8f01e6038c1248f5f29ba35dc32a86691b0614349e794891ae96246be2808d1ad9623e1ba8296b11b16a4a53588bb0d600cc0158025300a35dc2b285611afe35f42919375040e61c497e982502196226c388d6eb10f080c0ab582bb05635b2c42c249290d620e89186fc94970cdc082982f1ace078cc329155010a292c6ba801d1afe113414c85650caa1ea63d4814ab10335ec1988d6d011a0cac6b783391b06019418988410f96039c07187531afe17a42f686091ace61fe20c8218b0fb07bc0328379268e48b491f87df001e0a3a9a3c00900164d1ac3dc31306560cb46b58d7304820de4a7dc28f23e653eabeec2a32fb961e618382cf054e29d2c3bc41910821f2c3ce844706ea0e449ec93131ac60eec6b28771301a043cc2c587583c60794c39cd63073a35cab90c39d02ae0494b9051eda3da01eac38c10b1af561be9b18d82b0db35e4bdd8d76b0731594c1c586b8cd23602c34c5271af5453e10386a1267d12268aa8d75020a0214971914f1ad235dc1508be51ae235bc41c93a1231612246b9514f803e453c6bd5867898a19bca3d84a0b0cb006406698639b02021426a8d7ab0c301ac08180e8b0bf0dd41ce92051ac561762578d7b0c0235f2c2dc3bb30b306c40d3585783ca0c644204ab9811a0c7c9164ab19562615455c81631ae161560b58d70956305a455852cb862e0c746b792cb1ad9609628b9824956305846bd8ab11ae60e641d098511aee1434c0a833b1b056146231914e957306241c78d731af62ac66b3815300da35f4c2880cd01a6042c0828d6f191e062420c839107620ed46b582a5157e2ad42b885731572149c558585182a601b41ba8d7d234a323c0c48391072a0e2c6b598511aee118c9a59853897e3602c28c0bb0192140c25785050a1a35e46c1809701d20cd41978d6d1ade0904152828723da01fac27c2a3309b35c41c88d6aa90b116ca42584b80de073403b8d69006e092401f803508b635d2c24c1ef308f35c4c22c3911ac5610e1ce8d6ab0831b4c6c1583f81a60354369427786260c5418b831b1ada35ac13b8d82b07b15942ae8d6302d235f2c1dc25104920f7c9b6583982ae358ac1bd839003a60dc042583981aa60d4c1bc4c51b0160d6019918eb02b142cc0a8d7eb067546c8aa8d74b06310e46b8582f82ee35c2c16c3911ae15756aea8084b0575f14c14c38d1ae1609e9028d648c0f023430353af83be079c9d78d7eb04b18042f4582382465312c10c08d011e35b46bc85112931235614691f12402000446a581fa43a3602c0ec2a1054a36046b48c8f243a35eac0dc6570a1a48a43ef848f00260ddac0ccd7d302f05f46b858158a0a35e46bd80971495604e6b8981182ce05ac64784af1af9603e0b18d6703c251e46b251a582ce35c25f2c657089a143424a43c987920f9c8d2465f8cca197a5f1c4b91a252ef61f380a703b92ebe09e945c975b154ca06945c91f7438c2568d5688bb117447d4aff95fe2eec1f98be495ff0fc41f78bac95eb2ef41f883ef175d2bce5798af507e62bfa5dccbb907e62f8ac06c0f304295ffe1ef97feb01739942798d7aaf331484bcc86770066129ac04c1e30ac2052ac03c1110ee15b2604696c8a72f07a48c587bd0fa2051c9cb8190b00b14842535803a42655d4c00c01109195ffe8c981ff07a55fd611286169bcb089430c42459bca091464e4f539ea63392bf9d69d04e15fae31595b497570fbc1f88baaa9db0fccbca45e78bce53b40744ba587e22e92bf3c3b507495f8608197c180a602128a5c3ef22955ec625a864aa2ef518c8bb51a9812e025404983db0df616da393c72723524472495d37d12555dfe048809319415dd62c19434ae931c148e9498b93164e22b81c091012a1d2c3a6830ead930c7c3b856a587ba5d22a80c5bd2a0159de35f89428b4b46ac2d2550f812e0254a8755f38dea1be433c54af8d6a52baae8c09f0a01324e0488019012a00ac1838c9304e925be282896eaaf71b044fc4ef586d25d224decef51379324e04880950d8255ea648cc932ba232441678c94aba3) (q (ReplayFast.packedGroup 6 0x437e3bf88330f0212a49d084bf099235cc6bb8d75064611344138d6d0482437c0879223065e360c2868657091d488e4138d6d274235cc3c287d10efe491c03a93912766458420b82cd1ace4a0415881e507763594c2c8214904f0ca44134a4b8caa292a478cd6b047a35dc1bb87e50fbe20f44789223307a35fa478c50d064a195c0338be5092a35d4006805311e235fc911c85d1af523c6c178d6703ce48b4075808489131354085807500d661948f78d83010a007c9de8d75243a35a49118d6b047a12249a58d76891360bc6b3885d1afe079c47891a51ac6159424448f191e20ddc6be87e502d220f46b1856517c9488e08584d52f7a57541d88d70a3df0cbc92751898542607c6b450f1889a14342558655091e20f43c4803f1d12359c8788d6b19aa60746b750f1807e113428684ab0caa123c41e878921e235bc07a8078a1e312ac01f8e8924fa359a744c0f300f133563618d7122c252f41948f28955b3d5c7524aa99ada08ec53ac3210565292e32b88c5a9ce35aa42ed8191b02041428a885d1aee60bc6b3806b00ea48746b488c51ade4ef4c328d7501d24b0c9bb844d09560cbc6b58d731b060794be791a51ac6158424448c5a2aa4874082851510ba35dc03580751aea11342558a4b1af2025c0748d7104ee60bc6b380f7067a35a40b38d6303c6158453a850d1b060ce419a8d6b1ada0c1c15088c494eb55d42464a4b90ba35dc6ba84ab04ee60bc6b380f7011e14146b881671ac6078c2b09802918b0b3c53a485da6ae007c6c091731af520768f4903880eb01d46bd400780f2001c247449f8caa6102173c7b510ba15e203ac0751b01094e8d28c8e80eb01d464784d52fe10556285881d1aed01d603a8d6b00ce077c6c081551ae607e410181ff040e359c6b18d65292a35fc079808b04a60b9c6bb881d1ae24e8424f8d6f1aea0c5c152803f2411207628785071b0623146bc42e782aa35cc0ff8d65011607e46b380f3040e35fc1018d63292a01d46b581df01c6142c2b28cab2b3a5cb48c58d6f063a1e146b6929f104e35a2129c4a9099212fc6ba8d77007e47bc65541559b0201d46b581df01ca0344071832302aa358c0fe820503ee35946bf8d67011603cc1298d6f103a292c3e582e6949701d46b5806703be532c4208d790a1e142c6c18d77097e231622f8d12903b105c9c8425382aa358c0fb8d6701e608146bf8d8100ea35ac0ef80e501a20a9420c825305cf08642f685f30a6613446be425382aa358c0fb8d6701e607f46b2808b040a35fc03a8d6b0646019c0ef87cb0fa221043f0850b0caa094c6bb415580ea35ac1bc832303be039406880e305ce4a2c0aa814b1aca359c10080f31c8e35fcaa98d6f0abe15946b88d69276655f46be8d7705fa12f440e42e780ea35ac1bc81df01ca038c3d9918b23d2231415182a51ad235bc6b893b322c20b9c6b38d6d01e602341209039231219548af8d82918b01d46b5837903be038cabf8e8923ce03d46b48d6d1ade209e17393b2873718ac350867a871b1dfc03f42d78d4235e2129c5072f7635e20e2c0f701ea359cc178c8e831f03d40e6415583ee07d4c138d6280eb071403a8c8f305a063a03ac155038a07dc6b380f303fa35941018d7300ea034407180770efe1e1c923880304a60a5cbe2823b049235b46b490f105624aac6b74253b05a07120aac1c501c6037406b803d007e35a46ba824905320a5c38e839b02aa52120e2c0751ac6094c6c182d7071a23140e2438d9ac601d40ef80e3191e07140798aad1afa292c0a5918b0f0a01fc03b84af007a36046bb8f5f1ad1094ec51825305af605c1c6425384a6358c1048aad0301094e12482511ada094c03a80d11ace07d40fc8d6507b635cc6b883bf19aa35b46b48d6f060e0b3c53941c59ace07e46b981fb1afe0714c5182238ea6360a0e2cd6703f235cc0fa8d6500ea039407180dd01ae3124129824904a235a46b683db077e0894abc8223155e284c55485c3038a1f243e38749104e0b5c5399585060d2ab6647807501e62ab46c198a3049209446b48d6d007a01dc3bf8787241a200c9118d7321e24db2911c1df03fe622ca4a8146955b323cc4f8aad007a624c6b44aad80ea231407981df155a01dc00494e4955b018c03a81df01e6231491192091aca0c9c0ff8d729497323c03a80e31afa157c2b08d7f1aee08040fd97991aca359c6c08d8301e63d7c4629223007a35a21c6c18f305e060c1c48393071a118cc15438db05e060c6be8d63031e0dd46b380751aee1584c0487b5107a0e346bf850b0be660ccbfa8ad0871b35dc0c7839307120e3403a8aad04a2539cc51862b1b06292c33c4aad840235946b98aad1ad9063e03a80e3052e5f1412998371ada35dc0c78d631ae205f46be856125de081c1008d731aca2ab61ed83bf15594bbe03a97c501c60a5c12980d1003a60dc6bb818f1ac602146b8817d1afa1584c178d671afe17cc56898990c2d063e6b6820303fa08140b48d731aca0f6c6bf8d7d077e15745564075831e358c8d28074831f4bbc0c78074b09f1ed441e8492b057619c6c052ef81c60a5c00e80d130c601d20c7c18f1b0219a43378d831aee292e2868375305e359c0718d7b09aa292c6b9989701ee35c49778d6e831f03440718299003a618a03ac0e3191e01d4a6e829d1ad20a9cc278d6f1ac6) (ReplayFast.packedGroup 6 0x10e46b58657000e358c0878023005201d48f9837701d6071447980e91af635bc1bc85150a2235cc6b88d7f1af210a49918ce886ef19ac6bb850d087235ac0038d6303d2022c03292cb0f3a47a49bb8d6f303a09fc1bb8c8f000a48229bbc0071ac610e46b5936d1ae20de46b991f300ea23c28f9c66b1aee143421c8d6b0cae001c6b181e901164b2c08783750ee223ce3358d77000e358c0878023005201d407580e91af614542888d7f27be35e221cc02f087247cc0e288f31add47ce0c5843923e600bc129933ea3e719ac6bb8007004600a401780750a0614342858d831afe0ce414f80e906da04b42a392e4887300bc21c833730520a5a21cc00703165de40178d8123e607146bd8d6f24ca0cac244939106da0ea4647843901e6359a8f9cd731b0219a46c1866323e64db63358d770a1a4cfe0038d63011607a4911c10f25961dc28f9c66b1aee360c28680071ac607a404580652596043c018802f06ea0d146b781c5052e5f143cb80e71ada1ee41df819319ab165ca5348f18852104a461c32d066635bc6b681c5054a181a3dfc0071ac6008c014807526ee042c6b992c306f235aa335c66b0a2635ea3cad8531af519ae0188d7b30a6463a1bdd1f320710d16195802f311d094e1ba829a824f1efc22387f50f761f7c120837905620a1c1a29312800f00c41bd8d83024e5da4003837b1b060cbc6b783391ad6094c0918d65067635cc19a8d6d077e09040e292cb1ae2059c647981100fe1dfc92382b884a70a94129412786f6360c09381252fe90dee3358007024635940458127024a4b2c1bd8d6f06561e5446191a5191e360447886611aed23c66b580670a1a1e5c0798cd51acd230e3ca800706f635bc1958d6b00ce048c6b2866b01164b2cac28797234a35c464780f324451e560918d65000e0dec6b7832d1ae60ca46b683bf065635ac12092cb2f790dee3ca8d6b005e04940938d811ae20e4414d866d06f51e56c0e879484ff071432b827f1ad2607c6bd479580621e5428695d48f2b09ec0e2800701ce049c09280310f2a323c6c08d7b243a13546b488c911e11e5633580670246359404592cb245a001c07380310f2a35dcc09981a8f2b129c8c7865509521e52335c00701ce034c0918d65024e04949658031004600a405b81ed03c207ac6bf8d671ae64dd4c1793c5066e360c6478d6f1ad60a943358d7719b612a4c2e85331af519ae6c08661094d001e014802300ea230c0749819267e35dc9b68d830052008c03a8031000e143c6bf8d7b269661a49f74007824635940f0933f1aee001c6bc866b0caa5eea335d57d1ad64b2c014802300ea230c07480eb267e35dc0038d79301e049c09280310c0e35b435186fd1b0219ac253533fa6da360cc078029004601d446180e901d655f46b581231aca4b2c32b850d2f69001ec138d7726da360c28484e3301e00a40118075118603a407580071ae655f46b581231aca049c965810f0062129c32a93db267e35fac13d36d1b0655f46b58657301e00a40118075118603a4075957d1ad6048c6b292cb0a0a5ed6bda81e13033528c6b357b5b0265ed29edc067011607b48f880cb06ea1ef420a83bb27b5603e014802300ea230c07480071ae655f46b5981d1ade35c41c784292da14db64618d81024e049432f86d298770e3c6b84ad988a24db43cf48c39186001c6b9957d1ad6048c6b281272c0635ec6c185130a2a14446bb8d7f0b7235e432b859d301e2b6464780f501e635bc6b381651afa157466a8c3a95b335946bd85111af214546bf859d0a26360cc178d6701ee35bc56c84890cf92b666b58d7b0a2635dc32b8ad8b01f60746b79799a74235c2461c0071ae6230c6b8838f301d230e46185111af5230e0918d6501164b2c281957d1ad6019c3cf8847118635e4281808b2596019c3cf8847269e5e642ce8d7f302f14546bd57998a0600c400d84e908a2113c6bb8d75090212e46c048c38a061484291851d1aee35fc4618d78800f55f46b580670246359404592cb03d6001cb0197990a061484291851d0f3e35dc6bf8d79108e230e2ce88c2af33001c09381252f325fd632f8d80af7b48c415c57998da6001abb4d8051aed580e011802900ea03ac07485278a2e35ea003c023005201d46c1800701d603a46bd85152c05001e6c18527000e580e3a98d7eabab35dc6c092ef1af5001eac2803126c235dc6b8957d1ad6195c03381231aca022c96581eb245a1e0c91481673022001c64755858a1a1424c3645279b0655f46b58067024600c4011802900ea561437895d50a06143c2868d7f1af635dc2f48527269557566c18d6503d60fac04592cb0062006c011802f01961ef43e887531afe575428d8e810d5a1d3c35f965b059557560f5810f004600a403a80e90bd617a42cb85ed046a064c6b383ef0431561609381250c561bf2abed82d2af94b2eac28d83259661ac9658313005e0a626a6d3d70d7e35341fe82caab0b4b2c189802f052e0c9c6b99829259555f60178296a9f74f6c6bc54bd8ce25da29d9c5eb1afd453e8a785470bd54b2e0118d6b259635ea9b6c84709d14b2e1928d8300ea145c96552ef897e4d2a955c68d1b014a7e1b596032c214a4619285650cae53ea945c06500ce610c6b1527d8a1a14246bd8d771af2025c452524f83c6043c001949530b24a42911c1631acd))) (q (ReplayFast.packedGroup 6 0x3628180750bd2050cadc4007806219ac6bb81271aca001c281850b0a0a35fc1a28d78800f049c6b280071ac64b2c0878023005201d40068d7f04f205340958d8306ee148c0748d7b29464bb46b386131add04ae0068d7f029a049c6b28023025635bc9768d7a825719ac6bb82231ad6195c0068d7f029a04ac13c80071ac64b2c0118029303a09fc0f1827d8c0e359a0a6c279044635ac3358d77000e358c965827d029a149c6c1865730fa35cc19683331ade35b4c0e958d1af61f9441e94cf17ca35e48a88d74829b039c13c82231ad600346bf866b1aee001c6b1810f016e07146bd8d6f0f7e0cbc194814d1b0635b43d986571039149e13c82231ad6001c6b192cb021e0cec19a8d731ada07bc1bc92d884fb09e41118d6b001a35fc0938d65000e358c965810f0b5a35e4047827d0a4e360c19d8d7303de4ada293c1271aca00346bf85ad1af2165c13c82231ad619ac6bb865729a909f60738279001a35fc0038d63021e02dc0e28d7b1ade1efc0a687ad1086149a13cc2231ad600346bf866b1aee001c6b180750ac235f413c81c5025635ec6b780e70c021efc19783290bc6360c6b686572072560429342798cd635dc0038d630ac235f40068d7f004600a413c81e31ace09f4303d3e11af509f607392fc84f3088c6b5866b1aee20ec6b98279065a0ccc19d8d6f1ada360c04682410cae6074a904279906e001c6b182231ad61e646b88375107635cc3358d770ac235f40068d7f024e359403292cb00ea1e5c918889d04f209f43038d6f085251dc2058d6d07764a0416683588c0f0a946ae4279844635ac0938d65000e358c03292cb005e181c13c8d6d047a0f44a3a94771ad252d416684170ffe35ba44ec6550cae61ba41dc0071ac6088c6b583790f331e640038d632596043c3b88837801a35fc0938d65004600a403a808f1af2146c2d68cb48f3300346bf81271aca01d40738799011e35e42d685ea8f33001c9118d62844700346bf8223066235b404692cb065635bc0e280071ac6019419b8d7303de1e7c423852701ce01d42f54527824e35943358d770b2e16b49cd8d7886f7146c8bd43458b5a13c2111c00d1afe04ac0938d650cd635dc0038d632596043c0118029005e01d46bd93e10a2a359c07481e3020a323c11185611afa18042f185ad1af2023c3cc4223801a35fc0938d650cd635dc0038d632596043c9098837011e12b46bc8d750b5a4542095c023005201d4075981701d10036017837b1ad6088c19b988f06f635ac1118337000e358c0f8866b1aee15940938d65025604a4965810f005e27543da883d068a48fc046808f001a35b46bc84950caa0a7c351839f0df90d16017852684470dec6b5802f1ae60d1411181c51ade0cac293c8f30caa0a62111cd730cd635dc08780071ac60d140f88565259648fc1bb8222868b0dec6b583451ade07141ba80071ac607c40179881052d0dee0038d6306f60de444e8d7286f7149c6b7866b1aee20ec6c1865706f6001c6b181f10aca4b2c08788f3268e48fa44ec5271ade19ac6bb883b1b06195c1bd807506ea23c46b8437b8cd635dc0038d63021e0ca41968d6d1ae60de41bd89d49077149c6b780071ac607c43358d770aca4b2c087832f2c0620ea293c0071ac607c43358d770aca4b2c08781c50a4e360c41dc3772425149e0e280071ac607c43358d770aca4b2c21cc657303a09fa1bbc08d011e0b5c6b6427f90765c3424a41278cd635dc0038d632596022c4618d6f038a049c6bf81938a165cb2093c3771ae600a44618d6f024e008c03a852701d209fc6c184391ad6001c0c5866b1aee358c018801b03261414c0a8d792946323c6b3889d06ea33a20c9c3771ae600a44618d6f024e008c03a81c50a4e03a40038d6303d2022c03292cb021e1e5c3dc88bf06ea10541dd88a1032522fe04584391ad6001c6b181e9118635bc0e288bf0caa19ac6bb92cb021e48fc6b891f10ac20a946be8d5d82fa323a1bbc8c31ade10e46b580071ac60de41bb48c384fe360c011802900ea0cbc293987101d1149e13f85271b0522fe13f8d830a4e35bc0038d63087235ac45f83791ae60dd4093818b0062006c011802900ea230c0038d6300ea062c13f8d831ade049c45f8375087235ac1bc8d731ae2453c6bf81c503d24b2c04580651aba1e5c3dc810f00ea105435083bb29f5453e01480230062006c9bf8415084659548a783d89abb001c6b184391ad622fc1bc8d7306ea35bc093827f1b06062c3358d770062006c011802900ea14146bc8ce98d42230e20a96551ab922fe6b78127087235ac3358d77000e358c011802900ea0ddc6b988bf0a06605407494a3191e22746b348bf9ade0ddc6b981c504fe360c0038d6303d2022c3358d772596043c91f856526c635fa1bbc127038a10e46b58377267d22862cb92e486ef001c6b18023005201d428180e91af60414a518c8f1c8e359a093c1c504fe360c21c8d6b000e358c0f4866b1aee4b2c087807501ce0cec19a8d731ada0de41df8127267e064c2858597276509fe21c8d6b000e358c0f4808b0cd635dc96586570a1a0ddc4508d6f038a09fc9b68c8f06f2230c6b948a186ee039c3358d77087235ac32b80071ac607a4087807506520cb46b68d73048261ec1df83792522158445f8d7f1afa1f743dc8d7b1142064a1bbc66b1aee) (q (ReplayFast.packedGroup 6 0x7746b980f303ca008c18f879d24ca1fd4c1d82b102a90dde0738376806f35dc01b8d7a86ef0d7421d8d70806f181c28180e701c2036c6c08253191e01d4006939125ba14446c1835b1afe35e41f18037007e00f46ba8d690992191c17e945f0d2500de1669391006e35ac1bb8d69104e22446b64377aa321d94335403788a2178c24a8835107248c48c5866d06ea00dc1bb814b1ac519b693297c51551178e00380750bc519ae22882cd2a3208f4be787dd04d212a491886350d2629d4acf82ed1ad9181e3038d6b1b0219ac9528d830cae35dc9e48d7a8cd7181c6b586551b0219ac9c2835b1b060ca432b8d770f2a1a3ca26935c85733a2415c466b8c0e35ac1a98d7b0caa360403a800d1b06195c6bb8513114a12fc01684a08c0f19546c0832b29c6539c9548d7b27220d6c1f1830f0d821a3c95584d12379178e6b88565308a60e2145c28b007a47b2244d1c905310f26c23983884a7094c6c043a3863648b216bc3c9034d094e1298d7a84ef1314337947b0949094e12984891add094e12984d5020a2c6a129c277038a00346c184d5234a358cc178d6710ba35fc28781e31aee45cc2b2801d00a655d46ba8be5089a35ac24a865504a662520aac1a71ac900de0f881f330e5008e6b880371ade0cac18f808d30ea03cc1ba806f00ea0e446b18d7b0046485cb64949501264bb445295d68047042c19580750a0649f496180231b0500de18f82ad011a61d4079837500de018c0038075067a0b5c1538d711b0235a4c3b82490a060e8c01b807902aa35d402f85e2806f140c0378007006e00fc6ba85e3a04e408c6bc85051aed0e8e20c877f0746205c1e4c3bb27b1055625484ad02aa35dc6bf866f26bd0e8e00380750efe1e1440b87d126266034c2c8d6485af61d41ba8d6f038a001c03a98291ae610641d182d71ae20e441c983891ac6612c92794e4874735cc6b680931aca57841df891685af61d41ba81c5000e0eec1b493d91032111c3c1921f30960e8c6b1414d8a1a35f418d81c5095e05346b6808d05ae35acc0e8cda85af35f4257920724ae35cc1c88d630ac207bcc01414d863607140a694e7303a35aa169c6250ca109fe01e831b038a336c03d8d6b0efe01bc923827e851b35b40f28ab884ff01d418d947d19b635b47378d6a829b12bc66d88c4801b09fc0828c8f079235bc6c085171ae20b5c1698d6b054a0c5c0e285e30caa199c6bb828d1afa134439c8693001a1d9c2568d750c8e35a411e828924021dfc0e6400d829a35fc006866c851b36043338d770caa09fc0828c8f079235bc28b8d7105ae0b4c6b582a5062e359c0e286c3189219ac03f87e1244a1dfc3c387d1018e053490088030f7e35fc146841708320dd49bf8d728bc709fc28b930285a7034c33486d284ff145c6c080750c0e0f246b783171b02178c6b882d71ace071428b82d31afa134439c85330d22180432a86671afe35dc0a681e704fe1594336c16b1ac50b4e6c08d71079235bc2f1866d191e0c5c03382d71ace071428b86c300ea31242b6866b00fe1e143c387d110061e642648d75007e0b4c3f28d732b2603a440e809303c2359240ec51700ea03a4c10802324111efe3df83508fcb079498284190f7f1ad43df42d3838a1b0c624833b066a35cc6b681e5260a106416987bf843217d4a7a4799838a145c03a8533123624642f680e9067635cc0f2987e8cdb45cc0be84d522c6007c6be81671aea344c6b18d770956158456145e38a2e01d42f18d6b054a462464742d78a2e01d4c178109191e0b5c15286079ad6178e19c866918bd0b5e3cc8d7d0212071428b82d70cda35b43bf92470c0e35ac19c85e28f33042428b92ac8cdb60bc647851700fe19ae25884af1aea35dc333938e8c0f01d490091e702c6358c1bc8d73067610ac99242d7b05e323c084851700ea025419a8cfd25d201c40308d631aee181c6be856100fe4b5c16b460789a231e216bcd4f05ad178e03a806f0cd239bca6e8d6d28fa35a2293c45717c50f266c0851702160f2429786691ad612246478655095213246ba803f1ae24e4c9d08d671ae603cc74483230efe437c90097dd1ad10f2628b915e86ef0e743a98d72857360c46b3427da48e01d419b827d1ada0ae46bb866f1ebe35a4a3e8d6f053200ac4528d7a84fb0cdc28486c309c6094413e8d6f2f8a3534a73427d84a2025419b808f000e0cf40e2827d29ba446c1ce928b1ac621040f48d65298a51d41e483458d7e0c4213ec33700de20cc04780750caa19bc331866d1aee01a442097211ac622f40f1827d1afd0ae619b83eb08a201a44158833248e1424047939b09ce16f415c81c528fa21046b494dd23c219541ce84951ac607a4b5e42b98a1220ac22884e72736165c1f588331ade0ae432a84950ba21c3c35986db233e1d6215cc337241a491c003807525520a6411d82b90776473cc2f8d6484f311442848833091e195c6b5865500d220ac923808f000e01d413c8d6d2736165c1a28d6f06560a6411d82b907760efc8e78d64868b491c03a81c528fa2104c2b8d6903de07cc0f58d6729ba358c6bf8d6501ce4904ab0427988a214244198a4b091d088e0f394ca829b142c6bb84bf02a904ae0068d7f0a1635dc2838d7908be140c9cc81430301049e08591ee8047001c0158019005a025c6bc8d810a0a35dc33384bf2a25) (ReplayFast.packedGroup 6 0x35ac00198290046094c64791e11ad20a9cc444007a946008a001c28d038a00146b58007006e358c01180eb04a6323c0319209000600f43b88d6906ea09fa003c0371ac6008c07580d304a6323c0038075011a022c05f8001001235b46b2807704a20f44a62877f28ea483435f8145177a109c9a94005818e071401b8d63004603ac1298c8f00c631240e68d6f04f2105c002877f0f0a1e1c14487d11006359c1a881e3301a086435a88410b86022c4884005818e008c0758253191e01dc146800100090a262158d7084f3031c0e280371ac6008c13c828900090a3601180371ac60a260f19818800b07346b780c7006e358c01180eb01aa094c6478063108248b4904959d0efe1f7c002807f051212a42458655094a35da13cc0371ac6008c0758253191e023404580bf1ada359450287e2839b61c401140c78046094c0638c8e838b008cc4481c504a6323c0e682a7054a09e46b482491ad5073601180eb04a6323c01b8d631ae607bc0e6957f1ad507360e28253191e073401e8d6904ff092401181eb81a60a5a0e6c0371ac635cc0f78253191e018c01180eb241207146b980371ac6008c069808d0002002c6b681cd1ad2092c13c81eb0efe480413f93171ad509fe1bc828684f3008c0698253191e0a9414b8d6a83d7008c075825300ee323a0e6c1c5006e358c6b98253191e0a9c0e68d6b06f2243a0e6d891038b35cc0119889038a022c6b2800906ea00dc6b181ef0046094c647800700ea528c6b38419028a49d43d981b1088e0b5a0e2c375006e358c0f7802301d6094c6478063108248b43e59215006e358c0f7802301d6094c6478063000e01d46bd94a30216359c6b7920508324f546b2985b301905361249484818f0a94c444037800e01d40ab984d006e35dc06381cd1af5031e0638d6f062e094c64782a5006e35dc003807502ae2ac401180eb30261d9a063c00700ea055c0638c3b1ae5031e01180371aee001c03a815715620dd406a80d3018e35ac0a68657093d053601180eb04a6323c19195531ad2041c6b381e500c64f3c6ba8d811c260ddc6b640c7800e01d4c168156806f6154003807502ae2ac41ba802301d603541298c8f1af6528c0858d67031235bc1c8838f072a0e2c6b58d732d460a9418b81e50caa2352011cd7b004635dc289852f0046614c6bb4023800e01d401180c7029a2ac40ab4023804635ac6bd81cd04a6323c01b82a5062e07ac0e28767095e35f425493af1ace05946b181f1262235fa0f5c0231ad635ec0e68037062e094c64782a5038a001c03a814d02ae0dd446a41cd8cae00320a6cd7b029a00360068d82829b094c6478037004635ac6b18d7b062e0a940e28cdb0a1a10e425484af0aca35f44e08d7e804735ec0e683311ada0ce46c18037038a094c6478023095209fc6b481eb1b0235c425f84d1099235dc6be8d7521e205320f5c4a9066235b404683371ae60ce46c18313038a094c6478d81097e13246bb8d750a1a00fc03d928d0efe07cc0f581e504f235fc6b28d671af218241bd427f807a0a9c03d877f248e51f2011cd8100464b446bb4023839a0cc419c8d8300460cdc6b980e7006e071419e8253191e0a3413e8d690fda09fc20c866b1acd0a361298c8f054e35a413ec2492911008e1298c8f1aea12b413e81cd066235b401b833d0046495cc3c8d688047094c6478d75095a00fc13e81cd0672360c28683311ada023419b8d73062600dc0118d67051a0a9c6b48d7102f60532146c1c504a6323cc24928c84fb073419c8d830a1a0cc46b6808d066e35cc18980e7006e07141298c8f0caa0a4c3ca8d75007e113425693e30caa14340e28253191e018c1538d691ae252246ba84ad21e2123c6be922902d648b40f78d62839b01bc01b81c504a6323c03180751af6486c6bc808f04fa35dc0e6850508a20a9c6c0800d1ad235c46c194dd240e4c5c1c8838907260c6c32a86631ae6358c37e81ef245a48a424784af095a35f42a48d7484fb35ec03780750a2603a40168d810cde12fc21841cd9af601bc01b8253191e01d40e68d7f0a2a03a40068d8304fa12a413f8d692a1e537213ec51504a6323c299985d123507366bd803704a6323c13e84af001a35f46c181cd03ce07c46b381651ac5073618d84510a0a023c0e28253191e018c0038075245a48a40e688bd079212520e6c31b038a094c647806327da1dfc32a94dd039a35a213ec505011e35ec01b81c504a6323c6c0800d1b060c6c13e876d251a195401e94dd1ad109f61298c8f03e635cc13e838c806f35ec6b78d812792181c6c08d77006e35ec0068d83051a14bc2648d75089a094c64784c91aea00fc254850d091e20f43c482b8851b178c6c08d7b006e35dc1298c8f0f2a35d42568d771b0200dc6bd87951aea11340068d830a1a181c1298c8f00c6123c33692292f321d941ae8d731ace0ca4079828c8f2b132429747659aee35ec0068d830a1a360401b860704a6323c151979906b235a46b88d7305fa0be48ad853309a213240b18d7d1aea358c2b0844d06f207bc3d4466d8a1a482cbe782411ad2209c6b6466b84a6323c25484af0a66183c6be45e3a4d635aa1bbcab90fbe40e20aad7c523be0c3a01bc0e7006e0d6c28180e704a6323c031800700ea0b341bb874f06ba0bb417e8d6d1ad2023411f82a31ad635c48b084291ace)))) (q (q (ReplayFast.packedGroup 6 0x290e91287ce9483290c5205225a42a332a521c3ef07e6290a911c0ed26a101ee254807a966f0fc41f78b36a43f0fbc45c9239247a1ba4ba2521d87da0f0a905c6c5165547f6108972aa3e71ac456651f186460c7c7f14387870e10328f7c125310d06b609481aca3db0fcc92a51e187e646da8ecc137027e00d273fc1511cfd35ae0f08d6aa3771ad4b4151a5862e5232809c1e12025467e1039824a313142cc4d517b8e1e574a8b0c6b11a05456e11b97eea29f0f94a844d7f8dee35fa89ec10b092943c63b095ca9fb71d847ed43c9876a0f2286fc09125890b1631782c49cef03d473b505981da5fda81cc511289d3a362ae8e8c93ff06cc4ff50238762527a6bcc02d1af1127e0e8849e8acf071c2b34fa58d7a4e1a7b1c0892fc906be0fe81ae9ebf03fc9f342ef84960bba737c51b1f49384e1f097549b070db4b9144fd8b8613f244dc6b51135360638c95069aff1514b7e4d7d827a582a6bdc6b52d2135e600c97769aef1704a0c4c2186d6584260ecc1d0b9a30826bac6a50d56148498c4d7381f64f9a6b8c6ff172d35be25a93428bfb03ec2fe4d6d80b646ea6b5c0ef2ac5332e0f48cca99af0b4466b479d80ca07bc3ce4d6980b211642404d678a2214ba6b2c1ff2931351e37991fc91f7359447d84af0956351a6b2d0f321ba12c46a54d638b0a1d7430a4d5d828204e46df4d4d9a6648748534cfd866e0a72674c6ff0eea4fe444286e513d5330e2ba965110ea21dc441881f2ae227aa65ac58b286932863f783c6991f1734bca497b8b1a25ecb57440f8b1a103a63cc3c30316503a62fc6c529e931262e6956498771b144624c298e32555ca94953906724c5a5f2c0d10bd12f8e1da8918977b14fcb574bb58a7e57d2598c21113152cae35986d492e716148de47178e2e122c4b94ac38d8a5544aa04ab986921c3c1f7927b2a761d62558d12d02ad2aa62c2912d14eb498c9b5855285c71d841f2946705c5292e23b8550940b161ca0649d58b7e0634b4649c1a95a1c924ccc5832f3d25be3828725116624d641496ca9237188478b49198d12589a48bc53f2bd64c7a488c6850e79243e35a966c91e7331c297861491e32ddc5ae8b3b113b227454548d78c3a45540c044958a2e14ca142c0ed007201dc3bf920d1066022403181f10a1632ac2b292090022052c142849480870a8411e82db00861f743eb8266910f027c2e2913d05c90fe61a383f88cb31884aa088870cb1235635586a5118f0cd436948c59c5e1b52149c6c505251fbe04687ee91870b2412d43bf9fc60efc7fb40ab848202aa45fc6430d1d22f6a6f888091430d34825489d87e254f242ec5c12dcd214610892d490870a047f442d38d7a0b4a41bc38d0d4d209e30f86e5126a1a9a40ec5712b29206610285e8902f0fbc92a475b83ba07541f0975e88930cec10388190a4620dc41388170676081c40c881d07ca0fac29186c30b8e0ff47ab81c50ec24d8c3a8871d0d5e4f0c37e838708920cf436b8895225e1d6a41dc4d10a55209e10385230bd24d8c40e87610676081c40c83e5019e5edc35f89990676081c40c88270a4617ac103833b0b56067432f8387082920de2f5819d0829209e9b1807100de081c19d85230bd6067420a871d1985207619d82071032148c208819d0bd520660ec8ca12999205e103833b0a464dd4a4c809319424dea400c6691e451fb60d381ad040216c2231c463231d1f9607d80b08fc71d849ff47e180be4a523efc50b0be6157424690590af11efe41a8781091a02ec03c47af8a2213c22edc5070be6176a219c11308651ea607294d68f33076402a81d68f2b016c02b81da8edb023c4b7476780c6235a3b2c2410f5e0ac2336c0cd01ae08e2335c3df05864fd401395ba8c0f1afcacf45e3823a06a22efc0552b81159e08e81f50351127e07d848780aa02b2234d7cb0d05111e5d48bb4887330bc35d8b3088575b7c35544278bbe5c921fcc6b50d8a3d8c95d43f78d7e0b0c1ef830e8793165438d8740875317143a443a787ce075a1d1c05b00a206121cac5c5286d0e4eb4d86d6871b1d2c3a7844087170f74221437b86d25d621bbc6f30df60ea21a5d7170d4d0cc6245865c85c71d841f2942485af0c6c40042938d62188436a893d0c6d0536037814c851b1aec04f85c505c50a26360865084ff1bccb6086f30dea1c0c13f828d17120a2414982510dfe0b5c9308c2885af1bcc37a828d04a2583215cc6c313450a4e1f085390ba25b0439488c7090e22a445788a705260fac1fc83f710c21de442887470b7a0f542b3818b00d214342d3808f08a2139c423879f06961b6a144cb890de61bd4146825105122cacb6083e10dea1ca414985bd16410a2637986f5051a5b0414442938a72508a144c3e105110a365c48b5504fe1bcc1f9828d281a15b446385d117210a3637996c10de609fc39488a9101a0a32128c3e104a10a3692883f3031650bc4634289885e0b0c36183d307d6476213fc71d168509e62a984c70aad094e24c846884a3506cb6a8de32cc5073636184e3269d071610385e882571afc16186aa818f1be437883a680eb03dc1d1403787ca1112011c059204d0036369851d0d55001e07e82eb2971000e12980070006008c0e68d6f021a0c6c006400587721ce40c040038046528c0018253039a008c08680370256358a001c1c5000a) (q (ReplayFast.packedGroup 6 0x19541ba80eb01aa034464f8d4d04fa2ab42b098090f6a20f4248850d2ad6485a248d0e909561242556c6551dce363476a808909564dfc0f281e11d962ab473e4d4d8ada185c6a6855d0a16307c4f784ab242e3b5264fc3750bda17cc64f8d4d9dc6443470885610a1a022490b4c9f8ada327a55fc051049205440f5808505e615b406994dd1ef2621408280d501a233a47be8abf0bda17cc64f90f4957f01440a88085020a43e46748f7d22ca418406994dd049207ac7bc82f319c23b5c2b6866306ea03ac06a80d1157e143c28490f521de391486185eb083216b496781151e612afe035805102a2021406994dd049207ac7bc82f319c2041476b8ce91efa078c8c88e030112019406486630e3a0dd40759165242e21043b892210f96044479882172a9639740d88abf02e20e5c89d4ce18ada01440a8824903d60214c4280cd27890bce67082f300a20544042824903d60dd40828ce92322380c8798f7d02e639749bb93dc99c30bcc0288151232209240f5808501a653747bc8375020a33a46a68ce102fa3e147078e6704de0b349ee4ce180a205440429191020a37b40288151010a034ca6e806b019a09240f58f7919d203ac08283750e3a198c06482f31a9a02246ef8e351f160444286877103e207bc6708f869bbf02240a88ce9049201440f58375010a041407591911c9214349bb8dde9c93078c3b881111ca13536039817102e63532670c39727424b92179c05102a2021406994dd049207ac7bc8ce102fa0bcc0828ec099c30bcc0288151010a041477042f380e6059c0b48d4c819301440a8824903d60dd48b28ce9232203248be82cd05e639247ac8ce102d2431418c90629c93392418d8e0921fe3e0c9ee81731cc539268318f5b1bc205cc72442f382a24594064903b00a2021406994dd049207ac7bc866322fa0bcc082856d0d4a391487c83270636413a7accedd06363ab2722c24900a205440f5808501a6537438e8ce919c2481c1cb93ff030509f60668369310503268be805102a2021406994dd049207ac7bc8375020a33a48c882cd20a609f40648ddfa2123e2c70a817327ba39b2064c0c9018a0dd42b0814b0f6a20f4a8d948721d109f6829805102a2021406994dd049207ac7bc80c50caa0dd408291650636377c2b09189095609f482e4ddfa0a601440a8824903d60b341ba916519d246446ef805102a20214066824900d6034ca6e81eb1ef2198c38e94209bbf0c6c1938ddf1eb241549ee81731c89414e0a8916528460c9c18d9053284a33840b49054a84b01440a8808501a6537403580cd049207ac7bc86630e3a45947549421a2463a92829d42306360c9c0288151010a034ca6e824903d63de4a1082f30cc61c748b28ce90ada414c7549207072e060c9ff86a4a0a70c6c193815100a20214082916519c2414aa11c15122ca508c75c81672099508e18c942319c2059c844542380a2054404281051dcd50860288151010a034c79494dca07740ec8348321204940ee18a831b20754dee2b09188a27744ec7525189a6f6052a86ec1f10aca62948c44f719c0643bc27990dc83df078c0f78f709b4702240478da2a443022c91053ff812e1bf42328f028b5316a428d9734a277024c89d93a10bc54f8ec278146a7bf20f474653db8d6223129ecc18d2d79124e2868492892343e424890e8a7ab0f7c1e94a0d869a0d2450653c98b0615629ccd1230aad4dfe226922aa0cb15842af90648327022c0c95203a40615942af90c4a407431c2b090d482a34dfc124920327324e4c124805100d6495c14c815104ea0364a0a97d8a733480c9bf82492732495cb9893d502e24f229ead2032732495c124973126fe4f240be97d90dee15529e4d76d2fb14e669019398a45701a4286922aa407092402892032a9a0924b8b94e713461a329e2c06b02b60544a8a8034a787012423a53b38092113423a520380a2480a9d7c55d1d7d4e8637e939b8a8e151401a5399a6fe09249c9c05104ea188cbec52038492480a0a2c1e3028939269ee8e48a71f07e411c4f7984923de413a53878ac2426255fcabf0ac210648304abf9d9615848614a8395060d2455f537f80a2092423d8274a6f71434c275377859a45f29b6c05104e94d7e0088474a6a74e4407392aca6a318740fd8614a67f189491888d4a64b04ac28e9404a647015c13a4a1d8b8228724dec48b13794c7e120831d05650c7e18f82b2a63727fcbb58076a633180c5f2c0d517c94c4e35f863305821a9a982c3df05864a8a096c54702594c0e04a931aa5db157c66552e98a2e14ba96ec0ed19b54b662e88b88a5af0f741e94e8f83ce07c474752d1a5a23e220f5c1eb01093c0e035804f1e054b462f99106a59b42e49669004a597036c27685b50b6e4dd437b86aca58b15846a74077807603cc03b52b786b24112956c10b0a654aae3a596cea54b02340448dd2a5230b0c4d1528d837e170ca104ddd9eae37742a9528b8aba157c76452818dea1be433d4b35a50230dc35d8b34a5031ae435b8b24a4fb1acc45c5275858218cc12d524d8c424932935c70d0b961d628dac701262933461f691b519a146ae8d585a28fff0c6cacb87fea4cb115c2a84ce982024b8a66fc6b719d1006600c8cdea4c33f0482382a12001493e9ae93c113454906651841ca47f0ab479452318da24f5a912c4bf2f61) (ReplayFast.packedGroup 6 0x45f616086aaa2e34bcc184513b8692270289ad4c108c544a61d3971c9d4b5d44502813d0b0e08ac2ac861d0c3201647ab8070802f005c752411f802e047a893c0172731448e00b9302a1ff005c9d050f9802e4e6a6b6c0171ad943ce00b91d8a1d3005c9654e7f802e39fa6bac0171ae9357600b8d5c9acb005c6b242e3802e0b8a6dfc0171b7d437600b921a8047005c0115079802e521282ec0172689049e00b8126a0a7005ca24504f802e500281dc0172a5d069600b81a4a04f005ca0a45e7802e179a33ac0170ce9407e00b95729f8f005cb344fbd802e5e427c3c0172f113e1600b92189c27005c7094f83802e55e27bec0172e313dee00b90268803005c2004f79802e5c1a7aec0172e353d6e00b96549eb3005cb2d4f15802e588a776c01725d53b9e00b95b09b87005c6e149bb802e26ea770c017258d3b7600b94989d9f005c9f54221802e0882759c01727c1397e00b937481d3005c0744035802e00d2724c017224536ce00b912699b7062c9464a0b92a250124fad1810d0527ce315978493bb038c068835b2045260e1ef8e4892ff0b0caff812a92f311fc7868556816702cc4a480550aad2596059894900ae0b4a4afc0172736527401a495da65a540c34d932892af1bf44a8c017260d252e35f940892633d3cb4d91ba85730ab415c492faeb60772483c1072915090e391806da9562caa030c10b2585005e00b8061076e005c0368242864b0c9496e4017802e241a494c761046e110a492c5c72a59247e84d90010cae42ca2fcc6b72f1d037e2e38fda819f3f746af82a3203d005e00b824280df0a04492406b8d7e1a9a00bc0610bf20ec40308761002e00961f19440802f037c067806f00d6005c012835b04de33b22fcc5f91295237e1f2876128891dde71e8ca9054638e22fcc5f90b8e43c403045f980c21d8411b89830d32229c897870b00c255bc8e1875507d60fcc361897f12a20f742178e5e80db164c030806d00d608dc0c3459185463a721aed1a30b0a4922070c59709e10376360914880e3075c9b481d480c30184038806b11be0ed44ae877701ba5f1c0708931125224bc358868d2d8611b2070c025002e018446f80dd04ea1ddc1da80df019e01bc035835d0d1a343206ec96512be037c3bb80e112ba17e42c886d300e201b406e892f123e55bc3628ee10aba157c76e40dd92ca257c3bb870312ae0d3439288af0ef20374bce89f281bb257c4ae85f90b221ddc06e897e92cb257403088df12be17e42c88777076a24c450589f501bb1ddc4ab80df019e0d341ae80dc92bf018446f83b513061ddc4bf8957120e0d34ae788b31052257446f806f00da106c1f583af0df6162c8e8491388f60b4a3bbc95712be0d3403088df076a260c4ab89130eee25924afc06111be0ed449889130e3a01c4037862b2269244e46f895700de01b41f58f5d06d2257c1f7891292bf255c1a6806f11be1c74038806d07d63d7437c86830d862574bd1868700c20ed44c1897912ca1ac438489c091bf237c4ae4903a4063b3a46fc8df12be01c4035858b1205257e46f80610d160ee246fccdb12f21c044ab89dd11be0d3448348df91be257c2e2943e93bb1ac435989dc99b701b4035858b027a0604115824293a7162c3ad940c93a30f9c3609586934f15947594991816e01e206ec0e101be01c403686c50da63c52030c06112ba0374067806d00d6162c6d98187027a08e2030c96500d601b44ae8591030e08244ab806100de26444a583a507d64902030c061130526464ab80df01ba0dd41f884131321158e2b18ec2932301b466d8ebb0ac2420a030c06f00da01846a397ab2bc65bba486ceed1f7901864d38991121a255c03089d10d62274cac188cf0ef25ba436b49d380e201bc36186c52fd6274a66dc07100de01b477349a79322037c06e841312ae038406796e106ba1b4c1f8806119b5264648695c4931b1c6439f490d93221a2406f80e10da6033c1ae8f59134e2434362898d20993d664ab89910d12037c06e841301c21b4c067835d09520fc466d4f159d7241a42b0907899b701c4037806b207a422483e8d2b1fee0d341a1834f19b5264678a80df01ba104c4c84ee7afb63b224c8c0611dce264278ad17104853bb632b8fc69dcf01bc0368f149dc301c403690ff0aca3bb2684c2a71a113b369018ecc9dab04f40c04ecb845a5bb2752c6fb27363a2e16483d89cc70174b444e49858650c41eb86f906d2081c90894049c8b1c04a744e038a7e44a26efcd5b2f7e43da6dac6f90dea1bec33f969f2be536ce0358db2866b1a943558335140d35361b18b429a4b3e9c39c8fb299d346049a74ce18d1611ec2c494590e75103e38d840e993f04040bc97c10ab12afe379858923a1047e08f854d1ad92ab631391d508f21942338c62904921932331c04f0109124624881b7036a38d2248c003036636d2179d66125b22e4213ecded01e241120f5cdf103723db20a8d18127ad0326028824902a2021406980d529ba032413b9339272503260358051049205440f58085019a034ca6e871d019219c4334939304ea1924c4197732e350326124805102a207ac04280d329ba0414674919100d63de433180c9310a0bcc6708abf0e3a19541ba80eb09223a2c7bd8db51f16158422684ab0112143486e922b1a4a3e1c0f78ef71d4a09f47ab44918e3a))) (q (ReplayFast.packedGroup 6 0x3eca684cff11a123e72a90c647295547de07791f6aa27410481f84ad1a2d541e8428ec506f2400a739c0f3043135267398d489ea7145430c4d37aaee34da6d9c6f70de636ca122cf53004209129dbc10b276d52ae84c956d1a614ad669884af2131308e37d8554882b081c0e280e708293006084853097d711fc0a0943a94c3308c2df8a6094d3538495a92e50c2d295e2e085bd0b8a29a2527cbeb0b922fba110c2210f31289ea8385c52955288e51185c50b7a289a511ca230b7e2c7a526ca4d0b8a16f45274a4d97da16fc5264a5594ae30042df8a5494a32fc42e28a5093e304f44f84a6ba90236fc81d4a478d6e50b2522ca6b148a16f45234681aa261a02a8dc46b136954661f994be9c6302540488e30aa2b04bcad451f98d662cacb8a96510db6565c18d81e723f1544e1369126aa1f0254048830e94af17142de8a56aa1b1704a1555098ae62c72a83ca330b7a28daa7dc6c129d31d8c8a451ff8b5a08048ff54dfa9be53963a683e11d4927c611583e703ba02a4502858713e1537e115813d0b0e32d40eb855928f211fcb29974ca9af0d3493d54d580b637fa584c3471611533e0a08139204d53361408b68a9970a9481e54c19512098c57054b98b8a5742a5ac46b2c354d1e25191a788c215424f3c0ed13cd067e2c391a6805300a40cf4ecb87c63b2a561c70d1585335e0768cd6a5bb03049a344658a361192934d3a925b947be3b0926892ff0f7c4bf4da38116368a1ccc39923dd10ae21586a6a413018c904441f8b86107a3b6c0690ed91d9e07a8766a72f04549cb50538122414a4f3c04513cd21b60f6886c98531a1461445db83ce176a9a3c0bf268d46a607b985688cb1194c46428b85460a2a5d6d75f175906968d481a4a66f1afc99b4bf78d6e2fda3b7c08f0edd4b4e35e971e935b1afc4d644fd8d7613f2827d2d3209d19d69be86749f8f59647e354ad86c62cf2a55c5bf16f9529eb0c9604a947153437e4935869224d2a4fc583234e59121d3c13d074d52163a5874d0611469e09e8761234e45548ad5457833a515aa37c2fb28dd275629c85d113a9298e53185c5290952665e485c514914a06384870b17a148460c4811b030d3d660ff921098871bec37a9505250130e67248a4b8b16154c2c58a4b21e5287661c8c4285770fc4542419f87be00c400d8fc71eb20aec0cf80e89433287456585c31431525602d80349b6759f46d95423a8460c22a46c0fb0619037e39080dea9174724b184b7196da16f45b85489917244bc9c483f10be6489aa43d2e50c3529ae2e285bf178d298e53585bd14c552162df8c2aa5571d3c11592ab2e3a0772a3ed2a10ead17be2f785f5131551ee5b285c116bd519e23c8f78a8bf1c243838b8ca73b539c9ce545980ae016c0ee544f8c4654a422b9630a86f11e4a1b477d8b821df48bd4bdb826a2f6aa24c761228d51167249434a883039c253539d85320cac184533b81a64e72211c423267550de311847f26ed50d6879925ea42f03942918615242e186a79ecb5507de2d9270bce171e7a06d47c6434ba9ce0d2aa17c47b2c89509614c80c682a7054c1d252f583fe4bd28e0d6992381508eae1830ca84311fc81354178df25a74326541581aa039411c540187de56b296ec58b237e4b74a2a53ff88b243ca9f5c4771ef14f8635b89ca84e700cc00f8272a7bb0f94aee437786ee1222621d5d918850b2e01982caa78b060c0c393b5809e5622934c58724d14e860db8f3ca73701640ee53998a7e1bf29c9c181071e06229bbce492075102623e84e1009e1562203c407081203a2776cd1f1dd918b6317862ca6eb17a410085b6a6d31bdc6ae85528c5b1bdc31690f30aa549962a09264a68b0c24991830c9a3f347c2a9532d8e0a16ec2e5919ca653144c23153078e9e0f52981c36907fa559cae352f388fa505a4e9c13d13a5221e35d888687170ff41c552eb8b7e4f6296ec47721e54b3e1b6977aa5971accbc7521b88a248aa60ac2952ec52f6e0cd812c963318ac81d4a0b87be5e8206fca0b16322f6c06f8a31285a17145b640dfa85a037c8c44b178b96504458b40df8b0e037a52ed21b182a297206fc70501be0fac01b92c7867a100a52fc4ef0255282e505925d11522dd45ed86ff0d6221f435f89f914bd282e7ed8bdb14161afc3f14a0b87ba08a409e977f2a6e075c0ee8c1d033202a464d86c314152f6e59d8fdb16ba4974453912f2b061b0c45988292b424b1c5ed8ae2a58f10bc5bb4c1f89de1a9260ecc1d0b96174460f4fdb84622de263cc3f3225e48f48db85c718f127ee2c392c68787172c4c54231969a2dd459d83f324ba562c45485c7101a49440c5940f2b160f0c358942d0b362dc201bc761046200da171c23113f60b8c7ed40df81be562a5edc3492d952ec636786d101d12e965d28bdb17614b1e11581dd03ae46440d7818097b72e941f98bdaa5871b3ca86851927ad27d64fa93d6a51b0c348c19322a49339242a9521b8b7e17146094c158b7a296a529ca530b862ff252fca5f0b8a170c60a4a5f94be170452d521981a64ed28b4c0d322d1305e35986b1182d485e2c38238a40f06547de5203a37e154c2a19704a38737b485184f3211924be8df85530ab2150c2a084812386016449751d98b9246c28e8cdf1007203b493651c39cc612021d5cf5d075546265b985c116d9) (q (ReplayFast.packedGroup 6 0x4df43488285288a14ac840428585824c4c9ae86cf09e109f62238ba509162bd20d6c7050e421c8c458887b115e20fc91d954b077206b416984790c4a0f2c9ad8a45149e4df4348952905ea14ac2348285214e14fc2a7958104f90a16295840d08d601cc84084b3174909f6295840d02fe08246b988b7282a33b413e92fd0f4a28642ff90851fee41f41428eba8bff17fc5d54469949e00d41608935214e14fca3f854f2b0a11a249ad191277a0c1a234c17f278e5184a0742f587960b4c23c862526b64df417a802f28890a161428d2a85eb1c841e58a4524761a44a94954b035a14fc16984790c4a4d6c52786bd26fa00d4a3f82c1262613b499986650e9a161c47985c708d106b61698479249e0b4c23c862507964d6c3908a4f081a0b040d68be90bc20ee484190af088e17345d541ad8e0a0b4c1e58a4f0e422fbc15687231152203452693f9114e44bc522854f08f218949ad937d0582392420686bd24761d8c295944705ea0ba449a83b92a9606b49a784f101aa0394a0a97c1035633b450941ad881a1b0c32f81ad137a327c22e8a41210126f6676947c926b2934382931d1e7e0394a0a81ab137a24d25f7c3cb058218949ad82d308f22fa69be9444949f4cdc02c83f6948b48ec16984cd09920ee48534a17971215cc5b949358d6624d4a5683c0926b2fa45f78a4f10110f2eac6923b2a9624d41ac872107721a1c169862526fa11e450b8ced2f825b4452283cb0ada46fc879960516250f2e91d958d0d0e0b4caa5872107720d6450b8ced2f82034449a853f08fe1af46d887632ace1d441f483cb2aee268a50bc2d308fe11e44a4958d24760d6439083b90d0e18949be95b9142e3eecb0585732c1a5814a22560d881a2c4cb9f8a789f7756e46d88a192cbd29167dd8ff7054240f249ad58d24760d64aa5872107721a1c169893519da5f0402980d52a1629143b1934f0d7a55dc1f48750aaef0b4c23c923b0c4a4df47ad96051c92197a522d23b2b1a0b4c343954b0e420ee41ac893519da5f0406a80d122aa36c42b682352aed24d6adc925d285a22cc5228a55126a288a6d8c72107720b4c312937d08f211fc2c394451b6258161b79604ac172864a1655bb831206140fb8156949b293452255098d6a1acca848b14ab1b48ec16987212b75445e88b81cd165536c6206958d2105285605380a91762307a509d2a11b62284c508911d1429581691d954b1185580e92e88a70e0a2944ab2942a94a3298c5288c79293157fe382925d285622a4aff95df0d6e29daac6caf314822e9c35d958cabff29fc35d8acc9bcb5d5c7dd4b13888e15cc5d248d7844a379410288d688570b042154a8396262a0a87fd02721fd096e12d86fcaa93025404880cd01b2552212dc25b1c9148ce99d9390a3cf479c919931eabe716fc72255e18fca440430e55dd82ee5f7a682cc991a0a0a8468e49f58c5627d2589c34d162551bebdd946eabb31ad426e55d7affe06a2a37d8050d51115622a922a9863015ca374ad78d6630c2564cac915ad2c4e1a38b12a3e71acc8f955d5855a138c9ae55d3aa521a4aae7c6b50d6229faae5c6872a514616131918493e71af49a789f32f364602428c34d10a1571637b86a4ab8348ec16995bb88f61a42564c5bb0b822b2234fce4924bd13761a389c089b3136426e85110d3d2c9635a86b3164956e635a86b314ed02beb8280af235d567606985328f231ae43c852e585865672096c1a10259397e37886f32b7256ea6c3c47d2875325e35386a90c6213c2527ca4f17d9015699b805507ed1e966f38dc51b0e1e9464b4a4d949a447452a4153a5ca17ac72f8152ab77563cbb285b2983f3e7404a8951183e00d2adcc33b06661a9aad8ca2323762952ad1d3a92b452ee637291848ef7148c46a40af80b202ba1f6c36307da1dea5d5cbab177156a62ba8b20ab4725449cc559d87b2564c2f1559787a6104cac9c3d303fe0f6298ed44d263a1a9214fc0e7053d56369f98ba6ab13154c37996beab0b505497e92af281e542aab9c1f714e91a56319869497bb56145ee9572ab0b42ec69d84af217d48c6b87951697bb12c42558d3c976718ac91894b30d552e9e5d383f307e22f725d3cba707de2ecaac0c14f278e559aabfc9450aad26f65208ba5088e26f457a469592a21a5404a8f9ca30f59cc057d705015e03448e74bdf833a151427785b69753039cad1469f820a14c234ac9510d3e1a5406c9186888f111c1f98ba917bd55f622f849711a94cce9998308aaf31acc3588c36aaef17ac30b49458dee251472455758eba1cfa8c2c701230955ae018956aaae7350425690c4aae32ec433e556f81ca2352ab6c33b001955ae277947e98771c3461d51878c623e748c386d2aacf5a142d955658d6a1acc3588b22a55b4b0495655639d8242041bc8ffeaaab187430c810b0a2a14baa82c32b2a0935266a4977caa235134a88934e9e7f542c46a4ca7b0163962652cca50542329a6b0d10721ce12c46ad49939ac23e3c70c89931e7d285e5608ac727e6285a443c263110d55462e295de9a6f34dc85852b5a56a429aaa6d18129764d3aaa5d7c51002268a4c6c75f131954ee8c0962f0d5954de18b8192aa5f007c251552d801a1a9aa94d1810cce4d3a083c1072f053fc67ce915f001a18c48c34f9d8d4e1aa404b89509a133424aaa8cf7054a) (ReplayFast.packedGroup 6 0x138c6bb4289977250aa0d2c2e30e0a193c00b81a50d720a242298a8d068e100a229c6b924ba22a437f84b30f4a497445488830e0a098c95d96c508a6187c2ff89248f4b497459188a885130a243d249258e422ddc349871d068e58d474d927e8f4b193c0d2925d1152220c3d28a8d11ba577c23587e5944e161ca2a47a5a4ba22a44419551141e2374b62846b1f7628c20d2d25d103e1bfc57286b7034a53fc57545ff8b1617fa0d2c289124902c64a491010fca3a8c058943b0349193e32780172aca0a245c081ad1731193e00b87052aca57b4a1542e385c6005c37f864f2b9e497425988a88c9f005c1718a290dfe497445488830c9e294446e846b16662dfc9738a332c8a1e94b484b338e0a28a492e88a90c9e220c46e846b2d8a54345b99645164757bcaef4a5195ca005c1718a290c9e1c14a868aea94532e043828a290d7654345cc4a29966617047a949bd868e1b6a171ca29002e0a24ae7925d05c626f445488a708d6220caff8a510c7627b42e28a8c94530a24514925d1152220c00b8b230c9e237423589bc9f77160ca2a8a272bbd26f6382858728aa26f2591c2e32c0528a61448017145224963278bee85c7161c878892505c528a6591956514520a262c3828894534fcc5144f53aaca50b201bc33d006d12ce2598a929d3345546d8c1710ab12fbea1684459442171457242e3851243c48f78515046e1d841ee92f9088a555408592a71dc2343c1e98e0306de292a144c13d05c60a248ad4a2387d65f42327c6b90d6e2b92144cd5502e25d9a0a9cddf02fa42aa00bc01702a6563432786230512552414249fb827a27ea142c62326b611e45348285286d193eac6864f144529a69d4853f207529561158a6903b9288e00b958d0e3a188c0a986bd24764df4169943708fe54a401782c506d6308414a929f1186568ca5185490d861b3c5f79509285a0bd46d88a2314aa1c1489d4befab1a188c00b82d326fa50dc1b58295118611fc38e802f2b46054c91d9529253e1b3c3618c210a92528c35e82c50e5222bc3bc8a132cbe2fbcad88db19f063a94534974697df5974b2f4b1382764e6a557c5dd12d713b4a09461d9ea6187227ccb2b12d613e2555d0f328752a7e2f481c52df129862d486a494af039c8e549cb9932341467947238dee533c2ab44379df6571ca7384368bff0ec409e822927ba35540c4446980360504b824437aac20e920d2c761290d054e00b86bd24764df4169862502a611e423f8f5d08d215b41d885ff277a0694ac6871d26ee528c1428107031106961d881a5086e5dc22ffc01705a611ec0a9862508f24df423f8f5d08d215b491d87210dfe408c0d2958d0e3a4ddcae994a3005e4a7c142829511861b0c2ff89cb0e4653d24f9c6ff2e911c8e52b8722834b14fc0d28bad2acd272e1f2918688d3563400b82d308f6189423c937d08fe40ec2a4815308d20ec400b41a587ba0ff477d82c903490a46148952c8fff13b48c7415385a648ec00b87210762189423f937d08f23d7435e87e313f211ec3b086910e3a4ddc81d939913e60a542a486cf02a623ca259c9cb1519005e00b82d30ffe12ca52ec5c1287d12ce23587050e4a2cf449a8b42835b1704a1640178e16005c0d6872505a611ac01387ff0966297200bc01705a611ac35e87ff096606b439087632a06298200bc0170ffe12ccadc8ac92859005e0d687ff05a611ac259801714c31c2c3928a5d915220344918aaf126a2aaa00bc3e505a64df40ce8bdf1cc63d6c00b8250948b4d6ca334923924620fe15c8d14899b132426686148c9f11ec32747ffa9be06b2259c70b035a1c8435e87ff29be1c94a7482d308f606b4a6f852b2476552c50982f5096629723ffc2d30d7a06b4a24847b05ea1c2c0d686bd05a6512439288a91096229c23d852b07ca48ecaa58a4509662dfc52e87ff004e597463c8b54896722bc41f82d308d624d42598b6c948b1c2c35e8725114e0b4ca24846b149a284c0138935169e4cb463c8b7c926b22bc3bc88a91096445a482c6b30db506b648981ac8c9f1a1c32747ff8e422982259c4b3245e0a9c1528f9a835b1ffc0d68a4507c624d4af78a9f167a2d0c59d91250aea22a442586c10e421acc917833d12092a7e52286c1035a0f8c390959908fe4ccc38587251152203454f82ad058634545a74a9f948a24d438595ef0ffe06b435987210d821c94454884b07c62986963890586220c2404c91912f8a14048b58d0c8fff24d450c8a45059a06b420b974f152624144848a0f150a2a34394870b116221ecb8a820d041e1ca4458887b0d6648bc3ff8242948b291449a8a130dfe57bc530943f068e2b8c2ba8aea94c3284caf7965e94bb5a445754a4d8d662dfa522c9352b722864b2f8dbb154615d454f4a179f8234cc1539046926b244c0d690f123de1454297810b01fe3a64169846b14261bfc3828725080622a44258935068e2884a4b8ae494271acc35a8ae4937b289ca154935951a29bca5c8a0e8f4b2dfc2ba8b6c8e4729842b98a5c8bff1acc35a95a9162911a629590a68797145c291943285eb285c2ba9664835b06b42b682d30796293c91d937d0e4211ec23c83b92a960bd48df8b13081a1c84348865508d20b0487944699fee0b3449a90291bca224217ac1ad05a60f2c527923b0e420ee4169847b162611e4312935b081a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x519628b86d2a8c71af497c454b8a96153426d5447af4e154a3cdc5230f3551167fd850b200529fe1a6834914fd186e28f861aa8674cfc99b8954a7ff4ffc99954258d0e5eec7dd9805269d5086120831d0fdd4ffe4838310a7f316248de449189223bdc24894ef1c554faea73973107a54f862a8847921e54e0e9c1817ea7371a2c39e533f8d8218a41358650a66f1bdc9ad8e48a65b5234a11519b8ae2466a8c2d18323094c562c394451c9211e42a845e39c06178c92f52f98c4a54b2812c53f2bd658b216ac2d520494b1e35a86c5258d4b9635a92c7a9d65a4a953c5cd0bee518caa04d758a3235d2646c5e105e63232391d4210e4549a6124834a957f14fc35e862527322afc4bc8f5c875701440b483aa9fe35d047f84a5f8c62297c972524f8d1a3eda91fc359247d2956a72894f14a948fe3498fb6a4431c049f052178b8616ec0c84437886e1c74981512b8eba44aa903c26315c5239e207858d0e361d343a588e72d5a156475385430df6392483c805900a60c44187890703113bfe2c6862d0a7e51548df940d1842578c9ff8efea3f32a441318ae886ef1c6c1bb83a4a32b04e44ab4e638282398c2ab4d878282361a45ec8bd24991c4e38086b10e2538be71791ba87170da41fe91950715461e1b493fc8e271c4c3629186a3971b143be51878b9a59e28c2c257266545ae5d8867aa29f1b0c9eb513b858243a2215c6bf2c8a2ed4afa847d0dee10ac7244469815211a2892cf290d561b3cb9a501fa7d6407a52ac5832c8a04f423e8a54a22f0b24acb477b8ef61a92874d6eb12bd421e34184c30cf5414e0cc96e2a01b0b24a964fc184ba421a7ddc4992af93dee72489568e534b048af415382a615b4036825d0fca1ac438287251152220cb0e863a86fb00cca91415380da09743908f7b0e5222a4441863519c21f94358837d0c761afc30f846b027a4f74b22855928760bc429580df0d26054c8ae86aa9ef718d47a9d6db19c13b9e458887b115e1de4454884b274e47e263ccc791c2538b626484d10aa13386138806c99bf1ae48c24c9fa192195c8064c7985923f1a624c6c3085d2c8e161842f0da2565a3f2cb230fca57bc59e870b0dfe1c9498a88a88fcb1ac45918b3d0e16111412e908708d6111412e87e505112c8e35b844504ba0a242e28b22934b138c4d24b23888a097435b925d1152220c31d846f08d65e4c5188c9f2bdd111600b8ae5088a2e02461c36f11852b965728017088a28ea572c6b327e529ae23e8558948f0a045cf4a2b803e101231bc53f184249a2222c637088a1ac4af78b7f28ca2dea222ca2b0d62111402a8b230a7e4ea41b485871c5a347c5358c48888b1ac4a16863700da2d7c2228963169e289c1f7853f157e44cca1a86c326251116a16844524ba22cc41483492dc918de5158ae506d2291c2e286b72bde289c92e853f1152220c63c846d0c6e2ee430f871d273131e6235846f12aa28c2572ccdf15ca1adc63c8a470b8a289c29f925d07de22a4457958b226620343bc85c70d8616cc0c59633147a48fca1c4cdf95ca1adc63c86b70e0a50b41f79671088931e69f98a2c95cb01b435b8a2f0b8a50ac3848b6092371b1448d4a2b99be3b9c6708a2b144e2cf43858725114e22cc4148c7907e22d3cb35805515c93b9e5158b3d0e161c9445480171d371bfc599887c9c53165c8ae4ce1945601b45af4a2b948e171466f8ce1144e28ac92e83f1114e22cc63c8829145a59ac02a8a2099c301b467085c5145d3386670806d167136ee156970099bf337c5464ce18d6e36ea66fca470b8a283a64fc58328aa289a64dc3692731323e2ba8cde96671ac459949f58d8627d2443c347110d3126591942d28aa1114a5a8bb99706171451e4b338d662e02591ca272859230e31988c2957f14fcab547a58d7a1e92232c6f708c9294655f8ce094531accb2549c18e1e31224cec0d5242d24be1f3892e92bf26744af492583d248823d2c0e7267d193e0b68c9e8bff1c3c64744eb81aa43a207ec0fd20a512ce2b88ae688a714ac85544258ae259420d6c6bf133e0fdc8a78091015206b420093250df225440cc943080ab0b0c99b8a4f00aa006c00f943b080a1be4aeb9430880b04ac99284f085c70ec41c541a59bc617a2036c4b3034a0b8c22987050d7e01b44b18b7f0d62101419e8425138206b43618b4f0f4a17fa202c1a505c6114c259806d16fe258c54686bf229e4974453912f07c6005c390899f06120c445a782bd058202a472485ff0c9e101436186a1176238a4b7b8b7c880b39243159377290200c438e93d7183e3dec8ae84eb224e1a0c074849f071210122ffd25d114e44bc59e91ed16f501b60d284b305c6114c00b806d067a17fa3d2c6bf084a10ec1a9931327ba0bac3538f29284917fe35b8705080506b6161897f1a1e282c28e920680db1afc8a497030d6e453c1f1830906220af416080a91c9201b40d686c30d42326c2e385b105e506b60d68e490e422a4c32786550c564ddc38e93d70bfe1bf42758389072e03a410f843e8c9f539c34683b1199101b635b97c500da1b0c36281ad0bff2e6c13f862b0d0619ec9eb918109863b9a036c06d24b912ceb6d81a488a75b6caf7925d236a22a2171c1a5002e497445488af10961de45c096db17320f8c35f86b30db62cac19e96330d860c445cf93d70132) (q (ReplayFast.packedGroup 6 0x4240c48123020a042406880cd22620e641d0907908b6093c08f4e23aff23fec286810b1fd20c6c0828d0100c603fc6e28039011204247a680eb098e388c3cb878d1cde4824139c05f2e12191c2408273059a4eec2a78e3e9cdf0224680803919da4822711c1091e9a079c707d0030c022f926a4c6712ce933a6380945a99371b0c3cd4c3d90425ce238ac71507e21b14b1c47eb8fd64aea5ffc73920c52ff638d935497f709ac13690fe86171afc1f38311061602a489d4bc584e20d647db4bc38e321cea5e0c1e510812efeba09422974b43b473786a8930706744c1941095bb1afc9fe82c30df254b2443c701110d250e8a88d670a563a9cbf1942928a5240e07991fa8b23250c5d8457fa03241b41528d56886f1644684443592063b321d2c55d07490ff62e695ab22f50e962558e8d1072216c2bf438d8b2e1782116c59d10d906a611680e8820f041c77d82c91f3e06a403695eb04dd0b8e3bd85b083533bec164838d020e0e9431286bd1f3e571c03693e905c606a4a77956e85c70f7411482e2874b041c7cf8ce0871710d454c42e3a8b209ba083cefb058e0da4b528f9f07fa0f741d889dd05c61d445d28107287a10fc21b823309da03a2083d5c707ba0da41fe83b112523e7c77d82c705c62e94500838d05924fac0638be7074a0e2c003810715ba4084ba38c3d02be5b048574add9df60b1c7cf835b02160da4b5292c113ba618417183fd07ba0b241c693eb0762571c4948ba514025eec350838b074a048c21b895f2bd62b72171c3b107fa0b8a5d2c3fd07ba3bec1648369071a4fac1d880c717ce3e7c3bd88d50b624b04a1e8436871b3bec1fe871d071a0ec4981943d000e4f72587c1411c9110d621a8af0871b18ac38e8c9a85c71d2c1c6835b04660b8a560c2071db9293e38c9648943b5f144d1438b8e361d7c1d9838b237926760138a4f05a50dfe388837f2dea46da497c6230d0a1c64b18931701ce0ce48c795569203240440b48e78d6258ca45bc37d08091e6e67495568cdb5b449bc43c98aba159477541518b1a05443cd935d0cda082429f88e7238e1a243a5874d0ab20f24901846b08fa22dc61c9609125e4ffc125932c925f1784ab28a1d05e61c043d08871081a24bc57988dd254124be1388fc9244e52d2473c53f0f36150c0a8975b0b1a4d7433686fb0de62674497941508c6239c77c8163282a557c2f082f322d254ac8688ba514822eac223856f1c464e8470748e7876a239a50ec40d06b2178450e8aff1592415a4cec99d1df205dc9ae879b04122b024ced35d02a21e6c2c6853f0df61bcc1da840f161e1d3432792030a56505423192b482a31e6c2c6935d0cda14fc379899d076a103c3a089190e96193c4738559161e14ac95a852702a12c3e13883590bc230748248fc31a922b224cec99d0dee5014587853f0dee471c344874b2a9e45749eb4b0f8f364d74104864f158314ac1ac853f0bc22b0450e906f159329fc5874ac18a7e1c04179827106b255942f0906f15822b247eb91b1227d2b066ac82a71fad2676336935d0f361634361899d15821bec8e3874d0ab211f472486d1222d2b06104853f183a32345e28c1d17f62f0456096f3177d2f0660e86b713162f0c3be8bc097f72fe45fd8bfd0d6e1df25e2cbc513162ffa646c70116e926769ae879b0b1a14fc4ce92ff0e0232342b78b8aa5ff1504361879b0cda4d7429f86f7080a1b4436795650daa3e0c44b960910f926762548ef926ba16342a0962f0f3614ac37d899d07be2c8a77cc58d0a86193cadd499d82ee09c489f8ef91fa91e6e29f935d188a54248a986f30eba08ac89686f725fe146c4ce879b2f8a1ab2a84c6f3225a5b1c37b8d632ff2542440d80e70a2e576aa84d6c71d4d2c3e55d8347161d4d76336858d24b3150437986f714a21a14b1885430df61cec2ac874b029a4962336c095012e4d7406d853f25fe19b4b63875d0b0a206c30a466d8cda3654b15874d238e0062a7fc10122c553be8ea93e92c0213c2a75d76f16b9533e136826b00690f6e7ad83daa983419c6a882a5202952f664c9062a9731bf48c1812920b92b767df8d311ffe426485682a315b90e2619c821b297a19a41c48db4850f01a404785052459010e11e82a100860c5c1434f99847a010c1508f98a96b53045b354ad861e0c4482ac3291edd402e82a900b054a3502903c74d0e960d649418ee1061d02be8df85530ab2150c0574de39aba155a6a4d20715150c967fb8d2b20fa379c1929088886335842188d488bd7378c2f554a1a8621be409548278dd636ec413548791a6205a49ec46f165624f431d44f7a6ba1e94a5942e58e021aec44187f910fa237427b82e4a8af0a8c1508d2f277a410289ad135231d4a2e09e94e504560772938c13d1889109e21394568697199ca5d4291a9ce0a441a5506584ba005a75ac58d2d5e1bcc3a043cf879e524a682d20d106615942859801195532e683a8c99a0ca3ad42ae8eac8b23164464c9271054234142b08cb8a4e333cc2b08cb69933326415382a52ab51646a4385611d26164465d4903a516240a584d4a1065a49c217ec2fd06b1186e23193290c352ad66b093291a9129e65848a7906922ad2584c34d16114ace07392b2a92f5f149548306a91b512c27854879a0a3eb2a3fc71b2ae951f603180691a5d519e287850d2139) (ReplayFast.packedGroup 6 0x35aa08dc0a5200204f41d085ed0142082c7fd80691ffe3d7c6e2808902363ff428284e505de340482c80ed06961dfc3c2855d0ac21f448018e9f0a2a18241028f4d246235ac784809328ba03a4203831317823fda177c4e504163fec7ff80a52002132c0ad82ef1d3d13961058ffb1ffe029480084af0919046e7ff820b1ff6029480091551a0212bc7ff91551a0204f47af8dc504163fec82c87850fa2216c0529001027a0e842f697fb0af23a7c2ae811b02b2400c43f8f091ad63d32105d7f91ffd02967ff80a1014a144c25e852e814b3ffc10583a10c1e3d34300900302e634040798ffb095a00fc03c80a50efd12368aa8d0088e720cc906848d0022051a238c4871b8911263318d0087430e847ff43cd88f63e921d0c0a107423fe41e68449268645b4801941308e205cc4458c1c88e3400c7fd90010956116e2ae8b6e88930e847fc83cd1ffa113c05084a90b16400409e84871b8a01142798471105a20c4419878920b23404260815b1ff64b1474f43cd81420f321d0c0a107420f362888530874314ac2658d01095202846b78ffb0a9e40047fe83a12006145429843a188a215743ef834b1e9a127c6e2434b895e0cfa1a1c4af0ac20cfe7f3905885df15845b742b5aff23fea139c6c7200d082e2a78ff882bf165ca8540c584965252050c0a11ffd028e0b48e9e814303ac08580ff021204147f48dc51e9a3404044803900c6028480380a3031e01e49118f95095203140af97092e66082c7fd888b04e6191c177878d0d263f8c4a183151ffa14143cb420b8142401c0858fe9020a340407f8dc50146488cb84803901d601e4254834a8147028480381051a0204247a680ff1b8a042c7f480eb0efe20ac05184a9018a057c800833f1c7e082c80182b52ff23fe480286671a2651342258ffd09e6141c27342b58a9e222a105cd0102be4004300883b2009057e25884af1ff240142938ffa818b079c1059003200212c425783431ff1028e3c0878d0efe491c0509007020a340407f8dc5007204247a6810b1fd203ac0af82b5018a079c0f281e103c6400c7fb8f091d3e11249e398230246278c1dd8fe301463ff4a4184f31f2a0e847fc434394123fea15ac7850fa21e043c6877f0f6e041468081091e9a03fc6e2810b1fd203ac06982b51c7e06e446c93bb042a335c7ca82cd08323f8ca59824b1fee0eeca3a93091e110ad615a834286a321fc78442b582be1e043c6877f248e028480381051a0204247a680ff1b8a042c7f480d10d423f8c18a8cd705a206c40da82b51e120eec90881a686871e043c681051a0203fc6e2810b1fd23ff41a88ffb068612fc25a970b1ff213cc9e984731c3e0b3416886351f2a53547f143439ffa0d441a18ffa86a3057c800877f1066028480381051a02018c07f8dc5011204247a6810b1fd214146a797fd2352157432a8ff726c6400a1a1cffd02be1e143e887810f1a028480381051a0204247a680ff1b8a042c7f48351068617b4739834927a65fe47fc4351ae12149c1a88ff886874004050900729760d2c5b786730e822b142b88ac682bf057c7fe83431c1d057e075810b1fd203fc6e281091e9a041468080a1200e15b4105833f1c7e62740af434382123d340509007041603ac0858fe901fe37140828d010ada0cfc71f87850fa21dfc03180d104460c6418a8ff71fc60d0c10a81b1036a3c2408e94c28687042c1a18fe8867f1e143e887810f1a1dfc0318c6903724eec9ca8dcd042e085466b85c1067e3f8c350920f04463ff2105c1e703ca400c8cf8ff682bf3fec3c287d10142401c0828d0100c604247a680ff1b8a042c7f480eb02be1414a228ffd0c02467c5008ff71e1210649c6415f8efe02248d48ff7233e400c052cd0502be3a7a050c1051a0203fc6e2803901d6116c050888b00f202847fd850d0416400c0858fe906360414680806301fe371404481091e9a03ac3bf80a51082078478440a181424004105900308b63fe40858fe906360414680806301fe371401c81091e9a035406884bd231e4af48c0844b0b2e3ff428484f3123a13947848847014a1e4c9118351868e4f4a105c1091e9a079c07f8dc5020a340428780eb02163fa418d80a12002116c7fc8063284e1e0c80284d10416222c73792ef23023ff49e882cd23a9082e82c8d008143116c7fc810b1fd20c6c0828d0100c603fc6e28039011204247a680eb09623a243bf80a12006143c0f38840814303ac085810501fe37140848f4d08b63fe4680803909623a2410587850fa21e043c6878300c63fa406a80d3014a3c240da81e113ce335c05082150866509c7fe8fe3059a106471f850d0b5252cc7fb805b1ff60f34351869b1bfe117c91288c90c9502963c0878d0efe116c7fc810b1fd20c6c0828d0100c603fc6e28039011204247a680eb06a246a44208ff703c63a7c09180a309e63ff42d689e3035e06c466b83d11fc5028e05280a305a206c4a628fe286a314342848ffb26e23ff2105c78710061e043c687831fd20c6c680806319da3e5446c8e1f25ee0b6c71f84f3036206d41a88ffd1e12082c08e942710fe143c801445b82163fa418d81051a02018c07f8dc5007202240848f4d01d65fe47fd850d1c4640042578e890efe1e043c391a910821e344018ff703c2078c7848e9f07423e5497b82db041633b41a843a1820a))) (q (ReplayFast.packedGroup 6 0x49e800812110ae029471f81591ffa16b40038ff901723c242f980a10cc6049c2bc84ab296e3fea093c1fd0b8e05642ae94791ff6144c9a584a508c252042d8837a824305647fe808f000e3fe42d6850703ce01dc2f28d01014220cc4358e8d0bb63fec06194b68173044c0d9859d2936028e3d389fe80ef16b405080770172340406180a316363fea051c0a30b59030e26084d31ff6157480040b980ee16b405c83511ff6157426890008173001c0528ff90b5a02e47fd98a1269502e605c831302b23ff428393cf0caa519413940778172029471f80071ff201240ac8ffd00ee3a7c0618d010242049c7fd888b0891049e18980a10a264d2c252802d271640147fb8667064e401a090c0a51c7e001c7fc804902b23ff42d68507095201e43bf87851066216c9b78ffb097a40042f98578818705647fe80071ff2113c2d680c3095213042698ffb0fbe4002061c0771d3e06447f48313000e3fe40528e3f0186044c784809303fa22947fd8b6f0956088a061c0771d3e06447f491651f2a030c05c80071ff216b40f381591ffa029471f80a102423f8c8f88321047e3fdc803876f261e44f43e88093012217b46738216824301dc74f81911fd20c4c0038ff90b5a029471f8095024e401c1938ff7040622947fd82190242088e0b490008433029471f81b103724b7c6e2412782b23ff42d68507014a38fc093913d03fa17b478481b3045906460508319062a0c6c7fb8fe3200e02549874077800e3fe40528e3f0b5a5e5c03b8d01032237148c880a51c7e04440ac8ffd0a0e12a426085671ff501de8c58785242a1f3c05c8313014a38fc0038ff9009216b40f380a100e601e403b888b0952144c29985ed06820862003c5ad03ce029471f86c7000e3a7c15a9797242a462c3e7878504460c4c05c8215082e455468082e700ed0ad62b282b4800f45542468f090412001c111c1591ffa088c8aa8d0100c612a436385ad0a0e079c04789030bda14aa003c12303fa024c05280a1062603a428b900706360c9c1908fe91fee3f8c9c894c507ca001c0ee448d9a0203cc0528e3f00c61b1c0ac8ffd0b5a141c0f3808f0b3a4c6c4ff87bd0f6e032c3e58313042a0d0620b82e786824e447f442238d8e123480087871e12024c17381fd044605a4680422382b23ff42d6850703ce029471f80a100c600ec07980790efe1e14419882b04461f44189821701d2144c7fd84511a9e172427442e78b5a029471f8e9f05ce340401d80f300f21dfc68282b485cf123480084c704120b9c5b74787891a40042d681591ffa029471f81130b3a404c4ff8d010f7648540b48e9f19560ad2246c6c70b5a079c0528e3f0be6123401d8e8924864fea363c0a51c7e06c40dc8f5f1b89198e05282090305183e03191e51d1118062798e408bcb018c25880f323ca0bba2d6c5ad041202940c490031ffe1454050900509aa14ba2d6d00309cb13942d680a122da3ffa2d6c6011ffd13967ff84d189a240121dfd3750bc105667ff83bf1e9a1394c4e8158877f139405083bf1ffd159e65585650f6a20f49b745278c1214c2272c0a51ffe49142ac44719dd2463474644499fce01e21dfc5110c1e14c2173ce9f014a5fe40c18ffb139a5eba0c8c0a51c7e04440dc80410f565e5a0acc5110142056468084d30a5d05660ac8ffb014a38fc050807301e606443bf87850fa20b9c0d881b91b8a26a47af91010b5a222c8018d051d3e07f49e3947921ba0b0c1ef95f685cf144405085310bda180410b81e72005064607980a51c7e00ec28880a10bca01e20accffb0412029471f8f09022606cc0f081591a0200ec07982e70f9e1f343c187b900f20644165888a85cf08247fd81591a0203cc0528e3f00763c240f081b30ada144427180a1042e17b429684a9098e01e48098ff90efe1e0ca0f8833241a0b9c665936f1d3e0814a2241599e12144405280a109a62734296900302b23714026807101590b9e05090dd0a22029471f87bb26120b9c7f48ee1065a0efa173c0a51c7e044c0f087bb0322165c05090dd05ce401c1d0915d1ff50e860f0808b00d2143403a42e7865e0cec7f482af1fed0b2e2cb9150855f03dc96d4159814a38fc02080890a1601a42f6811303da06dc0ac90010c1e3d340778d6b277e47ec3e682cd06261ee40c893090b2e0eec15787af05963f8a0acc0a51c7e044c285855d10da165c8a88ff902433a34b47949a8237044465540a38aba15940519000814b0e84052811b02423fec1738e9f089251540ac8617040a4732224c1211ff6144c224918f02423fec08d80a5234d11260908ffb06a312fc80242e782363fe4052900101420b9c25484b108910b9e0a181211ff6046c05283a105ce0d4468085510de61becc2886170a3e118c262900486a30294039818685cf0e8417390030c123ffa173c3511e12029480083a10bda157c17392ec86a3046c052835128aa159a1a8c35120060294800855f02423fec08d8ff9074217b40508f4d0c2e11c468082ef0f0a216c2bc4471809e5ee21a8c11b014a04f49a0855085df00fc744412182363fe40529001027a0e842f684ab0aa204841778e9f0ac25fec42b8833241a34146a78ccb20060d447fe42ef8742046c05294551ff24004255813d0bda02840ac95611e9a3c240ad8d01007e03cc03c87850fa235ac238420b9486) (q (ReplayFast.packedGroup 6 0x2961a483471511028e00886b100ee29bc05280a3245e12cc57540a584e201dc00886b1014229bc8a080a507722b84577834d247e295431b8a2115d216fc14440a584e2028453783591f4e028e1a68ae0814352d40508349069a29ba050c0a100260042050c0110d6201dc384840280272a3c1318ae6802301dc138835915920284051868d0d261954008801307720dd40528f4302de058c0bb8e391d2633ac05b87090ae215843928fad116612e441484212792303a05bc111007612a40a4918b0f0a01e405b80bb29924f8c25f8fac814b01dc0088ac9296a328c2104013959209c41ac80a51f4d0046051869309521a3432a80a1159201dc13883590172030c09383b9026233ac0ac8e890efe1e04900882f00223a4c1c8815d071e3e4c71c8fa906460a3c00993c3026500462548e890f0220bc3bf920d028a60240088fad097211d47d54159807e04ce7d584c91f6104c60988261152904c62548127041219542b6813103020e441c7813301e63a2414587811c7a20bc7f784c9097e3fac9d98fec826732a467f8d19047a0c8c14787dd105e348425484c9097e346c9d98d1c826304c407580ef01e626dc64a41318952049c0ae8655026204cc0ac8cbb1a52347433498090ac233fc3d987b5047a47a441e9235051d056632a8e8905161dfc90681590cd241a4c048eb882b33a74c048fec82671954333866f1a520a2c7fa41318952049c0ae8655026232ec0f1937b1a3a12fc690413182ba12a432a8e8905161dfc906813102b204cc25f866f1fdd05662869809279e3aaa099ce890f0220bc3bf920d20b63ab49af8144826312a40ae84c90972418490688330d861954bfe98091d5e025c22c929f21e5049e10486550ada09c47d381870312345c01e80f31d120a2c3bf8007106619a4337904d2082124c286848f2ffa15749e7844b2086412481f8097027e48c42a68e7e818709c41ba870b07721c947d388af296a1de48908aec8173028c3498ac906b2135482280a30d26133c050856d1b61028e0508ac900ee09c41ac8fb720960ee41ba80b9152a030c75b812702e2028c726412784e2412c06182090ada0604090c13d0889030e1c881671a19028e130959b022222d43d691eb018604840518aec82431c24a1f86b5164d030e0dd813281730d64564807704e23edc052d4b50842208c40f87250e1220943bc9121164d028e35a93cb037650aa050cac900ee5594917407786b209c4541838b247e493c59a959b00ee2a0ca1f8a8306b23e9c1dc80a10b7e18dc5cb40a194aa28fa03bc35904e22a0c1c58fa7247e0ee492780770c6e585203bcb352b361e845b5877922422bc2023d2d12215001e023800706a23ffa023cfff000e0284a5b4007800e3d340238161000e3d340238ffb1a0201dc2578165200101de0528e3f0076028c0d8807702b23ff47fd8451000e3d3419f87bf1b8a47ac0e48f09022604c2051cfff00ee001c7a6804702b23ff47fd8451014a38fc05081611a02059401d9001069612bc6e28d4f0f7e3d7c41c882f1ff2216c4e7857d2b862b9203bc0071e9a3fec0528077200215748018fff237e454a03bc0071e9a0594023cffb000e3d3474f80a3008e15840bc9000808f01dc0ac8ffd1ff61144282812102b23ff47fd8e9f00ee02e46a784a908a2141405180a51c7e0444034808f014205246658f9706ea3c247fb92e31f2a011c27388450ed608fc9f88fe2817305647fe84510a0a569a051ce9f1ff605647fe80a51c7e340401d80a3018602e46a740c3814a38fc03b8e9f022205647fe8ffb08a214142548fff0186400c6558121ab4a1eb2061c00726223d32051ce9f1ff615942b0900309ca400203bc0a51c7e3a7c08881591ffa3fec28280071e9a02847ff80771ff213cc6e280a31116159c80185150a4d02e641c883d23161e244c897368147029471f811102b23ff428280071e9a013472d85fd02f206c4784900103d212ac2b0949b08e61e8a03bce9f1ffe3fec0038f4d014201dc6e280a31a02132c8b7900303e2001c7a680a31a0205e480085610996029471f81591ffa141403480a12e6e485480293bd1fd214bca138517200d028e0ac8ffd01460d0c80040a3800e02e47a640779d3e3ffc0ac8ffd1ff614140038f4d014a38fc7af81c91e1207a403b8fe922aa340401d80f50146400405cc4c72749028e257856100f211cc3bf40779ebe01649b2843c800f3ffc2d681e702b23ff40528e3f000e3fe402480770172028c25484d3097a34047fd80f300f21e0c14340a3814a38fc0038ff9009216b40ac8ffd01863c2408981b30b3a028c09940c38172001c7fc85ad03ce05647fe80a51c7e14ac2f681911b8a048407980f71a023fa40269365085a0bfc06141218a5602e40908e9f02d2049a0c8c4f30505049e2f68077014a38fc0038ff9009205647fe85ad0a0e079c2e3808f1a02018c481922d03621e0cab080790b62222c2a2934a824314ac2f68077014a38fc0038ff9009205647fe85ad0a0e079c04780a1022236bc3009213036237142b28ffb2696007c05640c3839e1dca05cd001000e3fe40ac8ffd014a38fc2d680b91e12023c28381e700ee179468086630186165cab081af200a0f841048ebd03b9030e0ac8ffd011e001c7fc85ad0a0e079c03b90010bca34042f9812110ae049c25480c30af1) (ReplayFast.packedGroup 6 0x51c5aa83312bde2d9405186bf16fe1acc1218b9b03565c0437183610dd205348a791d28357015479e8b55066257bc5b28b7f0d66090c5cd80a3055a2a4c794834d067e1b0c36e9638829b138c1218b9b0e3a01545aa83312bde28e43158b6501461bf429b814d0d8601ac15681ab0a7e2e420d5c18d0b4a50e20a6c0551e7a2d541988a3904862e6c0a680e701ca13b4367841103562e440c68f2c829b14fcb9a4055866257bc1218b9b0c562dfc35980a307be501409582c3264a1b0c0a689f3173a1c6402a83692bc633bcb9a405584862e6c31580a3280a1b0c5b28b7f0d660cc4af7814d13e62e7409583df0d7e25d45a18b2307020dc48978ce9173201543428467299d05365b283f1029a2d0a198c0a316fe1acc5b283311732009c549834d0db6227c4148f3d11550cc605186bf16fe1acc5b283ab16e611bc24483310db63a4444b889504ba220c406912f07ee18145aa8f3d104d122605186bf22921d8c051809916fe0eac5b9846f0e0218d41218b9b0d6625d438c8489092659744da4493815218ac35f853f273229a4610836d09de5bdc50a44898a562dfc05186bf0d66090c5cd8b6516861c441f888c50d8610bc9eb840d1ad242f21d9c6bf29d10eae051897508550e06624958286635bfc5b2414796ca203441088ab15250286ac188cb101a48740f6911d119a201c1f880a12f4a4cbc1c080f7263e0454a1087f10bae48540a3424396ca028c16689710e1a0cc45ce925d1152229c459880d225e201441482431686560c9c486c30d9a171c1d58b552e5649ec88e97a503ce03dca1043ab81461afc1619291141650145cc8ba90dee1f94a0d8c9686632d941218b432b422334446833116e629445cc891b15250cc6466888d0d8a2e2438b8a9284872d94549953d029b028c1f591871e79028e0518b9b029a18945cc8aeb07f22a4a0a6c0a3173605345b98243173a2bac54983f914a22e620a6c14d16ca028c5cd8243173a2bac38686c51c5e124c8dd83eb1e7a2d0c44c836917fa223413d83311711053654980a3029a2dcc26883ab29ce0ecc9548cfd1e4620da1d9c3ab04f6028c5cd8aeb068e090c5ce939b173244fc3f543ab84862e7426880a317360eac5a1873d273646f400384d7098644fc1388ced0e5224321d5c4d1014604c45cd414d84862e741db83ab029a44fc91d86bd01460ecc148954a8767001c1d5814d227e1af405184a905a64c7491d8b9b0912515a1d5c4a901462e6c1218b9d04e2475435e951124d20eac956916509a2001c1408b432a421cf21d5c243173a0edc25480a304e24754a888aeb068e2e6c1218b9d12ea0eac4218b4287571c6c39e91bd0c8e0eaca89414d8952028c575834704862e742698fb707661a3c0a6954a89a7134425492ad1f7d0ece575834701462e6c1218b9d1f260a045a1814d87663e9a051c243173a13740a680a30a0a2dca051c14d09ba2e64b408243173a0d6489f827109ca349405184d28a4f17841798fb48a0b1a24272d68106b244fc1388fb6829b090c5ce86851f4a11ec1218b9d0d0a1c644ba86bd258618ac143923b1f4a4b4c9f497f312ae05346bf973489bb090cb5d8b9c89a72a4c5758b99227e0aac3f388832d8a2dfa268c243076e2e72093c7390e321af4961812689270fc471742dd8e4a22a445787f90ef2445415c91ba8487090c5cd870715d61b14aec8a9284872bac1218b9905ba2d0c0a9870b16ca0fc4b3842dd84861c845758b990d72124c008424395d61ad4121870505ba1c7435e82d311ee0974549834724fe137413d89f485bb2d0c121870515d61ad4169825d15261a641a384dd11521b0c3fc82dd1345090e5bf870509a2268c361847b05ea090a268c7e1002d131e3828725114e44bc45787790d822d0c00f803100662dfc59586c32522307c5aa8b9125b24782246ca4d091a131c51c448d802e09b4135925d114e44bc4ba848d21d243e42e38b192ad21b0cb9444b78e4a229c897881f0dfe2e6caa085c7149a5634135826d098e28e487484b716fd131e9f98b7e89832e74259cb890e121c9440f8b7f0d6e1bfc25984b7af1e2e42259c4b709662e6a25bd25d115e1de447344b38a7e18d4610806d2bd609d2249cb9d0c6a124c2598b9b0e3a245c03644b397322e7489f914089272e74246d65d285912262458b8888eb3524a2744738d622b5a227c0e709e1091e3a48815243e5d14a1c85d5048e1fba225c1451339112635a8c6e887b4acc9c044039ca21ce473343fb9a2e1ce4693439f89725152193c47b064d0deeb7d95fa86a323eca2a91cc86874a9c3a39640868321bc36a433f869a452a193c6871f490c863428bc285cf5d0497842b58b823b9a145d0cd1da235146fe90c90686435a143d73d0c990a0e1ed83e884e7420c83e84af1a5509863138650845b171435d87748447381c2578c9c8433532c695421797462b542458ac683d3419c80a8edb1f0243247238d5083770a8c486419187f62a120b2c9ed227e0844a5a4159873e12220a4cbb1085d0516312812b04d609b49fa84ef006904ce2e885392c6e07342cf41318502001a093c6230c9612dc61440c380be162424040bb81520c3205ccd39054a413205bd7a91a71028e35884b11d2102861f8963880ef12e48eb40118142028c03b8011014a1ac405b86e52d4e18e205bc6b10805)))) (q (q (ReplayFast.packedGroup 6 0x24a4221953508820ca40c5814704660cf407486d9112a44bc3738755170e171c4b543658d8a0d943ab445584e60c94a8c8365919e1de49058b7a84e70c943af873f0dea26348de8455064a0d0c1b2814682630fe4098827315cd0d8e310870106c6546446588831146493429c846b28aa2a4222aca8b00de04c41f583f322364b5c5a643f5b07e4ba214fc4a3094a00cc14f43bd8ade17fa1b8d325280a4cc49fe4325864a0d963af873f0de646f41b88742864b0c944c68147170617041b28b9f14a22ddc295856f0d660d9e643975286cb26345c18147064a17343af873f0e061bc435b9139147a2a5c443800f15de46847f98b58864b26345c642b3846e1d7c30c427387c6090e67e92a90881083e1398324841b1c0454a41b5a362483c104856d03ba156404c951a836714fca1d8d690b6d06361a68a58824f1ddc65282a7054a38da08cc5331545045e06897c0813b2a2c1a38b04813732c46984065acf629f2007c5c30b9a1c3c2f68601024e1acc0c686c50d921b2c04d8a2913aa48e443e88b9117627048d8856f07ea0fbc429923d0f8e213c10793a700ca045c295800f03160ef40da8925041a35dc29b853b09c613a42dc88470f3e27144fe93f91335003e2e685c3024e1acc387818d0d921b2c04d8a29247227048d883f51176213c10793a70d8a15bc3e3887d10a615b40078501038611ac9bf812f300e15ac29b8554801f17342e181270d6617b4387818d0d921b2c04d8a29247227048d883f5117248f445d884f041e4e9c362856f0f8e019408b887d10a60fbc3ba81b10776027404f87d90c1e003c08c81b3041a156c12193c719ba453479942439db24534662420d8ad6115437741b38b9a28a42b786cb0d8a1c3c37683650ad64dfc3b68994823314f41b38118822f06c41dd81b3013e06d479c93c71dc6003e3ce87710fea003c08b82b3078d06ce2808e110bca396c6ac406583620eec9f78be500ca17a428d851f036606d4280846b0bca4dfc7b88e5b1a9506ce0d9820d278e3cd490d8f30841b3b7c90d8ed6836715843b88f31021e069a032c201040a06cc73e8065300e1dc40e1800f022e027c65041b3836206cc0da89251c42121c6c6409b824e1acc0c686cb0d9217b412185e127de165c04d820f041a14c40e285e918fa080410283f318ba249462d45318a36147c6418c7f011e01a456c409b8bda090c2f08597024e4fbc37086b3031a1b2c36486c50e1e17342e185fb18c621d443b887325f61f0c4258855225e146c28f93a70eb247846418c7f07ea01a422884e9108a211c91492150f3e123c04d856f240a15a2121c1270d66063436586c90d8a17b42e685c3191214ac254824318ca17ec60088750a2614444308c81190a5f0c22892c92ff9090e2f6852b0952083c10682430a2614446408c8508a2023c91542438a5612a429894d3020a03fc6398c4718a6018c82c8783284d06362e6870f2341049e0c68243024d06362ed85c30b9a06342eb85fd0c0e478446591b52c8e30d2303d64727f22f2a2fec18d0bae176c1dd85cd0e1e17f43ac8817174e2f8c60345fd8b86232c46991b5105247f4602418d836206345b685db0b8617342b785ff0bee0fcc43a8861236a5f0c5e484d71855049e2ed85c3036217f40c6812717f215bc64d83fc824f063438c86850ebe244447581270e7517f652885db8bb617f42ed860113ca170c0d883bb0b9a063460d856f0bfe17dc1f98875179a218438e97c3157e30ba2edc6010b86173461b95790e021c4c8da89c113aa2e8c43a8bcd185e18dc2ed8c1a8c03170c2e6919a8bfb175c2e197ad0bfa5f0c431881f103a0c9c5d145fd8b9a466c61745d78b865a2c38988cb119a218440f97c3103a175c61797ad186d175e2e187132d16234443d85cd0bae170c5288c05042217ea2ebd68b119e1de43628a51159a5a843038aec831b2db42fe85c3031a0eec2e6870f10120d0c2b785ff13c22e8c2fb83f310ea2f2c8da871b157e30d20c6c5fd0bda58240c685d68bfb29941a18a5a831b17340c697c32952218436288751832176e2b785f68baf30b460983438ade0d0a2eac62500d64be4c1f8bbe8b5b1c648e241c1869a241204dc09b041e07022d2d7731ef1167e1f9966e8af3111c5ee8b6e86871c3c2e683428acf17448b04533953a0844508444ba6fa112a157c1e5055d02ee1f380ba8a0b1c2caec44f990023522272d257292d137623d943289af4ea477f446987ce11a2269c3e120a512ce2e284b285df12c417744d18c5e30521e7c1ff079d131e04491f6898753944fd44c182fa3a6225bc6b3137912ce35d95d089271ad4a05448d8b823dca244c6311f75119e315869487574cfc34043818eba0dfa0cfc19f24e10dfea348593225a5f2430c923109aa45cc9e2801b28c10dc611b91ef21e2347c8b99230828b0da40a2866a866320346dd4243842224020d5c70505b9051e0a38055173a05340a98b990c4a2d0c05189750d3222a440681ab133a04ac9928145098e13c20d5cb5500aa054c5cc8923168505365ce8055014605345cd848d09822e620a6c0550146195438384b3096e2e620a3c0550c0e028a050c6b30ef2213443889eb08de187c27c4055829a2d0c388805516aa353479e8b6504862e6c05182cd12e2051c88e82ad1e521b0c05096f311220dfa0a6c0551e7a) (q (ReplayFast.packedGroup 6 0x2604bdd911b03961ae40d781828397065c000808b01121a1c6d440bd8d4202f20c1c2f7048d02f60cb80c3177a0004044915d09e2523401881cb035e5cec12380b505ee0dc40c180bd1391060e99e818310e617da17bc0b501121d4c70485651b21091e0448dfb1be636242b289ef0b9627a20e5c1970186000404580891b5236b43a98d9f070e36720cbcbbd0bc1030e061808f0112000404682c31ba9030e1618bbd00023d8c0ca81cb01860f3c5d481968397022404683b51b9d065ea4693050e365b32061c3f7004e282c34e88b6817b0fbc5aa40b593860fbc4d84001859a02d405e80bf0182022c047808d018600040cb89c913b627dc5aa86b30b7a50e412388130dc2500a0cbc08b011e0224046845880030004045808d29420b0c0a4d0391e25030e00080c307ce022c0468f1305ee1d4479087351e75030e81c87a92e850006a21874b018600040cb819b014e02a423386a50d560b0489190e88003030c0e481cb059a06c4045808f011202340a481af000211660c188491aee26fc4d789d7235650e20c1c08b011a48f40c189c7287226ca0c1c85f0116023c2d14001816a000405e80bf0182022c04789c913b627dc5aa86b30b7a091c6308c591b5e315a0a4c0c328861d2c054819908ce04aa061c149288628040e481cb0152030c2d790e923061c6c397872d28f2060a061d44302920bc44d681cb01521554178874b010e030c4c087190c564494a5c9126818719544a2957f0aa611640614149a88628043a581cb0152021c045808d0d8e052429d89c913b611cc5018b550e0250e440a87490b7a11a42a989f70aae162475390e88293029c0548983032a0664161899f029215542338ff08a77021ca218a0120721d2c0e481cb0152164429d90390e9612242778459035e54cc39a93828b23021ca2186c720721d2c0e481cb014e02a41f38d690b2200cc018863109de117c8e781af0d9a1a8436e9191273a1a3c6ef86ba8dbb553c399974c8d9b4a0ca424591810e510c50090390e9602a429dc6cd290a14ec87492b309e114ee053853b2626065c276859122bd1b360e480a907ce0b0417582bd0d4600d4ac7913702521bf4395871b0e321cbc396911b19924a84b2b46c7815226b4169923b058211643998f788d7754c45454681afaa1a0235ccdcb1c3a195c702468187da1a02266c4cd06b91a564c0808b011202346cc8da322861a846cb8dad0cae368425f8daa8d0f367c3a98dac8d03022c044808d12b20b7c499958707c2254c331c4930fee48f4a1c46378d76181c3fe889f223d181e044808d0925179649b87112e2511b64d589892cfe24521f6c98504ff163407442318b86170447742138cd25c5a0f0c1e103ce3c92032c6350e42054c3f28607042601941f38d9508d2584cbf18ea70cc63f6c1f686350c0e054c03287e507ce365423496131d4e5f8c33182130d6e11ac23686bf2c9a2d5439288a91166220c40688290c7609741188c111e162f5a118c2130c6a181c390815300ca1f941f38d9508d2584c75397e30cc63f6cb2687251152220c4f5861f04fe238a032c2130d6e17940a98231161a2bf43858725115e1de436d834d00c908c610985e50c0e18d41188cc301bd08c62e387e50c6a0fb458b823087db170464742138bca054c3f28607036218dc58a8af916421c2c39288a9114e2034402821307da171ca088b1f0b922c721f6c7e50bca054c0d886370c0e2c5457c8b210e161c94454880d114e201410983e10c6a0fb42dd8b1f0a7e2f7c0ce96131cc612021f6c5e50c6e181c58a8af916421c2c40442138aea1c2c5838b030e4e5e9490e94d107da4c7c0f08213022a1fcc3de9397242e4672331c64d1ad241741fb464d85861afc4bf94a11eb21aa2234c6f70a8614fc2a08555080a11a401a46378fca054c317c7210765181e3f2860702a6188631a860f8e420042303c3e71b2a10aa2ffd3130bfb0f9c185945921d117ee35f80108bcb179403682cd0c6a09c22f2c5e50e0a1ae4a3d942a8bcb1c1439288af0bb71de4890425187c214fc5ef819d04a2398c7ad45d78cae3e622b5c095012e036406d89d88ad3155413a4563a51a0c222add29906211556019853b8d7e18cc29d453d812a110a29dc2c1088514ce01a8f5b1df914c607980f71a4d13a6af4827488ab153c65944438d4e4f0435541bb837602da220c05f00a2136a1e0c62119bd014e2ac805324910ede1249322870b356480d82a520dd0dc66c785611c090d962f98fd684e709cc9ab436389724d5a1a1c53f257d0c9614e80e71efd0acebe292a9061109ce28f93610d1245fa121d6d716b1050e1f9806e8027004c5c541319966475c6b040e9876e0c943af8743237a03a459f86c502622d143458b3b150a0d0c0a381432a82233c3bc96a12db62b7a0a1d1bd04e62cfa098d1bd01d22a1407491bd064a2cfc1398ac281d31d7c3a180e90d160c9439f87030de21bd44c691bd0d8a04c4139954111962334467880d100e22343bc836304860d9454a82b305023c5c32e86eb06e21afc5ab83f307820e1415681430ac21aac35392370ac50d96192827322c10d8eaa088cf0ef21b141ee83e305662b0c1b18a8685672a54b508aec84e7171c2e682b3028d04c65478131171503a6192875f0e7e1c0c37a86c504e625a422a8b5107ba0d941f592d707aa) (ReplayFast.packedGroup 6 0x11e044808b114e44bc16180470002259c384808f07d60fc48c3894c81172034023808b011a50e44a940898ff2011c044808d092624ca05ac44b0cd5011e000804701471c943828000811f1d5ca5f86c31e522602043c2c30ba9011e4ac88a90ff202240468909010e011c49940879152212c04780892db6051c6bb8960808f1ad41a382e0800302d400089330c6e2582005d12d014500060058147010e25b400080b50b7e26141f6808b011a030c4348867102a2344a1c80bf07be02f42e896bd225a4e2402340c38116023c2d38966817f5f344c240bd87be26c2000c001001623f4043800111f202fc43380bc817f022c04785a711e902f64c286bf0eba204ca0480bc8017021c4c2800107da022c047808d0bda02fc47688f90292168c2e5800b10d2239440a80bd06d20b7c16193fd174a030a05fc0870116023c05f93f70f82217c2d1896c817f021c1f6808b011e271c2d18865109a02fa043c0b501160234043818327ee1f0491e94390f8a21343e485c3011e02246bb8197135e112c4ef41978e0252420c1c0870002023c0448183089608c447788ff0e021adc1d68d76830700040c18086829300043a683df016a05240c1c8e9017a23d440a9486829326141f6808b011a4fdc3e0912f247a50e44d892552c2e103c023408787da256435f89850002021c1ef844b2b0e276c50186b711fa1714380808b011e02243d08749109a1f2427f95150385021e04389528183171493e408781160234a1c8811109a0004470808712c102f600083ed01160234474943911d902d61f68958810f023c04485c5283100262c1901e800326141f68681028e2564004800112da2534005c3f10116023c2d1925b2f0d0006000800b05920da438d8087016a3df40188f7a816b02d402c962a816b000405a800b058e0f84047808903ba076c1da8deb1f0a37b205ac00100160b241b4871b010e2c3c0a091948017000400483b506d21c6c047808d2056512c3d7902c80130004043825080032564000800912a60ed4045808f011a3c7c815959107de41fa000c0090002023c044808d081a002c05a893b13120fc481a8df5069241441949292816b0004005808b011a50e440a88d3016a268440b8996816b022c0469439102a234c40887fb0c0e251cb0b89408017022c4d589c9131e494440a88d323da270a004c08b0012171c00580b51356263c928927723c102d600080090b8e002c05a80bd08d902d6045808d0bca24ea005c0090b8e00044ac80b5011602340058b552872203461e89268017000400591430012146c0a4882111960304b9c88171241030648a80c12cd50526044808d0ff2124a060c3eb10325f9a005c95900122804045808d00160304206898907e23c42060c08b011a0ed4787400b8b8e022c046971307de1c34388870f1e2210341038411066e3c3c782838f25ba39d2004c08d0016002406089ab018610344c483f1206d030e1da903081830024046808b01821c3cb8989588183270c0008009016a02f61f780bc816b022c046893f12765c4c38789408013000400489470b9a2502004c00916aa17344d840098002002405a808b011a0f14408884d017a02fe9d389be817b022c04683c510221fec0448492816b000405a85cd0011011e4c783ef1311002e00580010d42450c3518047017a02fc06180c113025eec88940c3abf22604a269112817f073c34d87510e661cd406140bd808e02f40448e10817b011c35186a12072022400091431c3614ac04480c1097e1ae44c040478002002c05e80470f5202fa060c71929b502fe28886a30d42450c68580bf0e3219ec344959d140d02fe3628980808f011c05e800b2b2202243a98df6808f1a6c000800b039e072481c8751001202fc06080c30e6a011a061cd552e5d03063998f88817f1a848a185f3017e1ccc39b872d0b2a0e6c8c092cd130102fe8838735214d02f600580890002002435080bd18aa02fc6db85f10b9a250444d89c2817f02f405f933b1f0902fe35080891c2902f600080090d361a840e781c920721d447c585f322121ccc887400b811602240058da920723ce2005c00b017a40e404580891b5502f60458089017e40e46c980c11b4e17cc05e40c18116022439c8d9c817f000428890392abe1a2434a400b80161a6c000808b0112369405e8f3b017e3bdc07d81d103a653843998558817f022c2f98f370e723c8205ec0010011002e045808d02923d8a004c08b011202344e48b550cc6251a000c183000202f46d18089011e02346ea80c3001237d41828d648013023c05e80890002002470681970ea6382a004c0010112023c05e80c31b464bd46fa8183177a06bc6c581971c1602d42b28e0100120224047808d118e3752004c089011e002c00480bf0182195433b8dc706f24e8c1474183977a030c00080bd032e022404780e71b4606bc6c58e0b2b1e37d40c1852106e238020c1c08f0112382c3a98e0c817b065c0618bbd0002022405e80e701ca147428c84110306072c0d794931a161a8c37e871b0e32091c4c0911b05ee1ae205ec19701862ef400080bd03063d8c044808d25ea374404680891ec606bc6c28dd922ba4a941b8c5650169060e0008f6301860f9c0c192872545060e0448001011a376c0cb8dd90ea6374205ec19701862ef400080890d4202f438d8719081a))) (q (ReplayFast.packedGroup 6 0xd046068be1225a164c5db86b118120c8455b814318150d061a08411083f1acc617434186821ac45c943418d662a441b88593064244b41a68341178d10463828725103e28dc37f839516f90dc60a38371146e2d4c0078b8686e30dc41168b6307832a4417996f286e32d0451b8371045a0da40a38ae916c6582405a82c30d7e2e4c20f819686e308b40a38b6304220dc47a7422d878209fc5cb925d103e35c451b8ae9045a2df21e0c6bf078227e40a343c184fe2e5c1e08a36880f1ad43598b1e878318045c3434197da3344616418d86ea1f945b383f106ea1f9438586ff0e4a22cc40f882908360d040c68a1e86830fc41ca88ab15990c66be28f1883e7041424a41dd83e6142c746883d03b906fe079955281bf0af4ba092a281530b4c35e937d04c211fc2a48b18813b57c4adb81be8017027406f912d16de051c04e80df0b9a02a45ae800b16ee0ed426b8a8b0bc20d3482493532151027606f827f16ba2cec04e8a8b07e209ee1a696ab1155027659d809d182e1c441f880df0e321a14545834d2c721b0c18c409d96ee002e0058655013a2a2c13d88f0810f0f7c043409d8016037c04e959e8017002c32a80df0682105c1e083490e1a1b145458359258e101cb508c6b18ea52ec44a873918da44bc638845b0ea9101e972835918ed0f061e083411516037c36284170caa02741a6953d06b20fac1f883ef15ee2c0438d83b526024134a73833925f10f060058b7515160f0457143838d8a5a0a1a0cb5d015309fc06f400b81be09fc0548b3b00162b8c545827b96ba54f41f5918729d502a654580a916ea1d1c3628341123502a613d800b01be2b8c5a680a913a2462213dc143151502a604e80df07be561cb10889d14a5011e054865a8017002c36280470e1a037c59d8b4d04f62d745b783832d1625cc0a34383919e1de4b508a8a84f70d24bc0400b813a037cb108b5d008e1b1416680df16762a2cb508895126244bcaa085f1001502a613d8bfc808f2a2c38682810d8a5a8444c8895100e22348978f170cba55043758047070502760548b5d013a0d34545409d8d7e2db404e86af01be1af46468a5d001502760548b5d013a1d2c59d86bf0d7a2b8c6468b6d0692551ca57953f16e217142e3895d1461027635f8ae30d7a101c5458b75015202741318b4d2e7220841728b6c880f2d74054c6bf15161abc57186bd068e32345b680df01d229742c28146814f029c054918706d2101ca1893250332254206fcb7908222dd492e88a9236a46245bc84111ea62de4208925d116620a45ba88a9236a037c22c8b5d29d644ccac5964f2482106c36185c715c6082419e93130bfa2dc222ccb7924ba207c37f845881bf10442338b7901be0da42c38011058650c41ef97ff0bc646fca2a8a5f2bf5119e20889f10021109e1f0842688232de4208925d115e1de445487f9002e097454582b9ad420ae4487441196f21044571813316f21bfc92e881f08ce11b45ae83e3114e44bc35e8b7716de5a2c8ab814688db105c5bc925d116620a4a7588ab151510465458b7916761a6420888a7225e22a4406881f16f21bfc5718467169a20fc2cf4467804e1166518839516d9104628286990d8622a44d187f9055a419448743a98d660ea216fc6bd0c4a1c84ac6869105bd103e1b78e8a87f71acc8d843ed8cae42621e7c51710350f1687991be875b45dc935439b886a2e3464f90da871f07945444387a9ce49e21b8c5db10490d5e1f08c788633188c50e867a855f43642f98f7683cb533459c40cb83ca0c6415787d10195098623c826086534ea455542f7a2ca5f8432942e18a824c3216fc287252904ce193813283575984b2841338266005c12e82df03562d845ae85731af62a2216fc2df0266284c5708ae715c615ccb4b8a6e85bf4df416f8623002e4d6c135931485b70b840a3413385be5b6c00b871d24ba229c89788a910c2207c37f82f70eea1ad4573813305b50bde00b82f705be237c51342f78e3a409216fc0170e3a4974458887b028e0bd416f90252cc20b86b2e85f685bf051c17a801724ba22c443d826b05be59442fb89632bde4cdca1b961285bf188c9ad81470b8e598429f949d14d10b6e8128ae883832d3c54381c116950ace37f887c851f4974459882915220d3493d918716a509462e88a78848f09b400b400180021d9a118c001235101d60008074842b000490442078002184a00ac001002907ae000876883bb00043cf40cb8002032a0edc0011081074e000876a839f42343238fbe839753f414c41c3a4ae0aca0d7d33727c2154a0c1cf19174505e65d481c482d3172c2e88bce82932ffc833411b8d665d82061d69514f62c2a05fc3fb1a45022e35a8211011502f616882db1f41028e0718156809f013c08290aa809f00048c88df1010a4b8cbe0804f1f8a424c72a80bf216a028c84f850b017a1e3c3e780c3216205a40bc8ec71d1e3db40f581110aca03bc46c93bb042a484c82582cd082e0c4c1ab40c3889a12ac23887df1d8e05847b640a3810a007c051918e817f5f04042804f215658fc4e690b0817b48a490a8e8d216205a408d8ec68147144c855409f8ab64db204ac333012a26ec3e9408f8e365a1a046c6b305a611ac4ca81cd29e9022e97396b281132e1451f809f15e1011e2b28b6e8003000402388a90145011e02380a30001) (q (ReplayFast.packedGroup 6 0x175417884911465048e005822f05c60b14010852b0446191c23c8649063242ac091870303d21c94659867d115e05ec0b586c30ef2108c7c490d31ab61b6480e8e471dc9048e32384790c8258c205ad37d0c8e11e4320864907ba3d6c05a92952332110c4d192d7025a165c3a884230246050a111c0210a5608bc17182c50e42191c1dc90aa83d3463c3398519269d008611782e3058a191c23c86410c920d6c390858700420b6c55783b9231e08cc85840218b0e08bc17182c50c8e11e4324835b056a002c20b957b0ec208dc87891ef0fc6456cae6861d1bba0b6429793150216478c124843f048a05748c7899303d2088c257802119c90b161ad82e3045e002c16285870aa2515437986f70df6150455a864505b74df4221824b26290b1629582c5045e1c8417986270e0a1c94458887b06520f8cbeb86910d82150401680330a56002c2ab81af0ea215b40ba94ab230212741b882da86530bcc8ea82e285e71c8429582e305e6002c29f945528760ca48c18175049a1c7ca55866121550bce117852b05e6002a1adc2e3045e002c23f95eb00b6311429582f38bc20bcc7d282f72c3d0b16117872100160ee41ad8fa4856b0b8c117872100164df431286bd29be04f4295974b058a3e941d5943b05ee110c94b929527ba0ad2162c22f05c6537c23f82c50c8e14ac9be813d2e963de472480350d7a18949f490ab07ce05ec0b58d7d2a3e2f6c1788442858b08bc171864708fe04f4ba594df0a561af4312937d0e4200bc125824d04d6092496989a3088654ecad1851d237e42ac1dc843b02fa108c0b59147197e434c0d887210e3e0b147c18f8903d24cd4298910b0a16032c838435ba9560bdeae5954c85c7005c11742b580a20ee4a554233845e002c2b681a11a6d08be01280650fca04f4115c587140a4a2c115927129ca53c44f892ab0dee35a402c971d03ae1aac34f861705923d5a012c02516ce00943078025001608bc0c68bd1031a292437f85732b2a207c1ca8bc8845f2d143828725114e22cc897882907e208bc104841b067a2e2c8db91330b8e174436185ff018506e62c3876111ae3112012c153001606e40a3819f004a15cc5c541b982a6002c92e8977082e15d401281b1056a2e02012c153152a1c8434981b90466051c3b08d7b004a2bb2119c5ed0a56441a0dcc153168a1c2c51d800b0b0e2e2c0a385cd0a6906862b6801725c6035406486250d7a3e940278171237e562479f417f8772013a088c16702e205dc7388f8f1dd6386402081b901de078c08892e0828748dc171412da4764df437986fb0a8e16bc5fd92d28247030c19382f726fa189435e82872eba43e41ad803102464d5c3ff85b082470bdc9be86250d7a0a1cbae90f924763e941ad803116320c6433e8db50d9e0f040919435001617a45f28205025a4b8c22a41238d7a4df4312828705ee5d7487c814308960d6c0188b19063219f436885b31a22068409192532ae20f143b1823302fd0f169be943487831d3429583c10c1a34442a9435b92be1d341e090aa85ef1d3491d86250d7a0a1c9be977314d24fa417b8035252a505c16295970ec2114a17bd23b0d7a2ecc3129773050e29a418c95f90da213b49f4853f02863e948c0944f06b60ffca3c9253078a153c203817f24be1d8a0bfc43f05ee05fa203c61128da4abc9ee8762878b46fc9dc800b078a1d8421f852b05ee32ca1e2c763278a185a1adc00b0e9a503c1e083c506b6013c659435b8c064c6497e876306b610fa1e2ce5f0ec210521e0d15927dd0c6635e84f906310dc62d88603077d050e528874d0d7a561c0a1858d22f1050e0058fa524761af4312931d0a56050c971858d1965050e31286bd2476034c06a92f911aa092c277937d0b1a0f12061c0c302862d8a061c27f01850536a55800a82870dc41e08b87029a002c061814317261c6434291a3028e1784179856f22210dc65ca837116820fc4a9e8a9087831634061437181862a441a683b5029a44b45be965d0a5631ecb73414d828605345c942f58d161af432542e58b1e51fa0a1ca910d620bd4b5b8895225e050c0a3917b170d050e061814316fa5f543588a9105ea5adc44b834d15d247e417242f585ea2d04061912d0d8a2e543618a91069a1ac431a84170db6227c414927b16a610bc1ac827123f2149a17ac3c10186050c147d6af0df616343ae94e504563a949e6861d0bd506ae1a69044829b2944061ca91029a030c5a0834d12de2e5a061c0c3035605360a68b6283572a441a68b9724ba22cc414841b07d60a3a061c14d01862e5c92e88af0ef2101c36d4009a5e600220a6c14d172e0bd431a8ce0829b2e5c17a815324ba22c443d96db029a2e1c2b881ab16f90bd65cb8b9305ea4974457877911521fe400b825d15220ae457443418c4a1af422194b3089e13da17acb970286237c92e88b110f622bc3bc86c1028e2df449a86b32c6611ac5ca88f705ea0b6e17982da845b0ee495b41838d861b140c14143845a10441b88b970eba44b42c98b4115220d340a18b9306421c545ca4143845a2a441a6837108222e5c8968b4102861c0451395e6845b08b45b1414382860d0435886b516590d061b881430682164c896875d045a0c8406186b515f62c2c38a8b2e8683104421c414388220dc40a1875d083d050e0a186af2811050e2088371045a) (ReplayFast.packedGroup 6 0x2454c408790be44bcb1e91b680ab0f44ac840278a7e4e646e18d5d26d2066c0bf4021add6030a00bc53f0185002602a8087285e009c00480870e42005c35f91490ec614ac348802100cb0ec48554017804e015400b826b048e048a02ad25d115e1de4004806500aa482c5cf405580ca2e02013c027010e015400f826f002e2fac1a040558e42054c00b929513461b0c92e8a1329e622ba013c08700aa50bc013405584de0b0c35f80870362002402a87210d1a15ac0d0925d115e1fa405381ad024202ec2b4412184ba0b0c166833d06a60bec15482ab15ba10a48e89032814f1c8400480650d1a1afc053808707c2070c02a83b9173e24e43628bbb217256cc45040a7810e0f8400481071dea04cc053812082671c8408385fa804f021c1f08009004e08bc0838ef502661afc053c9830586029c98295b32566325a099c027045e0486083860e804f021c1f080090e421af4312802702fa0b7c34892f913460a1c19d8fc6819703dc065409fa322459404f408780ca021c51d925d103e1bfc1ca8b80810f021c09086bf07c6455caf781470012517c92e88b110f6229c8978133264e2dea099c5cd2d1615c4b288b82810f4974453912f1152048435f8009010e04cc35982b31772171451796d9145904ce5c18b4f2db22d7a090c44504ba09bc02a925d115e1de445487f914260ae45f74025868e0d3458840098512002421786d1024218ac1ef82c3004a4c5c0328133250259dc02a837d080a06840d1818d1792526499341a3acee18ac1be840503420b0c217932507be1afc0369305268a396c02b824d1f8e09b421186652e1501b61ef83551f7a10040d183d6804b01b41714009826600241f186bf22ae009435f83e322ae0b74173c5cd028d0b760328b8a804b0194099812125020094ac58725116221ec16e83f3179210945e842dd80ca2fc42128bf4804b0484099806517aa562a004c13300ca048437f8aff05ba030c0048a63031a2f245e886b32b59002616e813300ca04842aa82eb15fe0b9c31780650aaa59dc35f80250c561a948ae86830de60022175c62b2f8a0a5c368806a85bb04cc090806515fe0b74173c6c322650b7602a813305ba1c0c39288b310520b9a16ec62b024201acbe2813300ca009433d8683210e0e7a090c13304de04cc16e812106d21afc92e88b3105201544fc82e780ca2d9ca6b8b5685bb04cc92e88a91d3604841b586fb026601943908a6d05e20ecc144c13304dd0486099812104df1c840a9cce1002104860a996770c561c7437e8543273215040908555006a111483c805b1889054e099815284db0f7c09582c319dd054e315871d24ba22a40329399294e3a6a099c13302a505f68ea801682a70c9c010411b8862002a02aca8d00aa046c547405580aa497440f86ff072a2a3202aca0f00ca2a540a3819f24ba207c37f805501864b2c546405582a60f9c0a386c11c62015409984dd002e09ac13680dd0d821c8434890e90c0616920a9c055026656e400b817d152e054c544417da4ba22bc3bc881f0dfe09bc0ce817c84df0f843ca919882fb030cbc78a7715660e0c567405580aa05f40a3405580aa56e454693f3141d015602a814700ca237ca4f802482fb019454a890b05110156137817d00ca24ac02a828989ba0082137ca8902fa0a24538870504dd0a263858a6f04df005c12e82dc82fb019454a4153a4ba229c89788af0ef25b6436291bb14e5019637f828924ba207c032853f02f9048629f85410dee1afc29e846880cb09bc31a8121045e054c03287e525e625542c183e7056a11ac80f8705058218cc7e082e38d7e0c24173830e82fb17e4061412185c6111413783e724ba22a444182890c6a1afca8781210aae154c23595bf0c0a187c18c82f32bea05f40bd8d7d1d4e5f8c6b48b13006a1aac352845705d60e246869763152d0bce1718121088a0c642a9826f07ce1afca2182f30e421d8c21690aa863318d439094470d250486171812085e701b4171c2890d6e4974454888304ba18ec235846f00162554910814685130a2413782e302a61ac435f856b08d20bcc610806d04ba45045c142f385c609bc14486bf0ad611a431a82f189d201b2171c28924ba22a413796db2bde46d2144c6b105c6111412e828905e214fc51342f18d620b8c222825d24ba22a4441863b08d60a242a885872bdd0b8e171826f0d7e15ac2348a0485c718bc13742dba876030a16ccde30df90b162359544856b389caa4426f8c6a338431042458b62030a119c5c70b3608aea0780c2844704f431a8a55045507a602f934c836714e48bd94a91196062c43089a5294105fe2c1853f06be05fa0d0c19d0586260c6878ecb09d610020bfc1b303a905ce005875d0b26358cade93510c9e0d420b5ca892d5229ba0a1c8fb09b6002a096cb8d144a57cc5934111881a0e6c2238bab15ea1724889404f9e963bbc2ce8f4680430b8c0108051022209bc117937d1c92492c0288e49009e191c0d781730aad0446171824b045e18a401986bd1346110c01082e300a208bc042810523220934390853f025a06840bf90ab082e05f4088412d8cbe1a42091cbe9016b00cc0169314804308bc171835b058a00842958223016a1c8432386410c9211ac15a800b02464c7492e90ab1966153c2a4817b0e3e1bf48c1814706e65fcc49a812907c6))))) (q (q (q (ReplayFast.packedGroup 6 0xf843a487fd02fe52bc88a83eb28e20cca111d74b044659cc0cc862505e9088e00d847f0e461564328861128b1087e20283e1004e088c083821e8453025c1af421f845204f49ee81d71aaa087ca3c858b03010cce0a983f102fd0b1e1638618861751cc88a42f5806a0b247ce86ab05d7147407042238012009c11142c78c3a4eaa110c0270241087e349852b05be09c47ec419d86920f641ea82ad07d658a2010c19d004106a601383e10352035411489b8835315ac10f81a9235900860108097019a035c06c80db1af20d8ca2485e680430f843a88021058e103c18582eb0df60bd41ea83d9006a0ccc11042eb87c20c2c20780c30c161e642698034858f0cfc175402187c21d4410f802106a60d8c1af85232b89087e1f082c707b20f5c37c927280430c2c1f0840f043e1e647098f5b006a0f640108be51581087e3b181a9843e06a2185c30b06a20d7a202c027002110061a2818b033a16ec94485c910ce218445d8875027a566c65a83710bed0ff61fe90a286c706741b141cd9842292a0d9c1b3122647bc0d996db0c4a1af446a91d5076607321ffc51b0ef50fe607280d501b635d21a1c0a707f204820d9c0090566067c1678701036503c60788e4a837343c409791ef24be06e41a143fda15216747904129848a0d7c09497e887c709fc8e043dd94ea06021e8c2252f150f2616787010f4221340d18121096602ea1e2c02705bd0f061b883fc877b11ec29543b9802e154a0fdc1fb27610ece28880e0875714549d843a58b7616f40c64369802e0912045c02702420b3ca57802702420d241a28089059e022c98582ad07d60e9410483ef07e205f40a9836907a61d34bc543a5804e048416783452d69022e0a380bb004e022c090407d895201f203cc4a900f101fe254807e84db12a4136426b895209aa126c4a904990e7e254848e801712140054395895a002a1c5c4af00150e26258800a870712ac00543738916002a1b8c56f00150dae2cb91ce818716cc06143638b6a030a1afc5b701850d6e2dc80c286a713b4061435189de030a19fc5dd01850cde2d580c2833b0674061430b8a8a030a17ac5470185077603481dc834318940d0428f929e0a3a06fc6bf01bd05660ac8cfc83e713540f942e18c4a0bd205ac01f01690b5623c82e0850b115c1b1427b8b7647620d6c5ef2911068635e942483071ac47484159866e05620a2d37d050902864a784c280db08441fd4027814201b405d86bf028a566c1a2827b035a009c0be80a7067e05fc1f19157061502861a281452b3609ec0d9406d8d7e0d140a2959b04f61e8400481a300da0284005406d834606b413781a102fa1afc0a2959b068a09ec45c923d00da1b0c362818305c60ab431593d71a2a13bc0a98d8714d101b603681ac84f70b3c0d6834504de1afc0d0817d034617040a389f902fe0fbc13d80a6835b030c1a0835101860514acd83451172217c35f81ad0d8a0b8c1a993d6835b1afc0d6814705aa27e40bf42d5868a0514acd887d112e0b521a8c6c301860514acd834503861c3c2e89679068316f40d141ad81860514acd83450b76172c43e88b91196217caa082e3035a1afc9eb84e32232070a036c145001201b45da800a8367317c171402783460514acd8009068a09bc624806d001614fc0e1870f0efa051c2c189551a3e11dc8278f5b07d6474c167819f004e109a0a2c1b30d820d1413782c3133a112c0c181450186054c38891a1066317440e141b3836605f40d183450a7e0cc40a385c106a20f8c1a081c30b9a0d541f981530b8257d41d8813d0a5631ec0da4355877a50bc00543418662051c1a0817c86a3051c0be817f29f602ec108835086631b044fc81c30e1e05f40bf83ef04de0d14312935b262a4c4c36188c4836705f406181b3028e55ec0d185bd068a05fc1f781c30e1e17449ec96f10eb202ec37188cb066226b21a9c4e32b5e070a185c30b028d0d4648081c2868b1acc0d141ad8d8606b21a0c30b017507364cc80c28367073405d81b302fa0c2e00781c2839b18942dd859704de155423481c3061615b41fe81cd283d0c2e522855083670b3c16186bf030606cc0e142d5ad6e029a0d6d17b038501b63598bf70dca46842e38b2b112a44bc44b884b08de0a4c171893d04ba187c16a863504de0d040bf83e300da05f42cf81530e3a06b41a2809909f614042cc82cf0616030a0d6c6bf09520d5434992c30a5e10ec855406d87c61afc161899f264a06b40368a2b26650d061f583ef2b0605f48c3815285ab1ac45fb86e5118908b6155822c85a3022462842cf868202ea05ec2d1017a374c1678de0817b02f416a43418b8a068a194d0d70ac23b4218ccb6107e22a82187c3c91db6157c87e430988de002a179c6f714c104c6098800a85a33e846de82d11f590bc62e089c0804f1c747ae802685d75044061400980122e820c1c009030502260048088842f002410b42e380122e8a16fc00907150b7600483a48573002459242b3801255e2155c00915050aa6004950085130024b07428780122792137c009130d09b6004857684d700242be424d80121602123c0090af508be0048c40838700245c741b180122f320d1c0091709066e0048c26831b0024619417f80122daa0bec00916b5054e0048b48826700245f9412380122ca2090c00915e102ee0048a3e814f) (q (ReplayFast.packedGroup 6 0xa1c1688bd30115028601082cf0386051c05d85cd042253dcb45402180220084489923b0d22004404680170042028416983bd0c4a1af44bc826100120a1c11640a1811a005c50240218022023409e82db0c920084323847b00120aac1ac80a10a5641c2053c0930451023615c80a7011a048405380090022070c2e88349033202244b2943f1896314c16891f50ce9029e090817d0386174455c4099802e5032032d18106d100460138010806f156c02940238df6564c70183d880230044004c0370132005c01187e30d7e066435e82cf00120b7c2c3855108d606a2011c065013200dc091834502fa0484011815307e6068c05480a7059e02ec0588089068e221c00486bd287e31342118c4e813300dcb6d812103460264054c19f006d026604c8037038602a43f180bb014e221c11140a982fa054c05d83f325d5026601b87610b0e08dc4ee82c6811b06641674065adb600de0e1808d01320194144803717a6051c0a983710b7653b2046c08d02f90266046803702460c9cacd82b30151019600b80652bea0262054c1b303450266013806502460c9c15c808d006e0b3cacd81b30371019604c8027002e0ae429580b305a2019204cc08d006e009c04c80a9020e062c099819b031a06c4928927723d904ce04687470e8a00dc0d94107802e584c1f2966681532d542e081328133023401b80a9006e009c15c80172c2611ac04681b9136a02649ee40a9ab36070c0a3817d02a60fcc1aa408d804e0ae40cc812300ca566c19389650a560b42032c1a300ca04841678147011a02ea032c2cf00125e4c44b81a3024212dc0534037820e019435e812303120b3c05483a5002e308427483c5006e4bcc58c862b08ee05320c4c1a3014e00240138121096e577c44b414d86a2094a04bc58b0a8239248798a6a80cb048c0a6801700ca0da474083be80cb048c1d8814d0312005c0328097039a1a4c8554189802e308438e852b27de4cec3d48e2d04f20da4115811d012e144486e945d27723bb4a1494d31aba10fc25e82d9072e5d8a0a6c3b102460a241c6814d0a564cec3d4858b034615ac315828d0d4a2ec47c3808301fe06240e6854d2c850a3629582cb1c520ecc26c85411c59019609186232f3614ac032959904c211fc14383b102990a1e00b903b01265564115414d85120e34854406582465e6c29586230e3a01948c8916525c603249ee83b120462f946c190a9034e0a24115406582465e6c295814d0c8e01920a6c1232f36188c32583b10a56048cae5814c84df005c6b682da842f34cc8478395213506e60cd818d0362270409941b38386051c0be82f102a5068600b82208247009c137812308f606e40d986c30d7a189448989a303424d3c8ea92951e1a0b6c1d9858b088106ce0918217050e160c1e581b2850f048c1378217122606e40d086250d7a60fc9c28287252a54b499d828d028e17040d1428d814e04841a38448850f048c137891323aa189435e847b1e1a014416d82eb0f4a51942c58142842f06e413782172b8108be2a08550842f048c137863f0c8a475423d89a3269e4a54786977505b60a241c683b3221906e609183cd04dd048e137869124760b8c34891d50946048c10b81b906e6070a0dcc1b91cc2427c947817129824edc8f7421785c61a44362821722060fd487b412385c61a442958c8b21ee085c1b98123033608bc2e092c684df0b8c01383430011097607191b284471af400442218fda0d7a0dad71504f606d210fc0170c4a25e4019977306a20b5461c82f684034d141249484836f17445c641b5802e46e20d4c1a3011222220ced5fb0aa1065e0fa81bc832337b479081b71ca1022e167817f06665ae40454165a96a44fc0c88165078505066a9859d1ab104e609c8f30817b375c648838b017904a6a879185006902a61548286806f14ac3498fd880470eec00b826f068a18ac38e86fd0346009c090819d0012008c1af81290282204440a8779032e02a41f583ef02fe00dc36d402384de0eec013819d0012068c0a088150046065a0a0c0170c561c7437e8c21077609bc0a081470352002435e943712f2584c9bb8351025106a60138701091a213c00b871d0c5609bc1a281210352138c1a8899509fa2c6418492f3017506a62e080170dfa0eec122835f066a04a42e382010e9e2ebc0da4141802e18ac38e86fd06c20d14011824506be171c0c581c3078e1c3c1568e252341008e13783bb004e06740048121002e18ac38e86fd06da30841a283511632347c2c18309079205042ab80232ece05fc1f796a8832f051c2e08196833b005c610871d0c561af44bc833506a24dda054c81511a6005c05482450b8e53643ac40a9802e308440a88d310221de4426880f110a09bc1a284e306a23bb458c85832bd2070c054870f0012566c3ab83090752237431d96a90db60b5c27d4199843e1af4010408d8f420234426825d09fa5754146413987163362010c21f033a097413080270ad61894328847f00420f840cc967302720bd20ccc21f033a09742b586250ca211fc13081990041067611086b5033a51240d481470802070a0cec0210682540c10f80270ad61d8c01083e1067e0674111419983320bd20cec17f043e009c2b586e1028206745568f5a833b008411083e1033a062c185886906621682185c34910521ff4185433f8442) (ReplayFast.packedGroup 6 0x4f4b9781512e8d010e85381b5008606cc698404382a606d40e0800703863efc0218375094a128c0728ba90062055cab141c3836a129406a92e28383002413b808f053d010e8c88ded0382040c0219044838306d4a9780848373148436941b5a14e42641c58d312322429c1c58d31070642346f697c1215642349de904501a660fc34790ad039e175c00394e728c506ce1c491d7211906c60b780108347005c1a9822083373d6c15f93d48313002400b855108ee16b413997bb06d101969ac806482e73f7c67d838b1fa105162c6800881b300241b8838d0b923e341f19104813b0274004406d891a21ec2e0821100da09ec0da85c7031208aa060c0090c4a1af43ae8321269e1e943bd94651ac502d62c28008813b005cb574097ac560022043d1d7268d011e04b8a4a805b00242c2875d0c2a250c1b4400f801200b40a395ef013a05f402380870b9a0dc41e097950bee1b0c1f588790ef2003c5058a130181003e0a9800f0381021e5bd86b3010d00b60048153013a011c3ae8585028a068c01681a9307e56cca28833b0a46231c29780d92f9205cc0108d73117e1a3c32395870f4a11fc18391ff050500b60048047225a1614019802d003e02d42a092490aa257f4235819a835300240d1858503521a3c1ae95fb023506a6004815326fa1af44d1958705e650d498982c907d1068e00485850eba193c008837f02e20ee20d0c1a11a1a0aea0a2c0090b0a1d7430a8cc7028a359c1b44145801244b42c2875d0c32193c1e88aa90c2a068c2a8925f02de51a400481530eba1a3c4799219087a05143238ba9053a33b42e895071509068e00486f30a821cec1d9868f079e4d3a0d0c15316c210dc544419b82a62ccc04e817d028a066c0d08b6917062ee45cf83f10e0248e4b7885c706d106860a98b3305262d9c1f88c3a83372d141498b46828b054c5b08b3f16f62e341f886b318750276023809d0336002434287190d5e284c46d879b028a11d20cdc009008e027438c8685234603062c680c0825744ac004409d801202745998719008e1634060875d22560664bf89219098229d40cf97e300323a9c4a18f5f2ff218b414b86830a2e066c00988f3275604ac0d0419b82a600242c697f114ea10f490c8b3303362a3a0cfc0090b1a31142a8816f0022005a0cdc00902a6163426096b10e32006475381e92ff218b414b84370d062a1454486c307e223120ccc15300121c64895858d2f9205cc6b9816f02a2497a060d5ef028e14ac043837106cd021e0a98086813b00240a98b33008e44b41da858d028e14ac8538371010f2d844288a8e808f00242c48087013a00240cc817d0b1203042a884771a3e29440438b3303362e7c54a95ed12fa1b141a6953d1eba1b5c1f58897113221f444686df008d066e00481990b1203042a8846b14a22ccc3808293152e2ee4a47419982a600242c480c10aa211ac5288b5f16ce2da42e28e44818300240a9808714a2162429b86f70df6005c060819916c22a245b38b690ba22b0a0ccc17d0b7e2ccc0cc85d103361c041068b9f069a476a0cdc5d10b7e2754ad6968d228a59e41f5818b09c61b0c36286a5260e2d620cccb8b151e2e341a691b528d50306004809d8d12023a043c00902a6294404e8b6112b62d7c5b38b390b8a03045b491c72d8e1d340a385cd001e2d2c0cc85370df6005c0438ce88333002438c85890aa6154468f8477026e3c52060c00902a62d7c2e28a5116ce2d842c48567002e15442358e44813b0274060418d97b22a94362955d069a0e4a060c00914a22cfc5a28b3d0e0217140608147042217341fd40c1801229445a28b3d0d6e0024b638b47168a1c0462f409d80121624528809d028e1d7406085c70c2a5e340c6800902de44aca3486f31c5903069c4912f2de62a3410680c0831b00242c485590eba133204ec0090b122cc42e385cb04560ee40c5812f013906260978cda82ff4934533417d8e1a1c3c5c6416b807e01ea0a9c27f001105060a08cd8829b43842ce8f2e82670a7414d80e3005e055a093c007123e550c2af93ae80df2e345e7806f15a1048e2b08b8c824304840918d3d07124312091c383072a3502090d0bf1a760e2c85d41079a56420c1c5838920fa475c83d40e9a82a07ea05dcb6114361e4456940b389126012058c3591f6e09447f04013801209c407483591396342421b8a7900263ebc6dc834b19d502a6380820d086e2e2a027c271016202a402740b1801209c407483591c52050c99d83ab21ba03ac05880b31a4a3eb47d58fb50be60b72059c00904e203a41ac8a79086e02ca058cf431e823bbc7418f452a6e3d2a050c16f18460282027c04f07563d22054c0a9001209c40748359097e0eac0588a790166049c0ae843681670024074816b08322a22058c0091f5e38e46928db91f5a33ac1a5815d193102a600480e9015209c40a3800901d208441c78f9a815309c41ac8fb1141a28ba050c00901d2505460096a3028502361b88a7881170024528852a811305c40984027a1ea44141c58d588043002439d871902610046004875d2f925fc41634009804e0044004817e8023068c010808902420d24008808b0572023400b9407004202cc167800901420b144da40a198a2312c90c95c881170ae40468017004202cc05380090022028417186230d7a0c9c10f89790a56))) (q (ReplayFast.packedGroup 6 0x4a6c0a180e72d45000e7358009003e16242ac85531cce000425c8e5d076a000c2b0855d1c425fb473440038012054c00f85890aa61bcc37b86fb0ab211f43448085000600041da80911c96133c65787351cce09ac42d878514f2063c1818e3a81230244a6392a91862096a042c009010a38d400f85890ab2133c65780ed007212e472e8e670002058c03c8e210f0a158442d826a810b002400f85890ab2133c65780ed007212e472e85531cce000403c878510b6093413585f30ac239a471083b52fd9007e00480011cd61ce439a8403003e021472e838b195e53fc8c8916302ce38d400180d101aa38842b083b90aa656f43ad8543276206f47348e2b0be6082a042c01f23ae00240a98e6b003e021465780010e6a1ce43378e4307724ce49ac92b31cd2185472582a50ba2172c5684085a2c6035499c401f8012000473584031cb20e0c72e8389195e09dc721809b1c960c5c8c8800301e2019c398801f02ee02140b38e3501a638840f1809f08c2117c7328ca7015639b433381b881574fb4284878b27a2387c16682b71c75027e0048e6b080639641c48caf010a03541c1918f1cb9007e004809b1c9639ac2018e59071232bc8c880030706397413b8e43003e014471d939f1f31026e00481531cb239ac2018389195e0e0c72e88ad003e4acc8c7408d94a20022040c15302f101f60a98b6080db000415181711ab501ae0a98b372db9012600b819d077101160078a0e8087003c51e40158e9e54b2000c00902a6011402190ab0d1200047df8049002a42b4ad986bf208a0a840358006809300240a9804321561a2c0008fbf06b206aca5a4015808642ac0008fbf008a01b4361826504be098c00a80930d7e4c4c03e800700ce012404d902d0d4e020426784c5263e254484690990fe2043c22681d280fb002402190ab0d120a6cb988299011a0974b88406d80da0024856804321561a2c34486c5173d01b60048153008a010c855868b0d1200047df95b3208a0a8456480070d7e01ae1098f2300bf095414840458012010c855868b152a00240218045011a42ac3448c7b0d62017c1498c5f08d658ac50c405f82a605f44968abd15b62e3456785cd0b8221743be806d236248e436480ca808b00240218595214e42ac3458689002a51e4760805b008a44ac379806b0ac2017c84c406b82a605f45b08b8d15a60fc436293da808b00240218595214e0054a3c8ec1008a42642b08a8e808b00240218595002a51e485586890d16429c760805b008a1cfc379805f8972154202dcaa515422a9c2af85610cb1011600481530e9a1d2c853804321561a2c34480011f7e005463d804500b6558ca3b81ff2d9a5212000c00900862464000404b80f2529413540018012010c855868b06fa4a7400a804b03fa51e4558871b0b2a00048549361071a110419b9348800300240a980430b2a429c855868b06fa017c2ae909909721314253908d1a62039c28192b3007e537482280070bb2000202fcb8d00be41140a98b61069a2a3a02fc00902a6010c855868b06fa56cca7192b3215a001c25383ec8097002402190ab0d16012c92b8271002a165485383a304ea092c127805f215247fc35f877a80bf40b40038ec1059a07c42af806b0d7e4c7c00687f106764854ab1814a80970024021871b0b2a0e8c9a482750492351a00ac015215501160a994b5227e573c0d640158012054c02189191e4231ec34580451f7e00541ac94b5208a29fc358834915de45841198c5e802b00240a980450086246400a902d29ce001c02482bd009642b446386a128a20b0c52b83fd21020d6c5f392a08097002402189190d8a2a5a024c1531f7e0a8404d9055208900560a982cd008a3efc0218f21047e0054024800700ce0a8404d9045099e13147b7805f211a4264196804b089a42040e987f1056101260048153008a010c2ca90a712321afc02d874d07be1cfc379871b02b20a6c099829d210200cc76080e7088e129c9c3401580120ab41668045008624642ca8015000e012439f874b0e9a016e0a98386809300240a9804312321bcc37a871b02b2464c9509080802b00240218595008a3efc11f90a71e42019c024877f0faa015c69884cf098a017c84690990096113413480ab002a4f7c8b04057807a01f2022c00900861a2c713837d253a09c416680570a6600d411d824b049240b400380451a62016c024877f00fe488c07a8ded05f64112024d247263d01160a9800900861a2c713929d06fa015c01a8249000e019c125902d047609c429982cd0b2a429c79084cf098a423484c844d00be01140e981eb0fe220d41588e8d210242a42069765225a0972022c0091e42010c02f831d059a16548538045009237b472882fb02b605b48228ec11ed203dc2b087650326081c84090a90a1a3d54856405f822a044c760815b1ca1016e0a982cd00863c846989607208a4a0c17d92851bda4204076803905624ac403c40578012010c2ca90a71e42020402f805700b634c48468ded032239440768432811b0b94004404380121634004815300861c64527873f0e961d340d99191013e52b400481530086293c0d987190e7e1d2c3a6809f1f7e44ac8538359227e0234822409f813e09c20d9c1530012010c38c873f149e45e48538d3107120e2c84690992fc6019499c828523020ff407281bd2d5e) (q (ReplayFast.packedGroup 6 0x348415084191a0e3c1c69f414d8006153400f837100fa04f4000819d010a05bc02281712a0a04646718211146904661c582a31ea240442f9828520350246000801f000605c40ba803d0042067404280451aae0244871854d01da3f5415382a320da541480c40ed8c8e3332048c01f0002000c0b88175007a0084042846b00db00040ce8171028604f42a8808723021bec00b866f08c60e34072828d1c0615fc0a68389028100f600f8003000201740d68191000201140b8813f026e02246ad910707160e2487b90e708ae4ce4b17854d01b6039c6218dc2803f000c0008171003e000c01e806d198100f60b6801f1aae00f4001800101da046404882811ab209ac0b78ce2850305b40db81131ab50246001800102da137c2a5819d02264724048829a823303b40b68d570002341c1718ce3008a04f408c83791a7e09ac0408d5884d7157c2f98ad081db05b46ab808d03e208ec2e391f31a062e342b0826a807b007c00180ed02da0b8401e82e3040d09ae6a581b78a3e0b9201ec06d19820b8c01e8ce280db0574000403d82da355c683800104d600f4bdd82e50a3e35641b481b70abe17cc1408045179d00f6683808d0002044c0df806d0e961d3401e8cf485cb129c995822e84d7355c6a584df0ac2044c1358b8d10ae0a04906980885c705bc00042e180060b7e0b8800081db0004001817101d905360a690e481db000c00f80011ab60674089809101d9054e0a9938e81d3054c07440bb82a602ea16ec1532d0102c60a980b082cb054c0b242db82a60c6216cc15322e10b5e0a98a88856b054c15a402582a60092004c2e100110a3e14780088223054c088427d82a609f216ac97b001102fe05f8008811f023c00442d382a6295a168c15314f101560a9805482930524004427384e60022167c1530c9904660a98118858b0e0400442bf86fe002215dc15308790ae60a98578814b054c052400582a6001215bc1532d990ace92c80088563054c90342ad928600220a8c00902a60542155cbfd00110aa60a98ac8853324bc004429382a62f12148c15305f90a360a992b28513054c950428782a64a0a141ca4f001109fe75a800884f751fc004427786ee0022137c1532a9109a60a98e3084cf054c919426582a62ea2130c1531755097e0a9844684b7054cacb425382a62e9a128c1532829093e0a991688493054c483424386ba002211fc153148108f661480088477358c00442399552002211bcab1001108ce0a98afe845b054c57a422982a62bca111c1531edd08860a994b4843f054cad9420ba3460022103d7c9001107fe0a9830483fb054cac741fb82a65b420f8d6c7001107beb57800883d758ec00441e99b0200220f2d5b50011074eaa78008839f561c00441cd82a649ba0e5d3cd0011070e0a993668383054c9c841bfa38e00220ded197001106e68bc8008836b1d0c00441b38e7600220d6c735001106ae3ae8008833b1cc400441918e5e00220c7c72b0011060e38d800882f31c64004416d8b1200220acc1531805052e0a9840c8253054c11c411f82a6102a08ec15308250456342800882271a24004410f82a60d6207ec153157903de345800881e31ce400440ab8e820022039c73f0011017639b8008807b00249f2837d1c4e093c0ba84e10ea21cbc08f401f82a6002400f803d00e6000c000859509c2137c02e845701561d2c3a6872f06b2294409e81370a9a333409440ab8012054c959917e813f054c336401f807a007c8384045876a002201ec009003e000c0008045076a0024344868b00021cd4398815d02de03c47a880f3007a333404f403d82a63fbc1ac803d05fa0be43a8403d82a61bec7f7835901e64acc055803d00f21dfc923810f01ee2c2407e83f6821f0bb4174875081ef40241668fe5047e0c7a078c0090d121a2c000873100c64aa471994e7100245d467e829d1f623ac473b9073062600f40f780790efe076c9f6850f20d6119483740ed864a152c8ba40ab9f364aa47d84045803e000c022800905461a2434580010e7201cc02b809102de02ac35881830db611ac44b8143110652c431c8b470c3e1afc07683f906fa129a076c15303ca0b341518fd51e920bbc3bf9247263e202c7d182c3048502ae5238b4480af054c1ac82711f61011600486890d16007c0228a97152a1ac4b5394b0808b01143eb878100ad01160a98009047a00f434580010e72007c022826915760b3435a835908924b5483682090bea5f2489f404582a608f401e801f0d62099c36d889f10522a24b54842107e20c8c0df401f803e000c09e82a50089007e00480f50006294400f93e51c6609c411d824b059a3f9418a80ab01974c8403f40ab801229440008e3327ca092c7f2831504e20b342c49019049e4a741be8e2701ea0cf40318073203a1cc439a8689199a047c13783030a96403c7148dc904e6129c01f901709e60e14281804b0ba61f6a00fc00901ea000c04282a71fb23e6c34494e71f460c54055803308ee007a055c0090d12000439885890156347c2a891752392026c25c83750722084c08e8e971cf6249478040ab80120004039854b076a0c9204fc0090002057434487310b1215448ba84b91f3640648088ea1007a1584025409ba392072a048c009076a0002042c003027a011200fc00900e600041538fd91f361ce439886890532) (ReplayFast.packedGroup 6 0x4fbc84e811f01fe4ceca3290a10636519c26a84c928fa34bc84580f50b9e056208fc113037103fe08f933b28ca428418d909f0a0e1ea426a84c928fa34bc84580f509e637a407f815903ce07b47b28f1d039204a20acc03f0293076c3bf8078823f2b2c1a681588237040c8b291910561002600481b90223044c064c52b0001002600490af27de429a02fc6a90d5a1d2c37880728013002413380008013017c0048b8d023e171c08d80c9142e4774b9340c980122e3408d94e7023e411c01280c9060e521402681110369046e08f973324c201448588111a2e6429a02fc009171a047c10f983f208e046c02f81112e6642c426a8000823f173456d405f9e46017cb8b4111ae664b8c93040098222087c823811b0012426c059c0b32975002685881110232087c004973303e60002004c0090222087c823816705ce052416d82cf246e420a004d0b10222087c82381190236047c0c7800902ca059e16885cd05b905961ba8007059a479c81788c7029b145c00040098ad60464c1f821f2e6649848b192e300a200249678275269209c44a882c12ada2f9a08fc0730306044410f90470236047c16894090293052c12f9082827301f40b485cb07e201ba08fc1830b8e15942e88ec328f208aa08dc5c70e961afc34b807305a21bcc2e882448233539c40082130672060c12a800d0e9601ca088c6c52165043614d829d00665102085c205046d04060d5861881f7507445e40e184ba514205fc13d04a102f605e8d2f0712422a05ec383071634b204dc08f004e174412f40498296012204cc101035606f403994ff25c6499a048c13907161674877408f9a7e430c1c590ce805700cc015801d06ad008e86790c3070642f200fc2892101005600f810501f6035406880d3005e081c01183b90bd2024411581a702e2026404781b903f6005204cc033003a00ac01780d1003e008c1dc809101aa041407d82070bd208ac0d38f5b02e2005c2a880d30132409c141864320190266017802b003a1a3c6df91668123008c04c4049873608b412f830f2225008e01180d50066007c02480e101a605c414186d3269d008e00f80f9020a012401580d501f6081c06893b10066463c06985530ab20acc3ad8001013607ac369874b0e9a096433880230121026e2ac80490c8600cc06a855300560acc070801d005e409c46a40499d4e0122048c08f02ce0442024c01f020a0b7c2ac401f81f60354019801d0122128400f86bd00921204008852b0285007e00f82c9003a00ac01789510122046201ec14d02ca02f405f4015806600740158f5b005e2544164801507a5007e048801f01aa034c3698131021607fc01984a101a200bc0478157053a00f408685e907360a2413e94c0807b007c04880331d4e046a00fc01d006600ac00f8f5d0306024407d80d1005e00f40d5823903fe0b1c1d7801701350466069952c817b0e540a4403d803a00cc015801f1eba060c06a8091094200bc29581431d4e409c01e94a3077100f601780d500660244250852b028603441b593b102be01141fe401f817a034406a80330122128407d802f021a04640ab85e9030200f4097801e823302f4295810d8122035406986d3006606ac66394df035102f6347809182320454019801d090205e405e874b00e602440a1819f0a5502f605e8295003a00cc0158f5d055602f414a810d01fe042c08c811503fe230c9828270821b02f414a801d006600ac7ae802f1b7e05e407d80d5231e050c37e854d27260aaa05ec0d50066463c08680fb01a202f42a683dc817b043407d80d501a2034c0178143021603fc05e855b0e9a0f9c1ef81a7023e048400b825f047e0b1c9d585d11c2e0dc413040bd828603fc085810d0232045406981fb024205cc14482330452098c05e8271139634241c5838319e102f6be29317017905ce0fd86fb022a00ac017801d1b7e034c019827102e60794be2825b07b6394c3a69341198e14aa0b9c669118505961c183891a39053668d905b0716417a086c119022a00ac017801d1b7e05e407d80d501a2034c01991c90dfa095c8c18f5b231e055c0f4814d26e601cc002812f021a0704001410d83f605946b482ad0219059615c8121086e0a220a6c1ad030d0466015802f003a36fc0bc8033291603540198119231e134208cc17903661d343a58119035600ac017801d1b7e03540698033231e58c46d9823d2f8a0b6400b816502e5046637d817903661d343a5802b005e00746df80fb01aa034406980330232463cb18867909a25f149b9825b1a15046637d81b30e9a03540eb81d901fe528c8c7814281f700cc06a918f0232042408080fb01aa034c017802b003a023c0a686d302f206e46da895702de05420a6c02f005600740988dbf03a5046608c81090202050c0a68643046a0074015802f204e0424080814301aa034c97d8175077208ac9dc82c928c505d60af88d4829b046434741078512041a08cc1090202050c019801d022a1202048c0d5306901b6836838b20c1000e000800302de01b4042c1ab2b7901b600f8146807b052c130843500dd007e048801f0002000c0b88175007a0084042806d00020674001816f003e05c42a680ed023233d47a4836507164d647e541198006153400f837100fa00040ce808502de01140b8814d04d60e2c153811920c219bc14f426b99c6)))) (q (q (ReplayFast.packedGroup 6 0x1bcc011855f0ba23afca3c80c28053000430482c4803700a40a680310b8e006c014828d04f600240308007007200340a484e3209a017c29240398052006c0118497023e060c039874b00c251bc1fc82c305a6031a018c0290062144c00040318036060c01180730e961d34134827b006242dc1c68047013a005c00e91848063006c13d800900c2001c02f80008053006c13d800129a6006c0c180ab0046000425f827b01fe006c030800704f60024011811f030602ac0268001097e13240148031007200ec2ae8e8d00fa2e3441e8069016e195c3c4803f209a0d3c03d4039a13a42dc69a909120921134a3380f5007100a600d8023023e087c014404d8036008c0c180ab00c201346a387b08077422c01d9094809b006c01181830156133c05c403b8aba195c5c64031803609ec0308a9e8053006c0c180ab004603dc08f80730e9a1d2c0309331118e2f9c2b1402384f6032200fc08f2f82008a00dc061000e01e4014804d28f2014400d80e50a060a349b58157024a547401882891a563c6c81e8e4f062e03d401d821503da421428a801e806333b4b8580f72539006e028804d005201840038105059a016c0338075050e087c0ab8031094e006c03f828920525f4c448407f800e37940dd822c80370414026807900ea0a1c0ab8031094e006c01780292a2e0734931821f00b60144a3c806105220be413a808301ee037203ac06700b60144026802900f201840038105059a01fc67680992e16129c07b8075253a028c369407f851234ac81e9029062e03d412080ca80cf016c028804d005201e40828061118e019c0189211029e129c124807505120af4767820e80eb001c10c80690459019ea7c800700ce055cadd81df050e07dc03a8ced0132031203ac2891a56422481e8f610d9201d407a878300fd016e028804d28f201e41ef965907aa0dbc0234051809a51e4014826503f60e640a5809523250136014804d04ca07ec0a583df013e324c08d8187023a3b740c2805102a6071c0e8813502760c3418385330d820df2028c3df0256127c37880de809b0414026805b01c21afc059821f005201840038185030e03bc02880bc81df2b7498281d1049d02f60c3818527720a246958ebb207a3c6c83e9085062e03d40c9405b809a01e408286bf0166087c0148061000e06ac0de807301ee1bd49fe8185030e4ee410480bd051234ac75d903d1e3641f4841805b062e03d40c98561131601f205ec1ab00e61bd49fe802900c2001c028c06b043101360828051009a0b9204cd70b19da03dc1be404d80a200a403c80db01aa0394289849701320134a8b8185038e04d409d853304fe01e408297bb0972127c05e40998a3e144c11d405180f201840828a0b008101360949516805301e4082806100a20a1c146821f02060adc770804d0052026402093d50dea0dbc03980ab056203dc9b6409980a201e414681052656131404c4041800e010412f822d05124b3409380f70b8e2b0c11940419d765f4c83e8123210500a6026805102060a341438ee1056e018400382cd02b651e40b0815703aa1174014823f20523d847278de701de010493640dda59a2e341169525018501360288103009a0a3411182ff0602020c06e94d3000103760e580ac8107073c12e405180f2020c267805104de01842a885590de61bdc37d854124ea3c0a041c051036a1d2c3a6831101f2013413f80ac80a301440da874d1b3601e404180dd0496011a06ec1b50e9a1d2c13f942281335b4c055405180a201e407b84cf04ea02643a5874d0ab603e404b80ac817b470c0a582532101026603c84cf2da601ca03cc10500f203240d581bd0d1e1b0404c82be80f3000415d81050002333c05e80c9035601e434780dd1ebe191c45f806119da0c441ef814b020d01e60de80c880c3018403c97c5022205540bc828300e60edca42415580f20a6c791931280f3018403c8111850e0a3486f40798222060c039874d0e9602ac13d8079040104460c180ab04f60442030c155030609ec03980ab0e961d3403081118222539a030c269061a0a1c146806100010556be284e502f20a0c039874b0e9a0554100411b83f2080c0c340bd817a085a084c28d023504160bc81b9022601cc0d580c881d70e0c1c58001207e455468b40b982b6156203cc0f7019101a600380b9016e195ca93405f8a56047c13393ef01fe0034a3384510cae138c02f855d1719017e064811f27de4cec8249465216e01540038039216a03d426a8d3480ab539c02f40398cae42d41cf84d5099220f469a90910f120a940b5400d81fe01a4064811f02b2059400093ef26761ea4852800d21ba40e4a33831b01d604140848def1a6a05a401c80790efe491c0ed823103c607848428ec500aa07f408e839d20620eec8d28006801b42dc85286970d3a1a84006416980123dac7b3825d0a3628040e285e91de23d8410282771d0a0a742b088c1000d059682493ef0001056607f80c9023e00242ae8b8d0292000499d94650d8a41320a4c0c9023e03fc004855d171a0b44000811f267651940a48007259a0c5c32b80f709aa132469c80b9212a03d48f981dd18750526a73829d29ba060ca42807281ff032408f904100024fbc99d87a9213a51948509467063603fc84b903921ba37a40758105021251f46978f650072079c0a440ffa13e) (q (ReplayFast.packedGroup 6 0x18b4003867e808306ac295403d80521d2c04695392ee60a6201ac47b08ee11f400c85530a86002c15a8035262611f400c85530a8611dc23d800b056a00d437b83b905d61afc8be400181120002002c005000100ee260800080630574000402d82e20002015c177000100a60d68000804f0674000402583220002010c05d000100660b78000801b00040b780010042044c08a80251d4e00640788553001a4922012c001004203c40b78558804752f465c8c99134d0086000817b000200840b785590aa635cc0a8402182f206cc3a6800b0e9609a40098021000e19c40d74021800205bc005817903661d343a5826902c60874b2981790c5645aa009c0450001004689a809a801b01640a8400b8002043c0a2800900260084005855902e200f40cf82dc801700040108013001a06b40a280450016190c31e8479047a0044007822502de0ee401183ff2755008e11d83b3018100460048146801f0514103861d002214bc00b80a7002a50d2005c009001644fc147800f13d9002e000814500265f8c006868f257211ac01081ad0012008c16882dd05520a3caee87010d6218ec43887a103321ac4235863b1106225c440912f2e3a0ab436a86cb0d9200946e08cf71f9a3f4c27a800b09ce211442387830f26488c1a38892804b1c3c0128063071636f4013802d0ba23f3a013c5c70386042c3ac8f451d2a10640f184c6804b33cc2ae856119f2042c65b4023800200840098145021e3ecc7d6838b00ae130467540218002004c0068009028a011408780870cce0454138802126b25fe499c823b05ba44fc1328fb51f721d4c7d44021800200340098145035a067400485510ab21bec0b7861b028d004e000800d035a00240a28045011a044c0108013097e12e40c482e5021a06dc2a880970ab2039411d8e03025e05bc0ae8ea3227e013a010c001028a133c6d8401380020234138800d022606740048145021e004c16e913f1f6633ac126885b0f0a0084264809701423eac1778f428043002400982dd011a44fc02b401380020234ab2800d022606b40a28045051e57840109351040e185411c820902de171c1dc925f275616a4073829d00260b5c4c5818d1542159c553402180020a3c00681ad011a559408984c9188a05bcbc685c71a06010a006c001028a043c006808d2aca00840d5824303e205bc0ae978d0b8e06dc6818b8d004a419c83b85611d6d0086006808d00120b7489f8292803700040a284bb1b6100360a2800d0772005c2a880a700ca006c2958001028a154409f813702e201140108089032236d46e1401b800200340a280170aa201941dc813d026e05c4022815d02de043c0d5820b2bc2081c30e81790a5e486400a81fb0436223ca1481a1051500360008145001a06c4121400d8012043c16e800d011641c2006c38d04e244fc05840098012043c006808d04e2003c51080a5003627b4633885c8037003c519400d800200242f68145008a043c2958003025e0ee42ac855308d6252437986fb0a861504006801b019a034c06880d5002a29d49d8815f231e014c7249079052e06040a0802708fe004c05481510b92024405d812c803700040a285ed0a56000c097855900120114be0801b14ea04a40c0401b800200242f6852b000604bc00681450aa615042ac894907720114072918f0036060410480e902a2036409c8026803714ac001812f0aa61504072918f077215640af810f040a0504013816700d9003600081450aa6150c2ac83b9008a51e40cb8e03022e0602004c097027a003400483e1235d0026000800d0bda00240a2940d002e0e3409e8097008a08a40a5801b0046089c09e8097028a5034a7080af02a21d3403b82d4804700040a28097281a005c2f6838d001a01140048229029604f400d8163086a2b9a00dd65722520752006c0010bda00240a2940d002e0e3409e8097008a51e4006822902965d7c10e818122aa595a006c001012617b40a2940d002e0e342a086f7027a025c02283e1032a0034015835700a6011c02c8b130a5605442e58087004d0036132811d27e20cec66a400980021ad40a2940d002e16ec37d8537027a025c2f68045021e0e340048349001a006c2e58c732d1a57940c583eb2fa2097a00dc5bb0b9241d4639968d06e258940c5847d041201c4837400d869217b41c686b50b76172ca9f8c732d1a2a84a0094af0316288c54d40098bda0514a068017071a043c03e85c9014a01f483a8371011a09c41108fb48003051400040078e9a1d2cbe282010656477c16c40018002008c00381ab037a01cc26486f312a9001e0118031020a001c08c80010992154400b854107660152003c01b004600c407b82710002132426a84bf001200a4082800719da00ec0208551002e4cec006805f0b32519485b4041ab9e083462f8a968077000401184d504ba55649d68eb32e1d00c60048023020a00040da80ab0e9a1bd40c180310076120c2ae804d216a145404093ad01c206941028040809b00c4004803b0aba15840558183020a0a74099825d1d8900ee01480ff020a000401cc51305c900c6014801b05a2412a011c023019100a600d810e804700a400d810f020a008c018803906e600960128a81069203f201cc01b05a100c607590468047006c000810f020a333c01182d12081008e0008105199e427484d81ab00e6) (ReplayFast.packedGroup 5 0x15642a982cb003a0084015800e8043432c86a859d1e5500760fa975e801f091c42b920d001e0e2c8638ec91dd2395a007cd43197a3ba465640058036052c00e8147016a0404002802900664ed40078d4521ae0e2c8644005816a040412185590aa65fb48aa80048037007c003808d037e05b45c680210036021461f8bcf184a1c0435b87110d8a474c2de801701f5006e0b6801a8043001c0df814b003e0084037852902da13242ac80311c5a005c26a84bf00325e2c147800b058e3d5c24384e501c60a1ca32804104da00dc42c8e791d0e3b2475483a11da501066fc900b143500de136885710b648343c28ccb19a604047ab8ef305de3c9a010c16d000e06cc37982790aa200c400c84cb21ae3b446a28f7704da03cc0f1885700964834bd9401f8296001c00f8021006e05b401c80310ab2154c26481ea807305b401c84bf27de10d201cc16d000e06cc3798551096a00e201bc037003d00f6b4c93ac80730ca48644037804214aa017c38d0ba2350c86a838b218d00860a580b500420404014802f006e003e01384c92df6001c0074037816a090c8648031065100be05a814b0042040401480070ab2154400b8541058e035c071802f28ca43cc989800a80674ed4090402f816a156400381bf005a0482014c0b5000e5fe41178272804302d400686092ae600e421a401f8296001c00e800d004202d430a81b7046a00ac00f80350285008600e814b028a0034ab98021006a0096043802b011d008600685510ab2005c05f838d05ca10d200ec085028d001e00580370042001c00dc03500321562003c0370e961d341348047006600740468013000e006c01481ab00420094017809f050e534c0cd8a750bd2137c111832f0cfa0122017c0370e961d341348047003a006c01480210ab63e4421580ac804b00dc3a5874d04d2011c019801d0026008406a80e504ca0a340cd855b175a0e9c056401b806e004c3a680290e96008401281b72f760b941b480db01aa0394132828d0a26125c204800b008e006c017855b033600f49f3836b006a0e9a012c74d0e960094134800a804b002c01b849b093200340468013005200940108047003618b4003801d0cf6010402180d301c602b453a8ed4808700dc023801d0e9a00943a5842b058246149b982eb002d010601e801d006e004c3a680250e9600842ad828714ea274c0c0854d230900f601b874d005206ac3a58021012e156427082670bbe156a01bc0130e9a00a4012874b0042002c1348037007a18b4021800724ca58c201bc0410e961d3400582690052008409880010212464401b40438e961d34009800b04d200a40128021007a))) (q (ReplayFast.packedGroup 4 0x17a401380ed04ae0a1c1838008801f00040b680050bda000c1c680170aa211ac00381bf0b8e023403e825f171a05f43ac88cb11a6220c41481ef083a08440bf4003800205b4002814b00060044b2b800f1c5a172c00b4011800600142e6825e80070004002814b00d605b42f6965721aa3dd40018d4301e6003c2648559218200c401f80390095000e0b6800709aa132cb6981b280030514003800303661bcc0bc85530002001c00181b302f2021c00285ed029600f4007825f04fa0dc487e400f855e435a001c0050bda052c007800300220e34b2b801500760604b4c8a74802b003c00285ed0006052c008838d2cae009c045837a802300142f6814b07720194016852b011d000e0078027000a17b412f83710022005c05383b92df604bc01680ed051243cc8e48015007a000a00ac0050b9a033a008c00504be003c2f6838d0b92006c00897c1019a00540294011800a097c2e485ed071a003c00d80270296060453a80d101ca14b4008401b800a097c1b88027006200b42a68d5f01da0a240678fdd22ea5414153866f0045003e01380050bda052c2a885590df6005c016838d001e097c1b885c91abe43ac1ca9105265243ea007d65726520482002c06b0296007c00d8005028e003405a9573010e003c00680b50049003e98880190772) (q (ReplayFast.packedGroup 2 0x1ac000800d041200142f6814b028a00ac00c83b90ab200d4043802f075a2e32000c007000a00040078003011a08cc0df822d04a61c0435b91ca80070014000800302da052c2f6838d077200c40078039000a0004001816d0bda0e3400b85510772001c0df81b717ca55640f78047005a04dc0d1848709be) (ReplayFast.packedGroup 0 0xb0002001c4a540018026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40540 : (runProg 6 (evenMask 217) (s40540,get4 s40540 0) p40540).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6505 := (m.poolC false [23, 34] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h40 h52 h56 h63 h64 h76 h84 h90 h102 h106 h107 h110 h117 h120 h127
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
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
  have u12 := (R u76 Z546 76)
  have u42 := (R u106 Z2136 106)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s40540 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3546,(R Z7593 u28 28),(R u1 Z4 1)⟩,⟨(R u71 Z746 71),Z4644,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1582,(R Z5600 u102 102),Z1582,Z1582⟩,⟨Z2485,Z7016,Z2485,Z2485⟩⟩,⟨⟨(R u76 Z182 76),Z3775,(R (R Z7736 u28 28) u40 40),(R u76 Z182 76)⟩,⟨Z926,(R Z5068 u84 84),Z926,Z926⟩,⟨(R Z1761 u102 102),Z6641,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2664,(R Z7186 u52 52),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z365 71),Z4114,(R Z7830 u52 52),(R u71 Z365 71)⟩,⟨Z1118,Z5223,Z1118,Z1118⟩,⟨(R Z1950 u40 40),(R Z6808 u28 28),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7315 u40 40),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4295 u26 26) u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1364 u28 28),(R (R (R Z5367 u26 26) u90 90) u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z6899 u52 52),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3352,(R Z7472 u52 52),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3615,(R Z7628 u52 52),(R u65 Z24 65)⟩,⟨Z788,(R (R Z4921 u26 26) u90 90),Z788,Z788⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5680,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R Z7048 u40 40),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z268,Z3833,(R Z7753 u28 28),Z268⟩,⟨Z971,(R (R Z5093 u84 84) u107 107),Z971,Z971⟩,⟨Z1814,Z6732,Z1814,Z1814⟩,⟨(R u117 Z2761 117),(R Z7222 u40 40),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4155 u84 84) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1145 7),(R Z5261 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),(R Z6834 u40 40),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3071,(R (R Z7357 u28 28) u40 40),Z3071,Z3071⟩⟩,⟨⟨Z638,Z4343,Z638,Z638⟩,⟨Z1386,(R (R Z5406 u26 26) u90 90),Z1386,Z1386⟩,⟨(R Z2318 u61 61),Z6925,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3405,Z7505,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3661,(R Z7690 u28 28),(R u1 Z40 1)⟩,⟨(R u1 Z823 1),Z4952,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1654,(R Z5800 u107 107),Z1654,Z1654⟩,⟨Z2596,Z7099,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z309 7),Z3877,Z7773,(R u7 Z309 7)⟩,⟨(R u117 Z1056 117),(R (R Z5127 u84 84) u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1851,(R Z6759 u40 40),Z1851,Z1851⟩,⟨(R u126 Z2816 126),(R (R Z7252 u28 28) u40 40),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4219 u107 107),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1187,(R (R Z5319 u26 26) u90 90),Z1187,Z1187⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6852,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3121 u122 122),Z7398,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4434 u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5445 u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u62 Z2362 62),Z6955,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3451,(R Z7527 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z88,Z3735,(R Z7713 u40 40),Z88⟩,⟨Z876,(R (R Z5003 u102 102) u107 107),Z876,Z876⟩,⟨(R u65 Z1700 65),Z6325,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2642,(R Z7156 u52 52),Z2642,Z2642⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4059 u26 26) u90 90),(R Z7803 u40 40),(R u71 Z329 71)⟩,⟨(R Z1100 u30 30),(R (R Z5195 u26 26) u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1870,Z6778,Z1870,Z1870⟩,⟨(R u57 Z2936 57),(R Z7283 u40 40),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u76 Z577 76),(R (R (R Z4271 u26 26) u90 90) u102 102),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1235,(R (R (R Z5343 u26 26) u90 90) u107 107),Z1235,Z1235⟩,⟨Z2198,(R Z6879 u52 52),Z2198,Z2198⟩,⟨(R u126 Z3306 126),(R Z7444 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4536 u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1536 126),Z5513,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6985,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3503,(R Z7564 u52 52),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3579,(R Z7600 u40 40),(R u1 Z12 1)⟩,⟨Z758,Z4686,Z758,Z758⟩,⟨Z1591,Z5626,Z1591,Z1591⟩,⟨Z2489,Z7021,Z2489,Z2489⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3782,(R Z7740 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z940,(R (R (R Z5075 u26 26) u84 84) u90 90),Z940,Z940⟩,⟨Z1770,(R Z6677 u40 40),Z1770,Z1770⟩,⟨Z2700,Z7195,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4127 u26 26) u84 84) u90 90),(R Z7845 u40 40),(R u71 Z369 71)⟩,⟨Z1124,(R Z5238 u107 107),Z1124,Z1124⟩,⟨(R u7 Z1993 7),Z6814,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3021 57),(R Z7322 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z598 76),Z4315,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1369,(R (R (R Z5383 u26 26) u90 90) u107 107),Z1369,Z1369⟩,⟨(R u106 Z2282 106),Z6908,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3359,(R (R Z7481 u40 40) u52 52),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3619,(R Z7643 u28 28),(R u65 Z28 65)⟩,⟨(R u76 Z796 76),Z4931,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1637,(R Z5725 u102 102),Z1637,Z1637⟩,⟨(R u121 Z2542 121),Z7061,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z290,Z3859,(R (R Z7760 u28 28) u40 40),Z290⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5102 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1818,Z6737,Z1818,Z1818⟩,⟨(R (R u117 Z2769 117) u125 125),Z7239,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4166 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1158 71),(R Z5283 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2074,Z6838,Z2074,Z2074⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7363,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z647,Z4362,Z647,Z647⟩,⟨Z1390,(R Z5422 u107 107),Z1390,Z1390⟩,⟨Z2332,Z6929,Z2332,Z2332⟩,⟨Z3418,Z7513,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3671,(R Z7694 u28 28),(R u1 Z44 1)⟩,⟨(R u65 Z840 65),Z4960,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1658,Z6029,Z1658,Z1658⟩,⟨Z2605,Z7121,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z316 7),Z3881,(R Z7780 u52 52),(R u7 Z316 7)⟩,⟨(R u117 Z1067 117),(R (R Z5140 u84 84) u102 102),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1856,Z6765,Z1856,Z1856⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7258,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R Z517 u12 12),Z4248,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u56 Z1197 56),(R (R Z5325 u26 26) u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u106 Z2164 106),(R Z6861 u52 52),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z7406 u40 40),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z680,Z4443,Z680,Z680⟩,⟨Z1475,(R Z5458 u102 102),Z1475,Z1475⟩,⟨Z2402,(R Z6966 u40 40),Z2402,Z2402⟩,⟨Z3458,Z7536,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3741,Z7717,(R u7 (R u1 Z101 1) 7)⟩,⟨Z887,Z5029,Z887,Z887⟩,⟨Z1706,(R Z6409 u28 28),Z1706,Z1706⟩,⟨Z2646,(R Z7164 u40 40),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z333 71),Z4067,(R Z7811 u40 40),(R u71 Z333 71)⟩,⟨Z1104,(R (R Z5200 u26 26) u90 90),Z1104,Z1104⟩,⟨(R Z1897 u53 53),Z6794,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2941 57),Z7287,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z581 76),(R (R (R Z4280 u26 26) u90 90) u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u121 Z1274 121),(R (R Z5347 u26 26) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2212,Z6887,Z2212,Z2212⟩,⟨Z3319,(R (R Z7448 u28 28) u40 40),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z716 7),(R Z4591 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1547 u90 90),(R Z5521 u102 102),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6994 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3512,(R Z7578 u28 28),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3594,(R Z7613 u40 40),(R u1 Z16 1)⟩,⟨Z774,(R Z4906 u84 84),Z774,Z774⟩,⟨(R Z1603 u127 127),Z5633,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2499,(R Z7028 u40 40),Z2499,Z2499⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3789,(R Z7745 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z954,(R (R (R Z5080 u26 26) u84 84) u90 90),Z954,Z954⟩,⟨Z1789,Z6717,Z1789,Z1789⟩,⟨(R (R Z2717 u84 84) u120 120),Z7202,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4132 u84 84),(R Z7849 u52 52),(R u1 Z389 1)⟩,⟨Z1128,Z5242,Z1128,Z1128⟩,⟨(R u71 Z2007 71),Z6822,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7334,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z621,Z4322,Z621,Z621⟩,⟨Z1375,(R (R Z5390 u26 26) u90 90),Z1375,Z1375⟩,⟨(R u76 Z2286 76),Z6916,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3378,Z7489,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R Z7649 u28 28),(R u65 Z32 65)⟩,⟨Z800,(R (R Z4940 u26 26) u90 90),Z800,Z800⟩,⟨Z1641,(R Z5732 u102 102),Z1641,Z1641⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7073,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z297 u102 102),Z3863,(R (R Z7764 u28 28) u52 52),(R Z297 u102 102)⟩,⟨Z1044,(R Z5115 u84 84),Z1044,Z1044⟩,⟨Z1833,Z6744,Z1833,Z1833⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7243 u40 40),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4182 u84 84),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u71 Z1167 71),Z5290,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R Z6843 u28 28) u40 40),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨Z3106,(R Z7378 u40 40),Z3106,Z3106⟩⟩,⟨⟨Z652,(R Z4387 u107 107),Z652,Z652⟩,⟨(R u76 Z1426 76),Z5431,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6937,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3427,(R Z7517 u40 40),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,Z7699,(R u65 Z64 65)⟩,⟨(R u65 Z849 65),Z4973,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1672 1),(R Z6081 u40 40),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2611 u122 122),(R (R Z7132 u28 28) u40 40),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 Z320 71),Z3885,(R Z7788 u40 40),(R u71 Z320 71)⟩,⟨Z1079,(R (R Z5158 u84 84) u107 107),Z1079,Z1079⟩,⟨Z1861,(R Z6769 u28 28),Z1861,Z1861⟩,⟨(R u117 Z2864 117),(R Z7263 u52 52),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4258 u26 26) u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1203,(R (R (R Z5331 u26 26) u90 90) u107 107),Z1203,Z1203⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z6867 u52 52),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7418 u40 40),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z689,Z4490,Z689,Z689⟩,⟨Z1487,(R Z5475 u107 107),Z1487,Z1487⟩,⟨(R u63 Z2413 63),Z6973,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3472,(R Z7550 u52 52),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3757,(R (R Z7725 u40 40) u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5058 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1734 u42 42),Z6517,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2652,(R Z7168 u52 52),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z337 7),(R Z4080 u102 102),(R Z7821 u52 52),(R u7 Z337 7)⟩,⟨Z1108,(R (R Z5206 u26 26) u90 90),Z1108,Z1108⟩,⟨(R Z1919 u102 102),Z6798,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z2955 121),(R Z7297 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4285 u26 26) u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u121 Z1280 121),(R (R Z5355 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2248,(R Z6891 u28 28),Z2248,Z2248⟩,⟨Z3324,(R Z7456 u40 40),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z723 7),(R Z4596 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u63 Z1560 63),(R Z5536 u102 102),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2458,(R (R Z6999 u28 28) u52 52),Z2458,Z2458⟩,⟨Z3521,Z7584,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3609,(R Z7623 u40 40),(R u65 Z20 65)⟩,⟨(R Z783 u12 12),(R (R Z4910 u84 84) u102 102),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1614,(R Z5658 u102 102),Z1614,Z1614⟩,⟨(R Z2503 u110 110),(R Z7032 u52 52),(R Z2503 u110 110),(R Z2503 u110 110)⟩⟩,⟨⟨Z247,Z3828,(R (R Z7749 u28 28) u40 40),Z247⟩,⟨(R Z966 u84 84),(R (R (R Z5086 u26 26) u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1794,(R Z6726 u40 40),Z1794,Z1794⟩,⟨(R u117 Z2749 117),Z7211,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z410,(R Z4142 u84 84),Z410,Z410⟩,⟨(R u7 Z1137 7),Z5252,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),Z6830,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3046 121),(R Z7351 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z631,(R Z4336 u107 107),Z631,Z631⟩,⟨Z1379,(R (R Z5397 u26 26) u90 90),Z1379,Z1379⟩,⟨Z2297,Z6920,Z2297,Z2297⟩,⟨Z3385,Z7494,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3647,(R Z7668 u40 40),(R u1 Z36 1)⟩,⟨Z808,(R (R Z4945 u26 26) u90 90),Z808,Z808⟩,⟨Z1649,(R Z5790 u107 107),Z1649,Z1649⟩,⟨(R Z2582 u52 52),Z7084,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u7 Z305 7),Z3873,(R (R Z7768 u28 28) u52 52),(R u7 Z305 7)⟩,⟨(R Z1049 u53 53),(R Z5120 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1847,Z6751,Z1847,Z1847⟩,⟨(R u62 Z2790 62),Z7247,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u106 Z473 106),Z4196,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u71 Z1174 71),(R (R Z5314 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2095 57),(R Z6847 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3117,(R Z7389 u40 40),Z3117,Z3117⟩⟩,⟨⟨Z663,Z4400,Z663,Z663⟩,⟨(R (R Z1442 u84 84) u90 90),Z5436,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2347 u125 125),Z6948,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3443,Z7521,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3727,(R Z7703 u52 52),(R u65 Z68 65)⟩,⟨(R u65 Z856 65),Z4985,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1692 65),Z6209,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2634 u52 52),(R Z7147 u40 40),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z325 71),Z3923,(R Z7794 u52 52),(R u71 Z325 71)⟩,⟨Z1086,(R Z5167 u84 84),Z1086,Z1086⟩,⟨Z1865,(R Z6774 u40 40),Z1865,Z1865⟩,⟨(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),Z7275,(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4263 u26 26) u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5335 u26 26) u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z6875 u40 40),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7435,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z702 u110 110),(R Z4524 u102 102),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1498 u125 125),Z5494,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u63 Z2420 63),Z6979,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3495,(R (R Z7559 u40 40) u52 52),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3761,Z7729,(R Z163 u12 12)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5064 u84 84) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u106 Z1746 106),(R Z6537 u28 28),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2660,Z7179,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z361 71),Z4091,(R Z7826 u40 40),(R u71 Z361 71)⟩,⟨Z1113,(R Z5211 u102 102),Z1113,Z1113⟩,⟨(R Z1945 u40 40),Z6803,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u121 Z2962 121),Z7307,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z4290 u26 26) u90 90),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1358,(R (R Z5361 u26 26) u90 90),Z1358,Z1358⟩,⟨(R (R Z2264 u12 12) u42 42),Z6895,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3335,Z7461,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z739 71),Z4624,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u63 Z1572 63),(R Z5587 u102 102),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R Z2477 u64 64),Z7005,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3528,(R Z7589 u28 28),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3550,(R Z7594 u28 28),(R u1 Z5 1)⟩,⟨(R u71 Z748 71),Z4651,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1584,(R Z5601 u102 102),Z1584,Z1584⟩,⟨Z2486,(R Z7017 u40 40),Z2486,Z2486⟩⟩,⟨⟨(R u76 Z185 76),Z3776,(R Z7737 u28 28),(R u76 Z185 76)⟩,⟨Z928,(R Z5071 u84 84),Z928,Z928⟩,⟨Z1765,(R Z6653 u40 40),Z1765,Z1765⟩,⟨Z2665,Z7188,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z366 71),Z4116,(R Z7832 u52 52),(R u71 Z366 71)⟩,⟨Z1119,(R Z5224 u102 102),Z1119,Z1119⟩,⟨Z1977,Z6809,Z1977,Z1977⟩,⟨Z3018,Z7316,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4306 u26 26) u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1365 u28 28),(R (R (R Z5368 u26 26) u90 90) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u106 Z2279 106),Z6900,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3353,Z7473,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3616,(R Z7630 u52 52),(R u65 Z25 65)⟩,⟨(R u76 Z790 76),(R Z4926 u102 102),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1633,(R (R Z5717 u102 102) u107 107),Z1633,Z1633⟩,⟨(R u121 Z2535 121),Z7050,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z269,Z3835,(R (R Z7754 u28 28) u40 40),Z269⟩,⟨Z973,(R Z5095 u84 84),Z973,Z973⟩,⟨(R Z1815 u107 107),Z6733,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2764 117),Z7231,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4160 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1146 7),(R Z5262 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),Z6835,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7358 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z641,Z4344,Z641,Z641⟩,⟨Z1387,(R (R Z5410 u26 26) u90 90),Z1387,Z1387⟩,⟨(R Z2319 u61 61),Z6926,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3412,(R Z7507 u40 40),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3663,(R Z7691 u28 28),(R u1 Z41 1)⟩,⟨(R u1 Z825 1),Z4953,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1655,Z5817,Z1655,Z1655⟩,⟨Z2598,(R Z7102 u40 40),Z2598,Z2598⟩⟩,⟨⟨(R u7 Z312 7),Z3878,(R Z7777 u40 40),(R u7 Z312 7)⟩,⟨(R u117 Z1058 117),(R (R Z5129 u84 84) u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1852,Z6760,Z1852,Z1852⟩,⟨Z2825,(R Z7253 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z493,(R Z4220 u107 107),Z493,Z493⟩,⟨(R u56 Z1191 56),(R (R Z5320 u26 26) u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6853,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z3123 u122 122),Z7400,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R Z677 u30 30),(R Z4435 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5447,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u62 Z2364 62),Z6959,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3452,(R Z7528 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3737,Z7714,(R u7 (R u1 Z89 1) 7)⟩,⟨Z877,(R Z5006 u102 102),Z877,Z877⟩,⟨(R u65 Z1701 65),(R Z6329 u40 40),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2643,Z7157,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4060 u26 26) u90 90),(R Z7808 u40 40),(R u71 Z330 71)⟩,⟨(R Z1101 u30 30),(R (R Z5196 u26 26) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1871,(R Z6788 u40 40),Z1871,Z1871⟩,⟨(R u57 Z2937 57),(R Z7284 u40 40),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u76 Z578 76),(R (R (R Z4272 u26 26) u90 90) u102 102),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u57 Z1248 57),(R (R Z5344 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2204,Z6884,Z2204,Z2204⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7445 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4546 u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1541 126),Z5514,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2449 u107 107),Z6988,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3505,(R Z7568 u28 28),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3589,Z7601,(R u1 Z13 1)⟩,⟨Z761,Z4702,Z761,Z761⟩,⟨Z1600,Z5627,Z1600,Z1600⟩,⟨Z2490,Z7024,Z2490,Z2490⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3783,(R Z7741 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z941,(R (R (R Z5076 u26 26) u84 84) u90 90),Z941,Z941⟩,⟨Z1773,(R (R Z6681 u40 40) u52 52),Z1773,Z1773⟩,⟨Z2706,(R Z7197 u40 40),Z2706,Z2706⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4128 u26 26) u84 84) u90 90),(R (R Z7846 u40 40) u52 52),(R u71 Z370 71)⟩,⟨Z1125,Z5239,Z1125,Z1125⟩,⟨(R u7 Z1995 7),Z6815,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3022 57),Z7325,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z599,Z4316,Z599,Z599⟩,⟨Z1370,(R (R (R Z5384 u26 26) u90 90) u107 107),Z1370,Z1370⟩,⟨(R u106 (R u76 Z2283 76) 106),Z6911,(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨Z3372,(R Z7482 u40 40),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,(R Z7646 u28 28),(R u65 Z29 65)⟩,⟨(R u76 Z797 76),(R (R Z4937 u26 26) u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1638,(R Z5726 u102 102),Z1638,Z1638⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7063 u40 40),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z294,Z3860,(R (R (R Z7761 u28 28) u40 40) u52 52),Z294⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5104 u84 84) u102 102),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1820,(R Z6738 u28 28),Z1820,Z1820⟩,⟨(R (R u117 Z2770 117) u125 125),Z7240,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4168 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1161 71),Z5285,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z6839 u28 28),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨Z3102,Z7366,Z3102,Z3102⟩⟩,⟨⟨Z649,Z4371,Z649,Z649⟩,⟨Z1391,Z5424,Z1391,Z1391⟩,⟨Z2334,(R Z6930 u52 52),Z2334,Z2334⟩,⟨Z3422,Z7514,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,(R (R Z7695 u28 28) u52 52),(R u1 Z45 1)⟩,⟨(R u65 Z843 65),Z4966,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,Z6057,Z1659,Z1659⟩,⟨(R Z2607 u122 122),(R Z7123 u40 40),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u7 Z317 7),Z3882,Z7783,(R u7 Z317 7)⟩,⟨Z1070,(R (R Z5141 u84 84) u102 102),Z1070,Z1070⟩,⟨Z1857,Z6766,Z1857,Z1857⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z7260 u40 40),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4254 u26 26) u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u56 Z1198 56),(R (R Z5327 u26 26) u90 90),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u106 Z2166 106),(R Z6864 u40 40),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u126 Z3201 126),Z7408,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z683,Z4450,Z683,Z683⟩,⟨Z1481,(R Z5459 u102 102),Z1481,Z1481⟩,⟨(R u63 Z2404 63),Z6968,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3469,(R Z7547 u40 40),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3750,(R Z7718 u40 40),(R u71 (R u65 Z115 65) 71)⟩,⟨Z897,Z5030,Z897,Z897⟩,⟨Z1712,(R Z6493 u28 28),Z1712,Z1712⟩,⟨Z2647,(R (R Z7165 u40 40) u52 52),Z2647,Z2647⟩⟩,⟨⟨Z334,Z4068,Z7812,Z334⟩,⟨Z1105,(R (R Z5201 u26 26) u90 90),Z1105,Z1105⟩,⟨(R u117 Z1909 117),Z6795,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2946 57),(R Z7288 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4282 u26 26) u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u121 Z1276 121),(R (R Z5350 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2215,Z6888,Z2215,Z2215⟩,⟨Z3321,(R Z7450 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z719 7),(R Z4592 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1553,(R (R Z5533 u102 102) u107 107),Z1553,Z1553⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6995 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3515,Z7580,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3595,Z7615,(R u1 Z17 1)⟩,⟨Z778,(R Z4907 u84 84),Z778,Z778⟩,⟨(R Z1604 u127 127),(R Z5655 u102 102),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2500,(R (R Z7029 u40 40) u52 52),Z2500,Z2500⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3823,(R (R Z7746 u28 28) u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨Z956,(R (R (R Z5081 u26 26) u84 84) u90 90),Z956,Z956⟩,⟨Z1790,Z6719,Z1790,Z1790⟩,⟨(R (R Z2718 u84 84) u120 120),Z7204,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4134 u84 84),(R Z7852 u52 52),(R u1 Z392 1)⟩,⟨Z1129,Z5245,Z1129,Z1129⟩,⟨(R u71 Z2010 71),(R Z6824 u40 40),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3032 57),(R Z7338 u40 40),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z625,(R Z4328 u102 102),Z625,Z625⟩,⟨Z1376,(R (R Z5391 u26 26) u90 90),Z1376,Z1376⟩,⟨(R u76 Z2287 76),Z6917,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3380,Z7490,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,(R (R Z7650 u28 28) u52 52),(R u65 Z33 65)⟩,⟨(R u76 Z801 76),(R (R (R Z4941 u26 26) u90 90) u102 102),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1642,(R Z5736 u102 102),Z1642,Z1642⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7075,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z298 u102 102),Z3864,(R Z7765 u28 28),(R Z298 u102 102)⟩,⟨(R Z1046 u53 53),(R (R Z5116 u84 84) u102 102),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R Z1844 u40 40) u52 52),Z6745,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7244,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R Z4191 u26 26) u90 90),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u71 Z1169 71),Z5292,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2081 u120 120),(R Z6844 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3114,Z7380,Z3114,Z3114⟩⟩,⟨⟨Z653,Z4391,Z653,Z653⟩,⟨Z1427,(R Z5432 u102 102),Z1427,Z1427⟩,⟨(R (R Z2344 u110 110) u125 125),Z6939,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3428,Z7518,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3718,(R Z7700 u40 40),(R u65 Z65 65)⟩,⟨(R u65 Z851 65),Z4979,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1674 1),Z6089,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2612 u122 122),(R Z7133 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u71 Z321 71),Z3886,(R (R Z7789 u40 40) u52 52),(R u71 Z321 71)⟩,⟨Z1080,(R (R Z5159 u84 84) u107 107),Z1080,Z1080⟩,⟨Z1862,Z6770,Z1862,Z1862⟩,⟨(R (R Z2876 u120 120) u127 127),Z7264,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4259 u26 26) u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1210,(R (R Z5332 u26 26) u90 90),Z1210,Z1210⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z6869 u40 40),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R u63 Z3231 63),(R Z7421 u52 52),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z692,Z4494,Z692,Z692⟩,⟨(R Z1495 u125 125),(R Z5479 u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2414,Z6975,Z2414,Z2414⟩,⟨Z3473,Z7553,Z3473,Z3473⟩⟩⟩,⟨⟨⟨Z141,Z3758,(R Z7726 u40 40),Z141⟩,⟨(R Z913 u84 84),(R Z5059 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1735,Z6521,Z1735,Z1735⟩,⟨Z2656,(R Z7170 u52 52),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z339 7),(R Z4086 u107 107),(R Z7823 u40 40),(R u7 Z339 7)⟩,⟨Z1109,Z5208,Z1109,Z1109⟩,⟨Z1931,Z6799,Z1931,Z1931⟩,⟨(R u121 Z2956 121),Z7298,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4286 u26 26) u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1282 u90 90),(R (R Z5356 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2250,Z6892,Z2250,Z2250⟩,⟨Z3326,Z7457,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z725 7),(R Z4602 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u63 Z1566 63),(R Z5540 u102 102),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2461,Z7002,Z2461,Z2461⟩,⟨Z3522,(R Z7586 u52 52),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3611,(R Z7624 u40 40),(R u65 Z21 65)⟩,⟨(R Z784 u12 12),(R (R Z4912 u84 84) u107 107),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5661 u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u110 110),(R Z7034 u52 52),(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨Z262,Z3829,(R Z7750 u28 28),Z262⟩,⟨(R Z967 u84 84),(R Z5088 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1797,Z6727,Z1797,Z1797⟩,⟨(R u117 Z2755 117),(R Z7213 u52 52),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4144 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1139 7),Z5256,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),Z6831,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3048 121),(R Z7353 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z632,Z4337,Z632,Z632⟩,⟨Z1381,(R (R Z5398 u26 26) u90 90),Z1381,Z1381⟩,⟨Z2299,Z6921,Z2299,Z2299⟩,⟨Z3386,(R Z7496 u40 40),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,Z7672,(R u1 Z37 1)⟩,⟨Z811,(R (R Z4946 u26 26) u90 90),Z811,Z811⟩,⟨Z1650,(R Z5791 u107 107),Z1650,Z1650⟩,⟨(R Z2586 u52 52),(R Z7090 u40 40),(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u7 Z306 7),Z3874,Z7769,(R u7 Z306 7)⟩,⟨Z1051,(R Z5121 u84 84),Z1051,Z1051⟩,⟨Z1848,Z6753,Z1848,Z1848⟩,⟨(R u62 Z2792 62),(R Z7248 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u76 Z477 76),Z4199,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u71 Z1175 71),(R (R Z5315 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2097 57),Z6848,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3118 u122 122),(R (R Z7390 u40 40) u52 52),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z665,Z4404,Z665,Z665⟩,⟨Z1447,Z5437,Z1447,Z1447⟩,⟨(R u62 Z2351 62),Z6950,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3445,(R Z7522 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3729,Z7705,(R u65 Z69 65)⟩,⟨Z859,(R Z4991 u102 102),Z859,Z859⟩,⟨(R u65 Z1694 65),(R Z6213 u40 40),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2635 u52 52),(R Z7150 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z326 71),(R Z3939 u107 107),(R Z7796 u52 52),(R u71 Z326 71)⟩,⟨Z1088,(R Z5173 u84 84),Z1088,Z1088⟩,⟨Z1866,Z6775,Z1866,Z1866⟩,⟨(R (R u56 (R (R Z2904 u40 40) u52 52) 56) u64 64),(R Z7276 u52 52),(R (R u56 (R (R Z2904 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2904 u40 40) u52 52) 56) u64 64)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4264 u26 26) u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5338 u26 26) u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2191,(R (R Z6876 u40 40) u52 52),Z2191,Z2191⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7437,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z703 u110 110),(R Z4527 u102 102),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1499 u125 125),Z5509,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2423,Z6981,Z2423,Z2423⟩,⟨Z3498,(R Z7560 u40 40),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z164,Z3762,(R Z7733 u28 28),Z164⟩,⟨Z917,(R Z5065 u84 84),Z917,Z917⟩,⟨(R u106 Z1752 106),(R (R Z6549 u28 28) u40 40),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2661,Z7181,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z362 71),Z4092,Z7827,(R u71 Z362 71)⟩,⟨Z1114,Z5214,Z1114,Z1114⟩,⟨(R Z1947 u40 40),(R Z6804 u52 52),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u121 Z2963 121),Z7308,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z4291 u26 26) u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1360,(R (R (R (R Z5364 u26 26) u90 90) u102 102) u107 107),Z1360,Z1360⟩,⟨(R (R Z2265 u12 12) u42 42),(R Z6896 u40 40),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3339,(R Z7463 u40 40),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z740 71),Z4628,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1574,(R Z5589 u107 107),Z1574,Z1574⟩,⟨(R (R Z2478 u40 40) u64 64),Z7006,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3531,(R Z7590 u28 28),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3572,(R (R Z7595 u28 28) u52 52),(R u1 Z6 1)⟩,⟨(R u71 Z749 71),Z4654,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1585,(R Z5602 u102 102),Z1585,Z1585⟩,⟨Z2487,Z7019,Z2487,Z2487⟩⟩,⟨⟨(R Z190 u84 84),Z3778,(R Z7738 u28 28),(R Z190 u84 84)⟩,⟨Z935,(R (R (R Z5073 u26 26) u84 84) u90 90),Z935,Z935⟩,⟨Z1767,Z6661,Z1767,Z1767⟩,⟨Z2694,(R Z7192 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4125 u26 26) u84 84) u90 90),(R Z7843 u40 40),(R u71 Z367 71)⟩,⟨Z1121,Z5235,Z1121,Z1121⟩,⟨(R u7 Z1990 7),Z6811,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7320,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4307 u26 26) u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1367,(R (R (R Z5371 u26 26) u90 90) u102 102),Z1367,Z1367⟩,⟨(R u106 Z2280 106),Z6905,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3355,(R Z7479 u40 40),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3617,Z7636,(R u65 Z26 65)⟩,⟨(R u76 Z791 76),(R Z4928 u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1634,(R (R Z5718 u102 102) u107 107),Z1634,Z1634⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7058 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z270,Z3854,(R Z7756 u28 28),Z270⟩,⟨Z976,(R Z5096 u84 84),Z976,Z976⟩,⟨(R Z1816 u107 107),Z6734,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7234,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4162 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1148 7),(R Z5266 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2024,Z6836,Z2024,Z2024⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7359 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z644,Z4348,Z644,Z644⟩,⟨Z1388,Z5419,Z1388,Z1388⟩,⟨(R Z2320 u61 61),(R Z6927 u40 40),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3413,Z7508,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3665,(R (R Z7692 u28 28) u40 40),(R u1 Z42 1)⟩,⟨(R u1 Z827 1),(R Z4955 u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1656,Z5821,Z1656,Z1656⟩,⟨Z2599,Z7119,Z2599,Z2599⟩⟩,⟨⟨(R u7 Z314 7),Z3879,Z7778,(R u7 Z314 7)⟩,⟨(R u117 Z1062 117),(R Z5131 u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1854,Z6761,Z1854,Z1854⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7254 u28 28),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R Z514 u12 12),Z4224,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1193,(R (R Z5321 u26 26) u90 90),Z1193,Z1193⟩,⟨(R u121 Z2126 121),(R Z6854 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3189 62),Z7404,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R Z678 u30 30),Z4437,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5448,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u62 Z2368 62),(R Z6961 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3455,(R (R Z7529 u28 28) u52 52),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3738,Z7715,(R u7 (R u1 Z99 1) 7)⟩,⟨Z880,(R Z5007 u102 102),Z880,Z880⟩,⟨(R u65 Z1703 65),Z6337,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2644,(R Z7158 u40 40),Z2644,Z2644⟩⟩,⟨⟨(R u71 Z331 71),Z4063,(R Z7809 u40 40),(R u71 Z331 71)⟩,⟨(R Z1102 u30 30),(R (R (R Z5197 u26 26) u90 90) u102 102),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1893,(R Z6791 u52 52),Z1893,Z1893⟩,⟨(R u57 Z2939 57),(R (R Z7285 u40 40) u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z579 76),(R (R (R Z4278 u26 26) u90 90) u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u57 Z1253 57),(R (R Z5345 u26 26) u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2207,Z6885,Z2207,Z2207⟩,⟨Z3317,(R Z7446 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z713 7),(R Z4548 u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1542 126),Z5515,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6990 u52 52),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3506,(R Z7573 u40 40),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3591,(R Z7603 u52 52),(R u1 Z14 1)⟩,⟨Z762,(R Z4904 u84 84),Z762,Z762⟩,⟨(R Z1601 u127 127),Z5630,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2497,Z7026,Z2497,Z2497⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3784,(R (R Z7743 u28 28) u40 40),(R u7 (R u1 Z206 1) 7)⟩,⟨Z942,(R (R (R (R Z5077 u26 26) u84 84) u90 90) u102 102),Z942,Z942⟩,⟨Z1787,Z6689,Z1787,Z1787⟩,⟨(R (R Z2714 u84 84) u120 120),Z7199,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z386,(R Z4130 u84 84),(R Z7847 u40 40),Z386⟩,⟨Z1126,Z5240,Z1126,Z1126⟩,⟨(R u7 Z1996 7),(R Z6816 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7332,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z609,Z4318,Z609,Z609⟩,⟨Z1372,(R (R (R Z5385 u26 26) u90 90) u107 107),Z1372,Z1372⟩,⟨(R u106 (R u76 Z2284 76) 106),(R Z6912 u40 40),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3373,Z7483,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,(R (R Z7647 u28 28) u40 40),(R u65 Z30 65)⟩,⟨Z798,(R (R Z4938 u26 26) u90 90),Z798,Z798⟩,⟨Z1639,(R Z5727 u102 102),Z1639,Z1639⟩,⟨(R u121 Z2547 121),Z7064,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z295 u102 102),Z3861,(R (R Z7762 u28 28) u40 40),(R Z295 u102 102)⟩,⟨Z1023,(R (R Z5106 u84 84) u107 107),Z1023,Z1023⟩,⟨Z1822,Z6739,Z1822,Z1822⟩,⟨(R (R u117 Z2771 117) u125 125),Z7241,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z436,(R Z4169 u84 84),Z436,Z436⟩,⟨(R u71 Z1163 71),Z5286,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2078 u102 102),(R Z6840 u28 28),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3103,Z7369,Z3103,Z3103⟩⟩,⟨⟨Z650,Z4374,Z650,Z650⟩,⟨Z1392,Z5425,Z1392,Z1392⟩,⟨Z2336,Z6931,Z2336,Z2336⟩,⟨Z3424,Z7515,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3675,(R Z7696 u28 28),(R u65 Z62 65)⟩,⟨(R u65 Z845 65),(R Z4968 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R Z6061 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2608 u122 122),(R Z7126 u52 52),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u71 Z318 71),Z3883,(R Z7785 u52 52),(R u71 Z318 71)⟩,⟨Z1076,(R (R Z5142 u84 84) u102 102),Z1076,Z1076⟩,⟨Z1858,Z6767,Z1858,Z1858⟩,⟨(R u63 Z2842 63),Z7261,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z519,(R (R Z4255 u26 26) u90 90),Z519,Z519⟩,⟨(R u56 Z1200 56),(R (R Z5328 u26 26) u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u106 Z2171 106),Z6865,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u126 Z3203 126),(R Z7413 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z684,Z4462,Z684,Z684⟩,⟨Z1484,(R Z5462 u102 102),Z1484,Z1484⟩,⟨(R u63 Z2407 63),(R Z6969 u52 52),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3470,Z7548,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3752,(R Z7723 u40 40),(R u71 (R u65 Z125 65) 71)⟩,⟨Z909,Z5036,Z909,Z909⟩,⟨Z1713,Z6505,Z1713,Z1713⟩,⟨Z2648,(R Z7166 u40 40),Z2648,Z2648⟩⟩,⟨⟨(R u7 Z335 7),Z4071,(R Z7813 u52 52),(R u7 Z335 7)⟩,⟨Z1106,(R (R Z5202 u26 26) u90 90),Z1106,Z1106⟩,⟨(R u117 Z1911 117),(R Z6796 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2947 57),Z7289,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4283 u26 26) u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u121 Z1277 121),(R (R (R Z5352 u26 26) u90 90) u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2242,Z6889,Z2242,Z2242⟩,⟨Z3322,(R (R Z7451 u28 28) u52 52),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z720 7),(R Z4594 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1554,(R Z5534 u102 102),Z1554,Z1554⟩,⟨Z2454,(R (R Z6996 u28 28) u40 40),Z2454,Z2454⟩,⟨Z3517,Z7581,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,(R Z7616 u52 52),(R u1 Z18 1)⟩,⟨(R Z779 u12 12),(R Z4908 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1605 u127 127),(R Z5656 u102 102),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2501 u110 110),(R Z7030 u40 40),(R Z2501 u110 110),(R Z2501 u110 110)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3826,(R Z7747 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z958,(R (R (R Z5082 u26 26) u84 84) u90 90),Z958,Z958⟩,⟨Z1791,Z6720,Z1791,Z1791⟩,⟨(R u117 Z2746 117),Z7208,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4135 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1132 7),(R Z5247 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2012 71),Z6825,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3033 57),Z7346,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z628,(R Z4334 u107 107),Z628,Z628⟩,⟨Z1377,(R (R Z5392 u26 26) u90 90),Z1377,Z1377⟩,⟨(R u76 Z2288 76),Z6918,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3382,(R Z7491 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,Z7654,(R u65 Z34 65)⟩,⟨(R u76 Z802 76),(R (R (R Z4943 u26 26) u90 90) u107 107),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1643,(R Z5738 u102 102),Z1643,Z1643⟩,⟨Z2560,(R Z7077 u40 40),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z302 7),Z3866,(R (R Z7766 u28 28) u52 52),(R u7 Z302 7)⟩,⟨(R Z1047 u53 53),(R (R Z5118 u84 84) u107 107),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1845,Z6748,Z1845,Z1845⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7245,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4192 u26 26) u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u71 Z1171 71),Z5301,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z6845 u28 28),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨Z3115,(R Z7383 u40 40),Z3115,Z3115⟩⟩,⟨⟨Z654,Z4392,Z654,Z654⟩,⟨(R u76 Z1430 76),(R Z5434 u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6941 u40 40),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3430,Z7519,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,Z7701,(R u65 Z66 65)⟩,⟨(R u65 Z853 65),(R Z4980 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1675 1),Z6097,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2613,(R (R Z7135 u28 28) u52 52),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z322 71),(R Z3903 u84 84),Z7791,(R u71 Z322 71)⟩,⟨Z1082,(R (R Z5163 u84 84) u107 107),Z1082,Z1082⟩,⟨Z1863,Z6772,Z1863,Z1863⟩,⟨(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64),(R Z7267 u40 40),(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64)⟩⟩,⟨⟨Z531,(R (R Z4260 u26 26) u90 90),Z531,Z531⟩,⟨Z1222,(R (R Z5333 u26 26) u90 90),Z1222,Z1222⟩,⟨(R (R u106 Z2186 106) u122 122),Z6870,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7427,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z700 u110 110),Z4506,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1496 u125 125),Z5488,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u63 Z2415 63),Z6976,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3488,(R Z7557 u40 40),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z160,Z3759,Z7727,Z160⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5061 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1736 u42 42),(R Z6525 u52 52),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2657,Z7176,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z340 7),(R Z4087 u107 107),(R Z7824 u40 40),(R u7 Z340 7)⟩,⟨Z1110,Z5209,Z1110,Z1110⟩,⟨Z1933,(R Z6801 u40 40),Z1933,Z1933⟩,⟨(R u121 Z2957 121),Z7300,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4288 u26 26) u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1341,(R (R Z5357 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2259,Z6893,Z2259,Z2259⟩,⟨Z3327,Z7458,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z733 71),(R Z4614 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u63 Z1569 63),(R Z5553 u107 107),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2467,Z7003,Z2467,Z2467⟩,⟨Z3524,Z7587,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R (R Z7625 u40 40) u52 52),(R u65 Z22 65)⟩,⟨(R u76 Z785 76),(R Z4914 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5672 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2506 u110 110),Z7035,(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨Z265,Z3830,(R Z7751 u28 28),Z265⟩,⟨(R Z968 u84 84),(R Z5089 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1803,(R Z6729 u52 52),Z1803,Z1803⟩,⟨(R u117 Z2757 117),Z7216,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4146 u84 84) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1141 7),(R (R Z5259 u102 102) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),Z6832,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3059 121),(R Z7355 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z635,Z4340,Z635,Z635⟩,⟨Z1384,(R (R Z5401 u26 26) u90 90),Z1384,Z1384⟩,⟨Z2310,(R Z6922 u28 28),Z2310,Z2310⟩,⟨Z3388,Z7497,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,(R Z7688 u28 28),(R u1 Z38 1)⟩,⟨(R u1 Z814 1),(R (R Z4947 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1652,(R Z5794 u107 107),Z1652,Z1652⟩,⟨Z2589,Z7096,Z2589,Z2589⟩⟩,⟨⟨(R u7 Z307 7),Z3875,(R Z7771 u40 40),(R u7 Z307 7)⟩,⟨(R u117 Z1053 117),(R Z5122 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1849,Z6755,Z1849,Z1849⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7249 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),Z4200,(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨Z1182,(R (R (R Z5316 u26 26) u90 90) u102 102),Z1182,Z1182⟩,⟨(R u57 Z2099 57),Z6849,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3119 u122 122),Z7392,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z667,Z4416,Z667,Z667⟩,⟨Z1459,Z5438,Z1459,Z1459⟩,⟨(R u62 Z2356 62),Z6952,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3446,(R Z7524 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3732,(R Z7707 u40 40),(R u65 Z70 65)⟩,⟨Z864,Z4994,Z864,Z864⟩,⟨(R u65 Z1695 65),(R Z6273 u40 40),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2638 u52 52),(R Z7153 u40 40),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 Z327 71),Z4056,(R Z7798 u40 40),(R u71 Z327 71)⟩,⟨(R Z1098 u30 30),(R Z5185 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1868,Z6776,Z1868,Z1868⟩,⟨(R u57 Z2933 57),Z7277,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4266 u26 26) u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5340 u26 26) u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2194,(R Z6877 u40 40),Z2194,Z2194⟩,⟨(R u126 Z3302 126),(R Z7439 u40 40),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z704 u110 110),(R Z4530 u102 102),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u126 Z1530 126),(R Z5510 u102 102),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2429,(R Z6982 u28 28),Z2429,Z2429⟩,⟨Z3500,Z7561,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3763,(R Z7734 u28 28),(R Z165 u12 12)⟩,⟨Z919,(R Z5066 u84 84),Z919,Z919⟩,⟨(R u106 Z1753 106),(R Z6581 u40 40),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2662,(R Z7183 u40 40),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z363 71),Z4095,(R Z7828 u52 52),(R u71 Z363 71)⟩,⟨Z1115,Z5215,Z1115,Z1115⟩,⟨(R Z1948 u40 40),Z6806,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7309,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4292 u26 26) u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1361,(R (R (R Z5365 u26 26) u90 90) u102 102),Z1361,Z1361⟩,⟨(R (R Z2266 u12 12) u42 42),Z6897,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3341,(R Z7469 u40 40),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z742 71),Z4641,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1580,Z5591,Z1580,Z1580⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z7007 u52 52),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3534,(R Z7591 u28 28),Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3575,(R Z7596 u28 28),(R u1 Z7 1)⟩,⟨(R u71 Z751 71),Z4666,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1590,(R Z5603 u102 102),Z1590,Z1590⟩,⟨Z2488,(R Z7020 u52 52),Z2488,Z2488⟩⟩,⟨⟨Z194,Z3780,(R (R Z7739 u28 28) u52 52),Z194⟩,⟨Z938,(R (R (R Z5074 u26 26) u84 84) u90 90),Z938,Z938⟩,⟨Z1768,(R Z6673 u40 40),Z1768,Z1768⟩,⟨Z2695,Z7193,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4126 u26 26) u84 84) u90 90),(R (R Z7844 u40 40) u52 52),(R u71 Z368 71)⟩,⟨Z1123,(R Z5236 u102 102),Z1123,Z1123⟩,⟨(R u7 Z1992 7),(R Z6813 u40 40),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),Z7321,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z4308 u26 26) u90 90),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1368,(R (R (R Z5382 u26 26) u90 90) u107 107),Z1368,Z1368⟩,⟨(R u106 (R u76 Z2281 76) 106),(R Z6907 u28 28),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3357,(R Z7480 u40 40),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3618,Z7639,(R u65 Z27 65)⟩,⟨(R u76 Z795 76),Z4929,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1635,(R (R Z5723 u102 102) u107 107),Z1635,Z1635⟩,⟨(R u121 Z2541 121),Z7059,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z287,Z3858,(R (R Z7759 u28 28) u40 40),Z287⟩,⟨Z982,(R Z5097 u84 84),Z982,Z982⟩,⟨(R Z1817 u107 107),Z6735,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7236 u52 52),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4163 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1149 7),(R Z5279 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2061,(R Z6837 u52 52),Z2061,Z2061⟩,⟨(R (R Z3094 u28 28) u64 64),Z7362,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z646,Z4350,Z646,Z646⟩,⟨Z1389,(R Z5420 u102 102),Z1389,Z1389⟩,⟨(R Z2321 u61 61),Z6928,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3415,(R Z7512 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3670,(R Z7693 u28 28),(R u1 Z43 1)⟩,⟨(R u1 Z828 1),Z4958,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1657,Z6017,Z1657,Z1657⟩,⟨Z2602,Z7120,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z315 7),Z3880,Z7779,(R u7 Z315 7)⟩,⟨(R u117 Z1064 117),(R Z5136 u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1855,(R Z6762 u52 52),Z1855,Z1855⟩,⟨(R u56 Z2832 56),(R (R Z7255 u28 28) u52 52),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R Z515 u12 12),Z4227,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u56 Z1195 56),(R (R Z5322 u26 26) u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u121 Z2128 121),(R Z6858 u40 40),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z3191 62),Z7405,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z679,Z4439,Z679,Z679⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5456 u102 102),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2401,Z6965,Z2401,Z2401⟩,⟨Z3456,(R Z7530 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3739,(R Z7716 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z885 u26 26),(R Z5023 u107 107),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u65 Z1704 65),Z6357,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2645,(R Z7163 u40 40),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z332 71),Z4064,(R (R Z7810 u40 40) u52 52),(R u71 Z332 71)⟩,⟨Z1103,(R (R (R Z5199 u26 26) u90 90) u107 107),Z1103,Z1103⟩,⟨(R Z1894 u53 53),Z6793,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z2940 57),(R Z7286 u40 40),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z580 76),(R (R (R Z4279 u26 26) u90 90) u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u57 Z1254 57),(R (R Z5346 u26 26) u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2210,Z6886,Z2210,Z2210⟩,⟨Z3318,(R Z7447 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z714 7),(R Z4590 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1546 126),Z5516,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2451 u127 127),(R Z6992 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3509,(R Z7576 u52 52),Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3593,(R Z7607 u40 40),(R u1 Z15 1)⟩,⟨Z773,(R (R (R Z4905 u26 26) u84 84) u90 90),Z773,Z773⟩,⟨(R Z1602 u127 127),Z5632,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2498,(R Z7027 u40 40),Z2498,Z2498⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3787,(R Z7744 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z943,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),Z943,Z943⟩,⟨Z1788,Z6713,Z1788,Z1788⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7200 u52 52),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z387,(R Z4131 u84 84),(R (R Z7848 u40 40) u52 52),Z387⟩,⟨Z1127,Z5241,Z1127,Z1127⟩,⟨(R u7 Z1997 7),Z6818,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7333 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z620,Z4319,Z620,Z620⟩,⟨Z1373,(R (R (R Z5388 u26 26) u90 90) u107 107),Z1373,Z1373⟩,⟨Z2285,Z6914,Z2285,Z2285⟩,⟨Z3375,(R Z7484 u52 52),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,(R Z7648 u28 28),(R u65 Z31 65)⟩,⟨Z799,(R (R Z4939 u26 26) u90 90),Z799,Z799⟩,⟨Z1640,(R Z5730 u102 102),Z1640,Z1640⟩,⟨(R u121 Z2548 121),(R Z7072 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z296 u102 102),Z3862,(R Z7763 u28 28),(R Z296 u102 102)⟩,⟨Z1025,(R Z5108 u84 84),Z1025,Z1025⟩,⟨Z1827,(R Z6743 u40 40),Z1827,Z1827⟩,⟨Z2772,Z7242,Z2772,Z2772⟩⟩,⟨⟨Z440,(R Z4170 u84 84),Z440,Z440⟩,⟨(R u71 Z1165 71),Z5287,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2079 u102 102) u120 120),(R Z6841 u28 28),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨Z3104,(R Z7372 u40 40),Z3104,Z3104⟩⟩,⟨⟨Z651,(R Z4379 u102 102),Z651,Z651⟩,⟨Z1393,Z5426,Z1393,Z1393⟩,⟨Z2339,(R Z6936 u28 28),Z2339,Z2339⟩,⟨Z3425,Z7516,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3677,Z7698,(R u65 Z63 65)⟩,⟨(R u65 Z847 65),Z4971,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1666 1),Z6065,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2610 u122 122),(R Z7128 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u71 Z319 71),Z3884,(R Z7787 u40 40),(R u71 Z319 71)⟩,⟨Z1077,(R (R Z5143 u84 84) u102 102),Z1077,Z1077⟩,⟨Z1860,Z6768,Z1860,Z1860⟩,⟨(R u117 Z2863 117),Z7262,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4256 u26 26) u90 90),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u56 Z1202 56),(R (R (R Z5329 u26 26) u90 90) u102 102),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u106 Z2177 106),Z6866,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u126 Z3208 126),Z7416,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z686,(R Z4478 u107 107),Z686,Z686⟩,⟨Z1485,(R Z5474 u107 107),Z1485,Z1485⟩,⟨(R u63 Z2411 63),(R Z6972 u28 28),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3471,Z7549,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3756,(R Z7724 u40 40),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5057 u26 26) u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1724,(R Z6513 u40 40),Z1724,Z1724⟩,⟨Z2649,Z7167,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z336 7),(R Z4079 u102 102),(R Z7818 u40 40),(R u7 Z336 7)⟩,⟨Z1107,(R (R Z5203 u26 26) u90 90),Z1107,Z1107⟩,⟨(R u117 Z1914 117),Z6797,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7293,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4284 u26 26) u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u121 Z1279 121),(R (R (R Z5354 u26 26) u90 90) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2247,Z6890,Z2247,Z2247⟩,⟨Z3323,Z7454,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z722 7),(R Z4595 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u63 Z1557 63),(R Z5535 u102 102),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2455,(R Z6998 u28 28),Z2455,Z2455⟩,⟨Z3519,(R Z7583 u40 40),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3606,(R Z7618 u40 40),(R u65 Z19 65)⟩,⟨(R Z780 u12 12),(R Z4909 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1606,(R Z5657 u102 102),Z1606,Z1606⟩,⟨(R Z2502 u110 110),Z7031,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3827,(R Z7748 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z964 u84 84),(R (R (R Z5083 u26 26) u84 84) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1792,(R Z6721 u28 28),Z1792,Z1792⟩,⟨(R u117 Z2748 117),(R Z7210 u40 40),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4136 u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1135 7),Z5250,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2013 71),(R Z6829 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3034 57),Z7349,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z629,(R Z4335 u107 107),Z629,Z629⟩,⟨Z1378,(R (R Z5395 u26 26) u90 90),Z1378,Z1378⟩,⟨Z2295,Z6919,Z2295,Z2295⟩,⟨Z3384,Z7492,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z35,Z3645,Z7657,Z35⟩,⟨(R u76 Z803 76),(R (R Z4944 u26 26) u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1646,(R Z5741 u102 102),Z1646,Z1646⟩,⟨(R Z2581 u52 52),Z7082,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u7 Z304 7),Z3868,(R Z7767 u28 28),(R u7 Z304 7)⟩,⟨(R Z1048 u53 53),(R Z5119 u84 84),(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨Z1846,Z6750,Z1846,Z1846⟩,⟨(R u62 Z2789 62),(R Z7246 u52 52),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),Z4195,(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R u71 Z1172 71),(R (R Z5313 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,(R (R Z6846 u28 28) u52 52),Z2083,Z2083⟩,⟨Z3116,(R Z7388 u40 40),Z3116,Z3116⟩⟩,⟨⟨Z657,Z4396,Z657,Z657⟩,⟨(R u76 Z1439 76),Z5435,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6945,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3441,(R Z7520 u52 52),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3725,Z7702,(R u65 Z67 65)⟩,⟨(R u65 Z854 65),Z4983,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),Z6145,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,Z7138,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z3911 u26 26) u90 90),(R Z7792 u52 52),(R u71 Z324 71)⟩,⟨Z1083,(R Z5165 u84 84),Z1083,Z1083⟩,⟨Z1864,Z6773,Z1864,Z1864⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z7273 u40 40),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4262 u26 26) u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1229 u84 84),(R (R Z5334 u26 26) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6874 u40 40),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7434 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z701 u110 110),(R Z4523 u102 102),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1497 u125 125),Z5489,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u63 Z2418 63),Z6978,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3489,(R Z7558 u40 40),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3760,(R Z7728 u52 52),(R Z162 u12 12)⟩,⟨(R Z915 u90 90),(R (R Z5062 u84 84) u102 102),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u106 Z1740 106),Z6529,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2658,(R Z7178 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z342 7),(R Z4088 u107 107),(R (R Z7825 u40 40) u52 52),(R u7 Z342 7)⟩,⟨Z1112,Z5210,Z1112,Z1112⟩,⟨Z1942,Z6802,Z1942,Z1942⟩,⟨(R u121 Z2961 121),(R Z7302 u40 40),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z4289 u26 26) u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1355,(R (R Z5358 u26 26) u90 90),Z1355,Z1355⟩,⟨(R Z2263 u42 42),Z6894,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3333,(R Z7459 u52 52),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z736 71),Z4623,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u63 Z1571 63),Z5566,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z7004 u40 40),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3527,(R Z7588 u28 28),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,Z7627,(R u65 Z23 65)⟩,⟨Z787,(R Z4915 u84 84),Z787,Z787⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5673 u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2507,Z7045,Z2507,Z2507⟩⟩,⟨⟨Z267,Z3832,(R (R Z7752 u28 28) u52 52),Z267⟩,⟨Z969,(R Z5090 u84 84),Z969,Z969⟩,⟨(R Z1813 u107 107),Z6731,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2758 117),(R Z7217 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4154 u84 84) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1143 7),(R Z5260 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),Z6833,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7356 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z637,Z4342,Z637,Z637⟩,⟨Z1385,(R (R Z5403 u26 26) u90 90),Z1385,Z1385⟩,⟨(R Z2316 u61 61),Z6923,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3390,(R Z7499 u52 52),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3656,(R Z7689 u28 28),(R u1 Z39 1)⟩,⟨(R u1 Z817 1),(R (R Z4950 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1653,(R Z5796 u107 107),Z1653,Z1653⟩,⟨Z2590,(R Z7097 u28 28),Z2590,Z2590⟩⟩,⟨⟨(R u7 Z308 7),Z3876,Z7772,(R u7 Z308 7)⟩,⟨Z1054,(R Z5125 u84 84),Z1054,Z1054⟩,⟨Z1850,Z6757,Z1850,Z1850⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7250 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),Z4203,(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨Z1184,(R (R (R Z5318 u26 26) u90 90) u107 107),Z1184,Z1184⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6851 u40 40),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R Z3120 u122 122),(R Z7393 u52 52),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z675 u30 30),(R Z4427 u102 102),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1461,(R Z5443 u102 102),Z1461,Z1461⟩,⟨(R u62 Z2358 62),(R Z6954 u40 40),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3447,(R (R Z7526 u28 28) u40 40),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,Z7708,(R u65 Z71 65)⟩,⟨Z868,Z4995,Z868,Z868⟩,⟨(R u65 Z1698 65),Z6281,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2640,Z7155,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4058 u26 26) u90 90),(R Z7801 u52 52),(R u71 Z328 71)⟩,⟨Z1099,(R (R Z5193 u26 26) u90 90),Z1099,Z1099⟩,⟨Z1869,(R Z6777 u52 52),Z1869,Z1869⟩,⟨(R u57 Z2935 57),(R Z7278 u40 40),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u76 Z576 76),(R (R (R Z4270 u26 26) u90 90) u102 102),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5341 u26 26) u90 90) u102 102),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2196,Z6878,Z2196,Z2196⟩,⟨(R u126 Z3303 126),(R Z7442 u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z705,(R Z4531 u102 102),Z705,Z705⟩,⟨(R u126 Z1535 126),(R Z5512 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2431,Z6983,Z2431,Z2431⟩,⟨Z3501,(R Z7562 u52 52),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3764,(R Z7735 u28 28),(R Z166 u12 12)⟩,⟨Z922,(R Z5067 u84 84),Z922,Z922⟩,⟨(R u106 Z1758 106),(R Z6633 u40 40),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2663,Z7184,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z364 71),Z4099,Z7829,(R u71 Z364 71)⟩,⟨Z1116,Z5222,Z1116,Z1116⟩,⟨Z1949,Z6807,Z1949,Z1949⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7313,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4294 u26 26) u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1363 u28 28),(R (R (R Z5366 u26 26) u90 90) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2267 u12 12),Z6898,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3351,Z7471,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z745 71),Z4642,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1581,Z5592,Z1581,Z1581⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z7011 u40 40),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3545,(R (R Z7592 u28 28) u40 40),Z3545,Z3545⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40540 ok40540)
