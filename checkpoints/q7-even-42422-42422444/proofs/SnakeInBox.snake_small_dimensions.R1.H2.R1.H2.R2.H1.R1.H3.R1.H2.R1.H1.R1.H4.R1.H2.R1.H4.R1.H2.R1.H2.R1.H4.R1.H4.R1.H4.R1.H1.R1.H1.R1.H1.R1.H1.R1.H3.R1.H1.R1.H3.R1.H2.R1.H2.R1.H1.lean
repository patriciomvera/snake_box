import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s21485 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 134701583253536) (lf 155653) (lf 155653)) (node (lf 11879702695) (lf 891820490707484740) (lf 11879702695) (lf 11879702695)) (lf 9003002018649834406036) (lf 3178785)) (node (node (lf 113261375897744) (lf 7231871349203642138632) (lf 113261375897744) (lf 113261375897744)) (lf 12819259563) (lf 15504023779) (lf 3457383)) (node (node (lf 14698111123) (lf 828744804740546580) (lf 14698111123) (lf 14698111123)) (lf 1613893) (lf 16040911055) (lf 126457259802696)) (node (node (lf 125355399856260) (lf 936839987327189024) (lf 125355399856260) (lf 125355399856260)) (lf 119860593516738) (lf 136905573990584) (lf 9371981917422762115126))) (node (node (node (lf 1409359877) (lf 1103490771497566246) (lf 1409359877) (lf 1409359877)) (node (lf 11879686289) (lf 891820485338775620) (lf 11879686289) (lf 11879686289)) (lf 66526426865737) (lf 3424565)) (node (node (lf 14027202705) (lf 7305793433487435923464) (lf 14027202705) (lf 14027202705)) (lf 35738356211759) (lf 1099004218327990436) (lf 3408249)) (node (node (lf 990895282651824268) (lf 6125057704176870785044) (lf 990895282651824268) (lf 990895282651824268)) (lf 1630279) (lf 974931) (lf 94568469331996)) (node (node (lf 7046750245) (lf 936849888569327652) (lf 7046750245) (lf 7046750245)) (lf 14027448523) (lf 140203773386943) (lf 8486529204579442917448))) (node (node (node (lf 13221666949) (lf 134704133898320) (lf 13221666949) (lf 13221666949)) (lf 34638307581975) (lf 990912328639266970) (lf 3342661)) (node (node (lf 14161240211) (lf 6124985642184786214924) (lf 14161240211) (lf 14161240211)) (lf 17114325175) (lf 135805726941351) (lf 3383707)) (node (node (lf 14966579351) (lf 101165002719252) (lf 14966579351) (lf 14966579351)) (lf 57729796874311) (lf 1108019663920054450) (lf 136349911810076)) (node (node (lf 26941055131661) (lf 855785095410728998) (lf 26941055131661) (lf 26941055131661)) (lf 14027448521) (lf 3211529) (lf 9150566961834990714964))) (node (node (node (lf 1206988891270283277) (lf 666607518621007880) (lf 1206988891270283277) (lf 1206988891270283277)) (lf 9076653869361651925158) (lf 14967070879) (lf 3424597)) (node (node (lf 100066162565266) (lf 7674539165976971395084) (lf 100066162565266) (lf 100066162565266)) (lf 106115490054320) (lf 7449698347) (lf 116559775957036)) (node (node (lf 12013854883) (lf 828752501456273430) (lf 12013854883) (lf 12013854883)) (lf 114912455614661) (lf 16712130791) (lf 8043735273822407524396)) (node (node (lf 8707655931444491223180) (lf 891806191687614506) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 981901281160872082) (lf 3195157) (lf 1103472078054785036)))) (node (node (node (node (lf 548883) (lf 16442523680) (lf 548883) (lf 548883)) (node (lf 12819226795) (lf 936857586492899398) (lf 12819226795) (lf 12819226795)) (lf 6376071239) (lf 3326241)) (node (node (lf 3288473613) (lf 747672311913824264) (lf 3288473613) (lf 3288473613)) (lf 104466222563498) (lf 15504007331) (lf 3457387)) (node (node (lf 18143888236557) (lf 6125012668180596998164) (lf 18143888236557) (lf 18143888236557)) (lf 97926681115941660810297348) (lf 140203773452495) (lf 1785946)) (node (node (lf 6912663591) (lf 107759119400992) (lf 6912663591) (lf 6912663591)) (lf 119860593516738) (lf 2007261) (lf 8412670166292385923136))) (node (node (node (lf 2483134469) (lf 134703329247300) (lf 2483134469) (lf 2483134469)) (node (lf 450611) (lf 909835983359918150) (lf 450611) (lf 450611)) (lf 136354006204616) (lf 3359031)) (node (node (lf 1812111379) (lf 7674737322161552801800) (lf 1812111379) (lf 1812111379)) (lf 11732417495893667069982) (lf 61029942616135) (lf 3506553)) (node (node (lf 4228128799) (lf 7674584206371291693076) (lf 4228128799) (lf 4228128799)) (lf 127007486189767) (lf 679987) (lf 8486322014807327686684)) (node (node (lf 3288637449) (lf 7305766427282834440228) (lf 3288637449) (lf 3288637449)) (lf 13893198023) (lf 140203706269886) (lf 126458065109076))) (node (node (node (lf 1188989885118226436) (lf 7305541231908302716936) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 101717107957927) (lf 6241820701) (lf 3293511)) (node (node (lf 5704491029) (lf 7010429357724455305228) (lf 5704491029) (lf 5704491029)) (lf 140200551833759) (lf 1108016365720846502) (lf 3539327)) (node (node (lf 10625612834976808796176) (lf 882786897804951572) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 57729259986953) (lf 2023543) (lf 8043600165833586163756)) (node (node (lf 11068532859376786243596) (lf 936849888703545382) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 14027399313) (lf 3178765) (lf 9372062998708729348180))) (node (node (node (lf 85771571798148) (lf 675614717875765256) (lf 85771571798148) (lf 85771571798148)) (lf 9076653868811560468630) (lf 14967087321) (lf 3490135)) (node (node (lf 100066162565266) (lf 936825693675978764) (lf 100066162565266) (lf 100066162565266)) (lf 5570601027) (lf 1941613) (lf 1490998)) (node (node (lf 8338730055520019054755) (lf 747680008495218710) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 114912455614601) (lf 16577781943) (lf 9150611975841031946284)) (node (node (lf 1433647) (lf 972878686393663536) (lf 1433647) (lf 1433647)) (lf 51133264076869) (lf 3162391) (lf 1103496267310956556)))) (node (node (node (node (lf 1335429) (lf 134702523777060) (lf 1335429) (lf 1335429)) (node (lf 16040583343) (lf 111063023288394) (lf 16040583343) (lf 16040583343)) (lf 6375923735) (lf 3457321)) (node (node (lf 3288604689) (lf 792708308187611144) (lf 3288604689) (lf 3288604689)) (lf 104465551409306) (lf 13134568226422340206660) (lf 3342703)) (node (node (lf 10478164980977407000588) (lf 8191048004439824875540) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 125907571875973) (lf 16040730801) (lf 119860995244116)) (node (node (lf 127005875364007) (lf 7305658340891777351716) (lf 127005875364007) (lf 127005875364007)) (lf 6376005711) (lf 1810621) (lf 116561655005256))) (node (node (node (lf 9463472261) (lf 134706147819630) (lf 9463472261) (lf 9463472261)) (node (lf 12282388627) (lf 999907975907491910) (lf 12282388627) (lf 12282388627)) (lf 122610379350171) (lf 3350935)) (node (node (lf 10134659219) (lf 7969930263337716285448) (lf 10134659219) (lf 10134659219)) (lf 12953575583) (lf 61029808136231) (lf 3375485)) (node (node (lf 6375596059) (lf 8781397857995132813332) (lf 6375596059) (lf 6375596059)) (lf 126457663258823) (lf 2007251) (lf 8043681221830785957916)) (node (node (lf 1333122667527847972) (lf 882795693897973796) (lf 1333122667527847972) (lf 1333122667527847972)) (lf 16040714439) (lf 3195139) (lf 126458467762266))) (node (node (node (lf 13422895236) (lf 6124985639985762959368) (lf 13422895236) (lf 13422895236)) (lf 135802102669479) (lf 1810645) (lf 3195211)) (node (node (lf 954848892909928580) (lf 7674512144379207122956) (lf 954848892909928580) (lf 954848892909928580)) (lf 175926223028272) (lf 66527500755045) (lf 109961632350236)) (node (node (lf 2617548835) (lf 909808495569223700) (lf 2617548835) (lf 2617548835)) (lf 57730333745221) (lf 8121147447) (lf 109962706092076)) (node (node (lf 95119232770189) (lf 1071957877524906022) (lf 95119232770189) (lf 95119232770189)) (lf 6107603027) (lf 3293453) (lf 134702523547656))) (node (node (node (lf 647215) (lf 6125057697579801018376) (lf 647215) (lf 647215)) (lf 136352328261814) (lf 122060556402896) (lf 3318163)) (node (node (lf 1270064574955225115) (lf 101164465848332) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 14161584323) (lf 1941733) (lf 116561118134336)) (node (node (lf 6778363941) (lf 747682203089240090) (lf 6778363941) (lf 6778363941)) (lf 119310502109321) (lf 206716307161192) (lf 116560447045686)) (node (node (lf 7449485359) (lf 882802290967740464) (lf 7449485359) (lf 7449485359)) (lf 12544200349672429731908) (lf 3293463) (lf 134702523645972)))) (node (node (node (node (lf 1597603) (lf 1103503965503078436) (lf 1597603) (lf 1597603)) (node (lf 11215908654132681342992) (lf 122058139566174) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1777753) (lf 3522861)) (node (node (lf 11879456909) (lf 936849886690279432) (lf 11879456909) (lf 11879456909)) (lf 12953559213) (lf 13134568226422339960868) (lf 3424627)) (node (node (lf 990878240020267148) (lf 891794094777696276) (lf 990878240020267148) (lf 990878240020267148)) (lf 1026930679425286276) (lf 130857723101360) (lf 139652204838996)) (node (node (lf 126456052433063) (lf 792723701350400036) (lf 126456052433063) (lf 126456052433063)) (lf 7449731147) (lf 1720444884563640414) (lf 139651399532616))) (node (node (node (lf 10000375941) (lf 134703328591940) (lf 10000375941) (lf 10000375941)) (lf 20669939732) (lf 122610245001371) (lf 3547567)) (node (node (lf 10403111059) (lf 5534689831825006821388) (lf 10403111059) (lf 10403111059)) (lf 140200686117039) (lf 131407143526599) (lf 3473789)) (node (node (lf 10671579287) (lf 882806691967041556) (lf 10671579287) (lf 10671579287)) (lf 48933166964805) (lf 2023603) (lf 116558702215196)) (node (node (lf 11745468587) (lf 999889284209819684) (lf 11745468587) (lf 11745468587)) (lf 1513254010252492816) (lf 3326211) (lf 136354743648356))) (node (node (node (lf 24740957888517) (lf 7453151213295266594824) (lf 24740957888517) (lf 24740957888517)) (lf 105015642742935) (lf 8523604059) (lf 3244369)) (node (node (lf 116558702747780) (lf 8781316788803793485836) (lf 116558702747780) (lf 116558702747780)) (lf 869299194305118384) (lf 66527500738633) (lf 126454307012636)) (node (node (lf 11476967587) (lf 999880488116797460) (lf 11476967587) (lf 11476967587)) (lf 48933703852041) (lf 974951) (lf 125355869110316)) (node (node (lf 103915460010125) (lf 891803992664358950) (lf 103915460010125) (lf 103915460010125)) (lf 14295916739) (lf 3244303) (lf 134699302060040))) (node (node (node (lf 1695889) (lf 7305649318299359805448) (lf 1695889) (lf 1695889)) (lf 12819341483) (lf 14765719760) (lf 3424613)) (node (node (lf 120407060603027) (lf 7674737324360576057356) (lf 120407060603027) (lf 120407060603027)) (lf 15235342531) (lf 8523735143) (lf 139650862661696)) (node (node (lf 125905692565637) (lf 828753601236353050) (lf 125905692565637) (lf 125905692565637)) (lf 972891882211819656) (lf 136905708437720) (lf 139650191573046)) (node (node (lf 4228243495) (lf 882809992917844030) (lf 4228243495) (lf 4228243495)) (lf 119311307530437) (lf 3244315) (lf 134700107366420))))) (node (node (node (node (node (lf 286725) (lf 16443179040) (lf 286725) (lf 286725)) (node (lf 12819243183) (lf 936856486981271620) (lf 12819243183) (lf 12819243183)) (lf 9002984002601856041108) (lf 3211553)) (node (node (lf 1187857) (lf 7305658325498614562824) (lf 1187857) (lf 1187857)) (lf 12819259547) (lf 15369789635) (lf 3359083)) (node (node (lf 981871590655615122) (lf 7305586274501646270484) (lf 981871590655615122) (lf 981871590655615122)) (lf 55531042054213) (lf 16040911023) (lf 136352864600136)) (node (node (lf 1026915284114751620) (lf 108863999754272) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 13826089154) (lf 893021) (lf 109964048269376))) (node (node (node (lf 2483101701) (lf 134701315325990) (lf 2483101701) (lf 2483101701)) (node (lf 12953460881) (lf 7969930296323065118788) (lf 12953460881) (lf 12953460881)) (lf 14564368585) (lf 3473717)) (node (node (lf 936845489248239752) (lf 7674728314962298044424) (lf 936845489248239752) (lf 936845489248239752)) (lf 69823350956087) (lf 9003074083391570215076) (lf 3424633)) (node (node (lf 1302559) (lf 6493992585651732906004) (lf 1302559) (lf 1302559)) (lf 6912811079) (lf 974899) (lf 8412490002516081475612)) (node (node (lf 3288653833) (lf 972878685588357156) (lf 3288653833) (lf 3288653833)) (lf 14027448519) (lf 140204243271902) (lf 9150620998433449492552))) (node (node (node (lf 13221798021) (lf 134704670769240) (lf 13221798021) (lf 13221798021)) (lf 11437512784544503578662) (lf 1810525) (lf 3162439)) (node (node (lf 7748434236364146507923) (lf 6272559594774731063308) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 17114325167) (lf 131407143297191) (lf 3408255)) (node (node (lf 14966841503) (lf 7305766418486741418004) (lf 14966841503) (lf 14966841503)) (lf 44535120453641) (lf 2040053) (lf 139648446742556)) (node (node (lf 24741897609229) (lf 882806693175001126) (lf 24741897609229) (lf 24741897609229)) (lf 14027448521) (lf 3227913) (lf 8486529211176512684116))) (node (node (node (lf 86321394720901) (lf 5682272789415183171592) (lf 86321394720901) (lf 86321394720901)) (lf 9076653869361651925142) (lf 17114587343) (lf 3490133)) (node (node (lf 10604437650) (lf 747674506507845644) (lf 10604437650) (lf 10604437650)) (lf 1597507) (lf 1630363545496207434) (lf 125355869110316)) (node (node (lf 15235080355) (lf 7010501420816051503126) (lf 15235080355) (lf 15235080355)) (lf 119310502125765) (lf 16712130743) (lf 8412670155297269645356)) (node (node (lf 8707709976289488486540) (lf 882806693846089776) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1744981) (lf 3227925) (lf 134702523580428)))) (node (node (node (node (lf 548899) (lf 134706147213344) (lf 548899) (lf 548899)) (node (lf 16040452267) (lf 999907981276201030) (lf 16040452267) (lf 16040452267)) (lf 6376071191) (lf 3227943)) (node (node (lf 5435957261) (lf 8781397851398063046664) (lf 5435957261) (lf 5435957261)) (lf 104466222563482) (lf 1035953273856082082) (lf 3539307)) (node (node (lf 15944730714125) (lf 7231817312605183361044) (lf 15944730714125) (lf 15944730714125)) (lf 125907571876035) (lf 1144045712428351662) (lf 1867876)) (node (node (lf 10847144912193109418018) (lf 108858631045152) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 1695823) (lf 2007229) (lf 8486457142587358347328))) (node (node (node (lf 4630618117) (lf 134703463465030) (lf 4630618117) (lf 4630618117)) (node (lf 417811) (lf 7969930297422576746566) (lf 417811) (lf 417811)) (lf 1794139) (lf 3244351)) (node (node (lf 3422724115) (lf 7969885227341442498568) (lf 3422724115) (lf 3422724115)) (lf 11732696719070564040734) (lf 61029942616103) (lf 3539321)) (node (node (lf 6375612447) (lf 738671709728833556) (lf 6375612447) (lf 6375612447)) (lf 113263121064130) (lf 1666396739890462770) (lf 7379562406379015110684)) (node (node (lf 7046832165) (lf 8191210142822503530532) (lf 7046832165) (lf 7046832165)) (lf 14966972619) (lf 1148553160883421374) (lf 136353669906516))) (node (node (node (lf 9664798852) (lf 5534689829625983565832) (lf 9664798852) (lf 9664798852)) (lf 105015777091751) (lf 1810651) (lf 3342663)) (node (node (lf 10182981046450943836164) (lf 7231790286609372577804) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 9371810785588483047582) (lf 1071983720075411622) (lf 94568469331996)) (node (node (lf 1297071879269629968) (lf 8191246162823429537812) (lf 1297071879269629968) (lf 1297071879269629968)) (lf 48933703852101) (lf 8523817079) (lf 8412535047308448284716)) (node (node (lf 97318390292645) (lf 972878685722574886) (lf 97318390292645) (lf 97318390292645)) (lf 14027399313) (lf 3195149) (lf 9371981942711529554020))) (node (node (node (lf 94567664820356) (lf 882780298318970888) (lf 94567664820356) (lf 94567664820356)) (lf 136902151184567) (lf 14967087313) (lf 3391835)) (node (node (lf 1269787) (lf 828752500785184780) (lf 1269787) (lf 1269787)) (lf 5033746499) (lf 893029) (lf 116560447045686)) (node (node (lf 1351717) (lf 972878684648833046) (lf 1351717) (lf 1351717)) (lf 119310502125705) (lf 1144050661371723958) (lf 9371972904725949218860)) (node (node (lf 3288719403) (lf 101166881767472) (lf 3288719403) (lf 3288719403)) (lf 51133264076821) (lf 3211543) (lf 1103503963892465676)))) (node (node (node (node (lf 1597573) (lf 1103486373316771876) (lf 1597573) (lf 1597573)) (node (lf 1450033) (lf 972891881070067792) (lf 1450033) (lf 1450033)) (lf 7986733079) (lf 3522857)) (node (node (lf 5436088337) (lf 855785093397463048) (lf 5436088337) (lf 5436088337)) (lf 1581245) (lf 13134568226422340206628) (lf 3482023)) (node (node (lf 86322065875085) (lf 693635713455046676) (lf 86322065875085) (lf 86322065875085)) (lf 125908377182341) (lf 15906513073) (lf 125358553464916)) (node (node (lf 100067236438178) (lf 747687705076613156) (lf 100067236438178) (lf 100067236438178)) (lf 7449747535) (lf 134156258083004) (lf 119860189937736))) (node (node (node (lf 10000343173) (lf 1103490773510832196) (lf 10000343173) (lf 10000343173)) (node (lf 1466531) (lf 1071965570348154950) (lf 1466531) (lf 1466531)) (lf 121510733373595) (lf 3408193)) (node (node (lf 10403094675) (lf 936823496263729160) (lf 10403094675) (lf 10403094675)) (lf 17114341567) (lf 108203214782563847118798918) (lf 3391869)) (node (node (lf 4228112407) (lf 7305676346494193844244) (lf 4228112407) (lf 4228112407)) (lf 126457663250626) (lf 2007219) (lf 8412616103305648078876)) (node (node (lf 1333122667527847944) (lf 7674737337554715590692) (lf 1333122667527847944) (lf 1333122667527847944)) (lf 16040845519) (lf 3227907) (lf 136354072559706))) (node (node (node (lf 13422952585) (lf 828743704423596040) (lf 13422952585) (lf 13422952585)) (lf 105015642841255) (lf 1810589) (lf 3244363)) (node (node (lf 116558702747794) (lf 7969660049559096819724) (lf 116558702747794) (lf 116558702747794)) (lf 175926222913568) (lf 7047274597) (lf 1277980)) (node (node (lf 2885984291) (lf 8191291198819703324692) (lf 2885984291) (lf 2885984291)) (lf 48933166948361) (lf 8523800679) (lf 7822320301741961707564)) (node (node (lf 103915728511141) (lf 7674728331454972461094) (lf 103915728511141) (lf 103915728511141)) (lf 745555) (lf 3326221) (lf 1103489669972656136))) (node (node (node (lf 1216014783430770704) (lf 6493992579054663139336) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 16644513974) (lf 14899970264) (lf 3514795)) (node (node (lf 1270064574955216914) (lf 7305793435686459179020) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 15235326147) (lf 1941677) (lf 125357211287616)) (node (node (lf 827429) (lf 882790193923620890) (lf 827429) (lf 827429)) (lf 119311039013001) (lf 206716307161176) (lf 119858981978166)) (node (node (lf 3154468903) (lf 7674737344151785357360) (lf 3154468903) (lf 3154468903)) (lf 12544200349672429731860) (lf 3326231) (lf 1103489670777962516)))) (node (node (node (node (lf 106663500726404) (lf 134701181108260) (lf 106663500726404) (lf 106663500726404)) (node (lf 11879702701) (lf 130854232637544) (lf 11879702701) (lf 11879702701)) (lf 5973385289) (lf 3309873)) (node (node (lf 14026940557) (lf 972878683709308936) (lf 14026940557) (lf 14026940557)) (lf 12953559197) (lf 125909316706469) (lf 3506547)) (node (node (lf 990895282651873428) (lf 936830091722489876) (lf 990895282651873428) (lf 990895282651873428)) (lf 8412670170696942895236) (lf 15973613744) (lf 139653278580836)) (node (node (lf 1035927981531652258) (lf 855785095276511268) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 6375989319) (lf 1720444884563640382) (lf 8412670170690432434248))) (node (node (node (lf 11074117765) (lf 1103496271203270726) (lf 11074117765) (lf 11074117765)) (lf 169328146415636) (lf 999920078253867210) (lf 3178821)) (node (node (lf 12013723795) (lf 5682263784414951669772) (lf 12013723795) (lf 12013723795)) (lf 140200686117023) (lf 131407143526567) (lf 3506557)) (node (node (lf 12819095707) (lf 891813891221798932) (lf 12819095707) (lf 12819095707)) (lf 57729259987013) (lf 1859795) (lf 119857237147676)) (node (node (lf 11745452195) (lf 828755801064947750) (lf 11745452195) (lf 11745452195)) (lf 184723389923344) (lf 3514795) (lf 139653278580836))) (node (node (node (lf 9887652997286160605188) (lf 7674512142180183867400) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 135802505322647) (lf 8523604047) (lf 3260753)) (node (node (lf 1237015) (lf 6125012663782550487052) (lf 1237015) (lf 1237015)) (lf 106115624304824) (lf 8121032805) (lf 136349911810076)) (node (node (lf 12013838499) (lf 7305604289999667413014) (lf 12013838499) (lf 12013838499)) (lf 57729796874249) (lf 7986798647) (lf 126455380754476)) (node (node (lf 130303739076749) (lf 7969930279830390702118) (lf 130303739076749) (lf 130303739076749)) (lf 14295916691) (lf 3260687) (lf 1103463281961631756))) (node (node (node (lf 1433759) (lf 738665112659066888) (lf 1433759) (lf 1433759)) (lf 12819341467) (lf 6913040483) (lf 3457381)) (node (node (lf 14698127515) (lf 891789699013197836) (lf 14698127515) (lf 14698127515)) (lf 14161633475) (lf 8523735119) (lf 1638472)) (node (node (lf 94569074278532) (lf 972878684917268506) (lf 94569074278532) (lf 94569074278532)) (lf 972891882211803272) (lf 136905708437688) (lf 8412670160794827784246)) (node (node (lf 7449468967) (lf 891817192172601406) (lf 7449468967) (lf 7449468967)) (lf 119311307530389) (lf 3277083) (lf 134702523662358))))) (node (node (node (node (node (lf 548869) (lf 134703328296992) (lf 548869) (lf 548869)) (node (lf 16040468655) (lf 999906881764573252) (lf 16040468655) (lf 16040468655)) (lf 9003002017000365523092) (lf 3244321)) (node (node (lf 1140957193) (lf 7674593206973476683784) (lf 1140957193) (lf 1140957193)) (lf 12819194011) (lf 15369789603) (lf 3391851)) (node (node (lf 1286173) (lf 8191029990041315360788) (lf 1286173) (lf 1286173)) (lf 11953868501719538221060) (lf 17114718415) (lf 139651399532616)) (node (node (lf 125355869642884) (lf 12348882976) (lf 125355869642884) (lf 125355869642884)) (lf 14631420107) (lf 25502253148) (lf 116561118134336))) (node (node (node (lf 4630585349) (lf 1103512761730449446) (lf 4630585349) (lf 4630585349)) (node (lf 864788446912544912) (lf 936856481612562500) (lf 864788446912544912) (lf 864788446912544912)) (lf 16711885013) (lf 3506485)) (node (node (lf 1204243) (lf 7969876220142187741192) (lf 1204243) (lf 1204243)) (lf 69823350956079) (lf 1099008066820014244) (lf 3449251)) (node (node (lf 2214846491) (lf 7231862348601457147924) (lf 2214846491) (lf 2214846491)) (lf 12027736546106405347394) (lf 811091) (lf 100066027552796)) (node (node (lf 7046832167) (lf 101166076461092) (lf 7046832167) (lf 7046832167)) (lf 14966989007) (lf 140204243271870) (lf 119860995244116))) (node (node (node (lf 7231862348606289805445) (lf 134706147213416) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11437512780695877238806) (lf 6241869909) (lf 3211591)) (node (node (lf 1220629) (lf 6493920523659648335884) (lf 1220629) (lf 1220629)) (lf 17114325151) (lf 135805189808295) (lf 3441023)) (node (node (lf 10625612834976808796176) (lf 855765300040679444) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 57730333745223) (lf 2007269) (lf 9371972895929856196636)) (node (node (lf 26941055082509) (lf 891813892429758502) (lf 26941055082509) (lf 26941055082509)) (lf 1712335) (lf 3260681) (lf 9150611997831264501844))) (node (node (node (lf 95118293082253) (lf 828744803935240200) (lf 95118293082253) (lf 95118293082253)) (lf 9076626847213796245654) (lf 17114587295) (lf 3539285)) (node (node (lf 12215050386) (lf 882782497342226444) (lf 12215050386) (lf 12215050386)) (lf 4765294659) (lf 1630363545496207402) (lf 136350985551916)) (node (node (lf 12013887651) (lf 738672809240461334) (lf 12013887651) (lf 12013887651)) (lf 110514274869385) (lf 17114783975) (lf 9371900847131911159852)) (node (node (lf 8707709974640019669132) (lf 891813893100847152) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 48933972369429) (lf 3277077) (lf 1103489670241091596)))) (node (node (node (node (lf 1161964990027153412) (lf 1103473179177041956) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 12819226791) (lf 108864000032838) (lf 12819226791) (lf 12819226791)) (lf 5973270551) (lf 3260711)) (node (node (lf 2214731785) (lf 7305676339897124077576) (lf 2214731785) (lf 2214731785)) (lf 104466222497946) (lf 1876069) (lf 3285391)) (node (node (lf 18143888187405) (lf 7305604288900155785236) (lf 18143888187405) (lf 18143888187405)) (lf 125908377182403) (lf 16040960209) (lf 1884262)) (node (node (lf 100617059360931) (lf 6494001601647080685604) (lf 100617059360931) (lf 100617059360931)) (lf 5436465227) (lf 1941725) (lf 9371900858127027437632))) (node (node (node (lf 2483200005) (lf 134704671424600) (lf 2483200005) (lf 2483200005)) (node (lf 1499315) (lf 936857581124190278) (lf 1499315) (lf 1499315)) (lf 52232909840411) (lf 3277119)) (node (node (lf 5570207763) (lf 891787499989942280) (lf 5570207763) (lf 5570207763)) (lf 12953575607) (lf 57731273252903) (lf 3187075)) (node (node (lf 2080595991) (lf 828753600833699860) (lf 2080595991) (lf 2080595991)) (lf 1035941177416278210) (lf 2023669) (lf 105563585773596)) (node (node (lf 7046733833) (lf 7305793448880598712356) (lf 7046733833) (lf 7046733833)) (lf 16040714443) (lf 3162371) (lf 139652204838996))) (node (node (node (lf 109960827576452) (lf 5682263782215928414216) (lf 109960827576452) (lf 109960827576452)) (lf 105015777091735) (lf 14832853205) (lf 3490121)) (node (node (lf 117108525670533) (lf 7305577262904345001996) (lf 117108525670533) (lf 117108525670533)) (lf 1581121) (lf 1108012517094375590) (lf 100066027552796)) (node (node (lf 1297071879269613584) (lf 891794097059708948) (lf 1297071879269613584) (lf 1297071879269613584)) (lf 57729796874309) (lf 8121147495) (lf 9371765739143089799212)) (node (node (lf 97318390292621) (lf 999900283486847014) (lf 97318390292621) (lf 97318390292621)) (lf 1712273) (lf 3244301) (lf 9372063008604333998182))) (node (node (node (lf 94568470151309) (lf 891787497707929608) (lf 94568470151309) (lf 94568470151309)) (lf 12886417590) (lf 14967054545) (lf 3440987)) (node (node (lf 1270031589472165906) (lf 828753600296828940) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 13356277955) (lf 892973) (lf 125356540198966)) (node (node (lf 6778298403) (lf 882787997316579350) (lf 6778298403) (lf 6778298403)) (lf 119311039013061) (lf 2039929) (lf 109963377180726)) (node (node (lf 3288719399) (lf 7305793455477668479024) (lf 3288719399) (lf 3288719399)) (lf 48933972254741) (lf 3227927) (lf 1103512759985618956)))) (node (node (node (node (lf 1335443) (lf 1103489671851704356) (lf 1335443) (lf 1335443)) (node (lf 4362477615) (lf 114361558171728) (lf 4362477615) (lf 4362477615)) (lf 12618104422856315781190) (lf 3309867)) (node (node (lf 5436219409) (lf 882806691161735176) (lf 5436219409) (lf 5436219409)) (lf 1548461) (lf 13134550210374361710628) (lf 3359091)) (node (node (lf 103914386186389) (lf 747678904554356756) (lf 103914386186389) (lf 103914386186389)) (lf 1026937276696404162) (lf 15973843152) (lf 126458065109076)) (node (node (lf 126455515504802) (lf 828755800930730020) (lf 126455515504802) (lf 126455515504802)) (lf 5302214727) (lf 2089087) (lf 125357748158536))) (node (node (node (lf 11074084997) (lf 1103496271069052996) (lf 11074084997) (lf 11074084997)) (node (lf 1466515) (lf 972891875701358672) (lf 1466515) (lf 1466515)) (lf 122610245066955) (lf 3440961)) (node (node (lf 12013707411) (lf 972852293282758664) (lf 12013707411) (lf 12013707411)) (lf 106115691372703) (lf 108203214782563847118798886) (lf 3416479)) (node (node (lf 6375596055) (lf 765693307493105684) (lf 6375596055) (lf 6375596055)) (lf 1646665) (lf 2023651) (lf 8486403079600620503068)) (node (node (lf 1400875) (lf 891802893152731172) (lf 1400875) (lf 1400875)) (lf 1712209) (lf 3260675) (lf 139652607492186))) (node (node (node (lf 109960827576452) (lf 7231790284410349322248) (lf 109960827576452) (lf 109960827576452)) (lf 105015642841239) (lf 14832803997) (lf 3178833)) (node (node (lf 116558232961156) (lf 8191020978444014092300) (lf 116558232961156) (lf 116558232961156)) (lf 106115691389105) (lf 8121032807) (lf 116558702215196)) (node (node (lf 2886000675) (lf 936830093333495828) (lf 2886000675) (lf 2886000675)) (lf 57729259970569) (lf 1040503) (lf 116559775957036)) (node (node (lf 97318390243469) (lf 7969876236634862157862) (lf 97318390243469) (lf 97318390243469)) (lf 679955) (lf 3162383) (lf 1103496267042521096))) (node (node (node (lf 1302673) (lf 828752500516749320) (lf 1302673) (lf 1302673)) (lf 136352328261814) (lf 14899970256) (lf 3375461)) (node (node (lf 10671595675) (lf 7674728317161321299980) (lf 10671595675) (lf 10671595675)) (lf 13624729795) (lf 15906676909) (lf 126456722931776)) (node (node (lf 6778363941) (lf 891797393312579610) (lf 6778363941) (lf 6778363941)) (lf 972891882211819716) (lf 206716307046488) (lf 125356540198966)) (node (node (lf 4228243499) (lf 891809490222497840) (lf 4228243499) (lf 4228243499)) (lf 12544200348022960848916) (lf 3162395) (lf 1103496267847827476)))) (node (node (node (node (lf 1089541) (lf 1103512761596231716) (lf 1089541) (lf 1089541)) (node (lf 12953460911) (lf 7674737355146901635140) (lf 12953460911) (lf 12953460911)) (lf 8120901717) (lf 3375413)) (node (node (lf 11879456905) (lf 999900281473581064) (lf 11879456905) (lf 11879456905)) (lf 12684992669) (lf 1099008066820260036) (lf 3252619)) (node (node (lf 990895282651873420) (lf 999880487445200916) (lf 990895282651873420) (lf 990895282651873420)) (lf 1026937276495052932) (lf 15839396016) (lf 139653412798566)) (node (node (lf 3288653861) (lf 882806693040783396) (lf 3288653861) (lf 3288653861)) (lf 7449731143) (lf 1720444884563509310) (lf 9150539933640156676168))) (node (node (node (lf 13221601413) (lf 134703462809670) (lf 13221601413) (lf 13221601413)) (lf 20669825044) (lf 999920078253867162) (lf 3195205)) (node (node (lf 14161207443) (lf 666609712812425228) (lf 14161207443) (lf 14161207443)) (lf 12819292335) (lf 127008828350631) (lf 3539325)) (node (node (lf 14966579355) (lf 936849887495585812) (lf 14966579355) (lf 14966579355)) (lf 40136939708425) (lf 1859763) (lf 125354795368476)) (node (node (lf 95669055742114) (lf 828759099599880230) (lf 95669055742114) (lf 95669055742114)) (lf 1513254010252492816) (lf 3383707) (lf 136354877866086))) (node (node (node (lf 1206980094371930116) (lf 7969660047360073564168) (lf 1206980094371930116) (lf 1206980094371930116)) (lf 135801968320663) (lf 14967070927) (lf 3342673)) (node (node (lf 1252030385236402194) (lf 7231817308207136849932) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 106115624304816) (lf 7047258185) (lf 139648446742556)) (node (node (lf 15235063971) (lf 7969687076654419230742) (lf 15235063971) (lf 15235063971)) (lf 57730333745161) (lf 974903) (lf 136350985551916)) (node (node (lf 6936768500368374268044) (lf 999890383721447462) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14698569923) (lf 3293455) (lf 1103466580496564236))) (node (node (node (lf 1695903) (lf 6494001586253917896712) (lf 1695903) (lf 1695903)) (lf 12685041819) (lf 827491) (lf 3506533)) (node (node (lf 10671579283) (lf 936825695286984716) (lf 10671579283) (lf 10671579283)) (lf 15235375299) (lf 13503584176538181550126) (lf 116561655005256)) (node (node (lf 125355869642914) (lf 101165405372442) (lf 125355869642914) (lf 125355869642914)) (lf 1663051) (lf 1121531563521802424) (lf 9371900852629469298742)) (node (node (lf 7449600047) (lf 936853188446388286) (lf 7449600047) (lf 7449600047)) (lf 119311307415701) (lf 3293467) (lf 134700241584150))))) (node (node (node (node (node (lf 286739) (lf 134703730999328) (lf 286739) (lf 286739)) (node (lf 11745452199) (lf 107764488405060) (lf 11745452199) (lf 11745452199)) (lf 9003002018649834291348) (lf 3277089)) (node (node (lf 2214731789) (lf 7969741112153366380552) (lf 2214731789) (lf 2214731789)) (lf 12013887643) (lf 15504007363) (lf 3441003)) (node (node (lf 18143888236565) (lf 675621314945531924) (lf 18143888236565) (lf 18143888236565)) (lf 11953940559313576148996) (lf 17114718383) (lf 1736788)) (node (node (lf 1368103) (lf 891820483057057824) (lf 1368103) (lf 1368103)) (lf 14631395522) (lf 2007277) (lf 119859653066816))) (node (node (node (lf 1409392645) (lf 134701583761450) (lf 1409392645) (lf 1409392645)) (node (lf 1466419) (lf 972885278631592004) (lf 1466419) (lf 1466419)) (lf 16711885001) (lf 3522869)) (node (node (lf 1543675923) (lf 882780300735184904) (lf 1543675923) (lf 1543675923)) (lf 69823350956063) (lf 1892455) (lf 3473785)) (node (node (lf 2214846487) (lf 7305649324896429572116) (lf 2214846487) (lf 2214846487)) (lf 127007083520195) (lf 811059) (lf 8412535038512355262492)) (node (node (lf 7046750217) (lf 1071957877390688292) (lf 7046750217) (lf 7046750217)) (lf 16040730831) (lf 140204243140798) (lf 125358553464916))) (node (node (node (lf 1122313) (lf 5460866824533992112136) (lf 1122313) (lf 1122313)) (lf 105015777091763) (lf 6241869853) (lf 3227975)) (node (node (lf 1946329107) (lf 828743704692031500) (lf 1946329107) (lf 1946329107)) (lf 140200551833775) (lf 1108016365720846534) (lf 3473791)) (node (node (lf 1297054836638056464) (lf 7674728321559367811092) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 48933166964745) (lf 2007253) (lf 100067101294636)) (node (node (lf 11068532859376786292772) (lf 909828290939273254) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 1712329) (lf 3326217) (lf 9371981933915436531796))) (node (node (node (lf 774704907479523460) (lf 7305586267904576503816) (lf 774704907479523460) (lf 774704907479523460)) (lf 9076653869361651826838) (lf 1144036915530023070) (lf 3424599)) (node (node (lf 12215107735) (lf 891789696731185164) (lf 12215107735) (lf 12215107735)) (lf 5033730115) (lf 1630362445313294378) (lf 139649520484396)) (node (node (lf 15235113123) (lf 828753600967917590) (lf 15235113123) (lf 15235113123)) (lf 119311039013063) (lf 17114783927) (lf 9371927868729675431980)) (node (node (lf 8707709976289488437388) (lf 909828291610361904) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 46734814781461) (lf 3326229) (lf 1103492968776024076)))) (node (node (node (node (lf 1204357) (lf 1103475378200330276) (lf 1204357) (lf 1204357)) (node (lf 16040452263) (lf 1071965575314260038) (lf 16040452263) (lf 16040452263)) (lf 5570617367) (lf 3309863)) (node (node (lf 5435957257) (lf 828759097586614280) (lf 5435957257) (lf 5435957257)) (lf 103366039781530) (lf 57731139018789) (lf 3309935)) (node (node (lf 51129505521677) (lf 7674539170375017906196) (lf 51129505521677) (lf 51129505521677)) (lf 125908377215173) (lf 16040960177) (lf 2031736)) (node (node (lf 127005875298467) (lf 828753601907441700) (lf 127005875298467) (lf 127005875298467)) (lf 5436465223) (lf 1941693) (lf 8486529200181396406336))) (node (node (node (lf 4630683653) (lf 16443179112) (lf 4630683653) (lf 4630683653)) (node (lf 12282388643) (lf 972886378143219782) (lf 12282388643) (lf 12282388643)) (lf 12765570287955625000986) (lf 3309887)) (node (node (lf 1812127763) (lf 8781541966586139164680) (lf 1812127763) (lf 1812127763)) (lf 12953575599) (lf 61029808365639) (lf 3219847)) (node (node (lf 4228112411) (lf 7305658332095684329492) (lf 4228112411) (lf 4228112411)) (lf 126457260597442) (lf 2007267) (lf 109961632350236)) (node (node (lf 7046832137) (lf 7674728330355460833316) (lf 7046832137) (lf 7046832137)) (lf 14966972615) (lf 3187075) (lf 125358956118106))) (node (node (node (lf 109960827576452) (lf 6051198663690790535176) (lf 109960827576452) (lf 109960827576452)) (lf 101717107859607) (lf 14832853149) (lf 3162443)) (node (node (lf 85771907383428) (lf 7453151215494289850380) (lf 85771907383428) (lf 85771907383428)) (lf 35738356162593) (lf 1108016365720617126) (lf 105563585773596)) (node (node (lf 1335331) (lf 8191264177221939052564) (lf 1335331) (lf 1335331)) (lf 44535120437257) (lf 991351) (lf 8412580083304722071596)) (node (node (lf 103915460059301) (lf 101166210678822) (lf 103915460059301) (lf 103915460059301)) (lf 696403) (lf 3260685) (lf 1103472077786349576))) (node (node (node (lf 385041) (lf 74773770272776) (lf 385041) (lf 385041)) (lf 136352328261814) (lf 14832836817) (lf 3490139)) (node (node (lf 10404368998033204142098) (lf 891813890684928012) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 13624713411) (lf 7315693613) (lf 136351656640566)) (node (node (lf 368677) (lf 891795196571336726) (lf 368677) (lf 368677)) (lf 114912455598217) (lf 1693419988264484952) (lf 9371846809433940754486)) (node (node (lf 4228259887) (lf 7674728336952530599984) (lf 4228259887) (lf 4228259887)) (lf 51132995510293) (lf 3277079) (lf 1103472078591655956)))) (node (node (node (node (lf 1597587) (lf 1103492970386636836) (lf 1597587) (lf 1597587)) (node (lf 4362477613) (lf 118759604682840) (lf 4362477613) (lf 4362477613)) (lf 12618104422856315781142) (lf 3440941)) (node (node (lf 9731940489) (lf 891813890416492552) (lf 9731940489) (lf 9731940489)) (lf 1548445) (lf 13134568224772871192612) (lf 3391859)) (node (node (lf 846763051944411276) (lf 882786895388737556) (lf 846763051944411276) (lf 846763051944411276)) (lf 954873085387358340) (lf 15973843120) (lf 136353669906516)) (node (node (lf 126456052375714) (lf 828759099465662500) (lf 126456052375714) (lf 126456052375714)) (lf 6375989323) (lf 69826438225983) (lf 136352864600136))) (node (node (node (lf 13221568645) (lf 1103500669115629636) (lf 13221568645) (lf 13221568645)) (lf 20669939748) (lf 122610245066907) (lf 3522881)) (node (node (lf 14161191059) (lf 999873891047030792) (lf 14161191059) (lf 14161191059)) (lf 140200686117047) (lf 108203214755541699262988326) (lf 3441021)) (node (node (lf 6375858207) (lf 855785094202769428) (lf 6375858207) (lf 6375858207)) (lf 44535120453701) (lf 2023635) (lf 9150485866255372320796)) (node (node (lf 1342097980676988962) (lf 936838889426518052) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 1513254010252492816) (lf 3318163) (lf 126459138850916))) (node (node (node (lf 1155085) (lf 7305577260705321746440) (lf 1155085) (lf 1155085)) (lf 100617327796375) (lf 1826911) (lf 3211601)) (node (node (lf 954848892909928580) (lf 666609717644263436) (lf 954848892909928580) (lf 954848892909928580)) (lf 106115557171377) (lf 7047274569) (lf 125354795368476)) (node (node (lf 11208532131) (lf 972858890352525332) (lf 11208532131) (lf 11208532131)) (lf 57730333810761) (lf 8523800631) (lf 119858310889516)) (node (node (lf 130304007577741) (lf 882796793409601574) (lf 130304007577741) (lf 130304007577741)) (lf 14698586323) (lf 3211535) (lf 1103500665089097736))) (node (node (node (lf 1433745) (lf 7231862342004387381256) (lf 1433745) (lf 1433745)) (lf 16644571321) (lf 14899937488) (lf 3391845)) (node (node (lf 10537361555) (lf 882782499758440460) (lf 10537361555) (lf 10537361555)) (lf 14161600707) (lf 1957999) (lf 136352327729216)) (node (node (lf 125905692565667) (lf 936833390257373210) (lf 125905692565667) (lf 125905692565667)) (lf 936859236700815496) (lf 136905775325369) (lf 136351656640566)) (node (node (lf 7449468971) (lf 936845486496284720) (lf 7449468971) (lf 7449468971)) (lf 12544200349672429617172) (lf 3195163) (lf 1103500665894404116)))) (node (node (node (node (lf 872488965) (lf 134702523793446) (lf 872488965) (lf 872488965)) (node (lf 12953460909) (lf 7969885260326791331908) (lf 12953460909) (lf 12953460909)) (lf 8120901705) (lf 3391797)) (node (node (lf 14026940553) (lf 101164197412872) (lf 14026940553) (lf 14026940553)) (lf 1564735) (lf 1099008066820260004) (lf 3375481)) (node (node (lf 8117414155484147122316) (lf 81370840039444) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1026937276696404100) (lf 974947) (lf 6715389547731715719196)) (node (node (lf 2617548809) (lf 909828290805055524) (lf 2617548809) (lf 2617548809)) (lf 7449862223) (lf 140204310257855) (lf 9371900862525073948744))) (node (node (node (lf 11074183301) (lf 1103512763877933126) (lf 11074183301) (lf 11074183301)) (lf 1499191) (lf 999920078253801626) (lf 3227973)) (node (node (lf 12013756563) (lf 6051198665889813790732) (lf 12013756563) (lf 12013756563)) (lf 12819292319) (lf 135805726941383) (lf 3359103)) (node (node (lf 12819095703) (lf 999900282278887444) (lf 12819095703) (lf 12819095703)) (lf 48933703852103) (lf 1728691) (lf 126454307012636)) (node (node (lf 1417261) (lf 792724800862027814) (lf 1417261) (lf 1417261)) (lf 184723389874192) (lf 3178761) (lf 139654620758136))) (node (node (node (lf 1206988890464952324) (lf 8191020976244990836744) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 7010591510958326464662) (lf 17114587355) (lf 3391829)) (node (node (lf 100615985488019) (lf 7305604284502109274124) (lf 100615985488019) (lf 100615985488019)) (lf 106115624272048) (lf 8121032777) (lf 1409068)) (node (node (lf 11476983971) (lf 82470351667222) (lf 11476983971) (lf 11476983971)) (lf 99135754527527676485877828) (lf 17114800375) (lf 139649520484396)) (node (node (lf 8707709976289488486564) (lf 101166479114282) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14698569875) (lf 3326223) (lf 134699569905676))) (node (node (node (lf 1695919) (lf 828753600028393480) (lf 1695919) (lf 1695919)) (lf 12684976283) (lf 843875) (lf 3539301)) (node (node (lf 14698143899) (lf 5682272796012252938260) (lf 14698143899) (lf 14698143899)) (lf 8338874188302428700867) (lf 17114718439) (lf 125357748158536)) (node (node (lf 1026915284114751620) (lf 101166210138144) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1486237360290619458) (lf 1121531563521802424) (lf 9371972910223507357750)) (node (node (lf 11879702699) (lf 104465953521726) (lf 11879702699) (lf 11879702699)) (lf 9003002018649834406084) (lf 3522845) (lf 134701180551200))))))
set_option maxRecDepth 524288 in
private def p21485 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x129c1994b038b42119a533c5b90c391b0601a804a8d7b0b9419246bb806201a20f0c3c70a3907760f0858f03b91ae62d08211059519a653284968a5719a429546b58076026c03446b380b62c0c2e746af813601aa356c2ed06350bce17982f10a811a961c983b884cf02c4071425f84be14e4133460f8c1e0c9234ec08f16351a661c883bc8d27049c5a34691871e2c42347c03f02f51a361ac8a668b03150c2c046798d4a1a62333c6a50ccd19ce35286788c9f1ad435945b38d3a16ca2f1c69d0bc5175635685d48b5b1ab42d646398d5a193a31bc6390c6d189e31c86268c3318e430c46138c72184a2ffc6390bfd19be339866e8cd319cc33446638ce6198a326c6730c991a2634986888d031a4c340467b8d2619ea2dcc6c10b711a0e36086828c6318c4348465d8c621972320c6310c8119c6338868e8c0f1a3430345b18d5e16c231ec6af0c79161635e85848d6f1aec2c246b38d66161234dc6b90b091a5635b85848a571a6c29545b98d2a14aa006c5b9001916d62da800c8b6716cc00645b18b6200322d6c5ad00192d4609781f505512afe0578abe8233049408c457f8a8615fa24fc545093d10062a38400893b151424e44a58a8a1292250c5450941128e2a284a2880f151c20344038a8e100a1ffc54707fd10162a384048af7150c2bd457d8a8615f25a7c5610af1298617a8a6094a700d45294b4d84222b5208cc0a9020e03b208bc1190b22045a10cc2cf0431170e2e1869d0c0a051a5a5c65507752d2601c80ce8c5f19c431745f58d5a17d25a3c0a701b92d1600b831c968704f45984b4182e6291259fc01906392cf60ab8180967701d403c8466948f155c5234b398416142a59bc035009d176e1d2851880e7176c0394abb80622aea59ac03514e52cce05083a301012cc60508b2f874a0202596c01100952b26564805e80ab00dc02a45e58d1a17922f6c3b308e9176603985d90d3a17b458680dc96570b3c0a24b298c8616fa593c3a708e92c960508b228ca31abc3284b2383fe0202590c22101012c7e04c8b1d8402020258dc34f076d1cae167872a96330e942334b178766119a58ac3a107092c4e1c682eb16230d0c19245df8bbe01ca587c59705552c3611f819296172b3c32c45d58baa01ca584c35b07791a5e35a86970a552c1e17683fd062d2c1610f82dc96071a343038146960300941aa80488c5b1a3431646158ce2185257fc0b115f52bf6102850a95f70504071463f8d3a18fa57cc15903c5192e318864a95932b240394af782b205ea2ebc5d700e5294603983bd14a2175257ac2050a292b060ab8ac081c304fc0704af3810a016c0248af1959e1732169c21705a52bbe32e86310ba52bb61d18aeb85da0caa2e8c6150ce21742574c09903aa0892565c09903aa2b2a573c20103252b962b88ae38b0a1a8435a86b28c231a4c3084ae18162039256fc20115552b762a585708cd71ad433546a38d4a1a8a2eec5dd00e52b6e1e3847895b31064239465f8d6a197a56bc4d114891afe36086bf154117862f086af0b812b561d38080849b04fc1264ad382aa12c40c5460b8d3a182a568c605159f1a742e14acd953a15c22e5c6af0b95291e2958585148e1a522dec5bd0b392b2e01d80669593175435685c88c93176403946478d3a191a307c60f0ce21922563c03300952b161d080808c37186c0394ac38d3a17b230dc5db0bde03722dbc5b70c3517a635685e8955f01cc55785be9583083412581928bf71a342fd4abf825a03722fbc6af0bed190e3568642957b01d411245af80e617542d78601028d2aee04b804a957317a435685be956f180c55ac6af0bc12ace2db860e8d0b1ad4342424d849a03820c2c60f00e616dc2ee417d82fa00440c24ab186e20142557c6ad0ba92ab61068aab82ae064a554c54b0b3628fc2b74aa785da0cba552c013003205ea526c037149916f635f85bd0d631ac42c24a438a96290a551c4ff0b4905860b081630a8116ee1f986630ae616ec3544aa18a96167254fc239153b1a8430fc6b50c3d2a6e3508572953319541dc4a978ac6150c135857c952b057400d4a9382b205fe01d817e94c7155c2ce46298d8218a2310c58514c61882121c2290312090a34cc6990a55198635286609523157c2d24a8f88c62a12546c2d50a352a2e2c782dc8af3150c2bc4a8985160a3411981bc8917122c2a04a878d4a1882542c223043a0202245c015002e122a541c167041606f2540c207037929fe29a852f084a15e253ec3cf07e129ee0078017062d29e6145828f02b229de10481bc94eb0acc1454a73813a012a538c0b5019d29be1d482f5071129b63d584db0f4d29ae53588b1068222aa535ca6711660d144544a69852a0a3a533c357067e22b22f7c68d0bdd29962c2867914c71a9435b415d82b605742a04a6187520caa52fc5150a3a081452ec3b3010115fe2b0857e94b70e341dd404d86e2013252cc0b101a11606213858094af150c2c04a558a86157c2be4a53813a013a528c6ad0ca9293e235859287030bbc1c04a4d813e0dbc026438187420e02525c3a306d20caa524c58505a21acc35a8632948f1b043584a458ae2124c33bc6a107931ad433b43c187820f240404a438ae229062cd8a3f8d3e28f636086be947703040814a398aa215ca1ecc3d907b6006a51bc5730a4608da0d8c1890361) (ReplayFast.packedGroup 6 0x3a2676c201032933ae0f7809514a133a60e6803d00cd339e029805100f23396009832a99c711141e883f099c3166451f857296c7009c5b14cdf828e1936326860899bb10e40814cdb88de164a66cc17b0945335e0db86151879334627e82d519a133565fb8380944328841a783551459334e086808700b933462ca82ca97ef2fdc18b4ccf804e042c0654ccd8bc617e25b1c10d16c525d6013808712e9332e29d8404977f0d045df4cc9838a017a510ca1d06b62882663c4f118c9331635385748c9b19741dd435f8c9a0d7a661c627047933062a78572953f2a7c2b84cbf868a0d444504cbd90ba0d14430495786920d1c4ab4cbb9976287c1ae8a2099770d4c1aa8a2e99730cf41a48347144d32de1a38349068628d265ac8ad0672229a659c12702952d2e2ea8b4a996332c41ac835b145d32c6515835d14592efe19d88a2912311f427584929113120424f46a991222222326c64d0d51133e5df85be8997133c29a84ca96b70cf45014975821a2d6a46fc8df12ea042c47348df821a041c46f4bfd8a8a2ff2657c54b0b3132b6175837e99571a84654c61f046d2d6e02e8b5b0195329e64f8896994b21841a0885699370a5c64d4ca389e2127224cc4ef0931328614c821f05c1327e1a1834f1401076e11481da96530b945944c9d98a208da531c2a314c61b2616886370d9122460ce88909937113c07d811a90e706944394c998566325e14982dc992b068c0cf8996992712042664c478b16311a648c04b0022064a154c1290551323e0de822d191b0a541454c8b8272038a63fc03118fd2ac601b8ab08807004c00c83d90805322603c80770b42142a610c5670b4903b60b08192800f070464480ed0002001c6104c898bfa17ec30a85cf036e000c02d4b0f885a03ca09bc13703fa2c3a610c1eb1841321e17780410035321621c8a6e990707cc0c54c8180820c6418e83fd06f131fe04b804e98fb0eb463dc2fd070531e634d868909c531de071826898130a4c6044c758dae03243894c738abe15e2638c2930b2531be27f85650b4531b60198050892311f42484c4b8a42148c6254c6b88a611d2634c567056e169a633c54b0add0f9e29283e7092d2df62c7858d023a2df408d4c6589021272631c30b0622006a5a2c00f1689318643f89c3067a271262fc9bb138e13844e84aa38aca2a8a24cc171093131762af857a98b715842bd4c598cc60fc208fc0d5023d315e11c86270d5615ca62ac42307fd314e2498c518cf6188a627c229047104460888584989b11f42494c4b87e6312611c86658c4e1992623cbb303c92386086810711c12fe65fc83f0988b081c0af819498872c0455c80dc9883080461d416582ca059c2a04c3f8a82059c1474c3d83d6177261dc157032930e6357829d00d130de0d789ce986b00e4619c099039a01aa618c5530b3530be1c0846f087930b61d88330985707fc0de4c2991e2009c4a046bf8d7e1a7a33bc6770ae1309e23e84968afb09b42be4c25803e0172611c42d06fd30860e0805b0ba206da60fc2030449179601785e4841308240404c1d8702233a60dc20d032517861a983ed0bc2012260cc0a7015e22ea2f0c5e10195305e279806a982b010c00d4c13890e30462b48540981f0e742548324981b04e405c80e89817139414f81b505113026156822d0511301e23d8492980b11442c94c0388a20ffa06cc5630af5034e06c800f01a5300629d849c8bff11741c141118bfe04425ffc4f10a392ff62788592863f0a742798592862b0c54009831e97f715e429a849e97f3198c35b4bf7889a0f5c2004bf587ae10125f9c30f080d139e34d868909cd0bc629d849f093a010c178831697e314a411c45bb883a16ea5f7c29f05152fb62278bda97d7152c2b94be9860e18f432b4be7890a120c00d4be587ae10ea5f1c53708752c8610d8b2097c315145efc2950b252f765ec85a897b703ec21e4bd98a0e14145ebc08117ab0f3423a4bd38a0e02025e8c41d17912f3e571856e979b087c28c4bcb82b206f25e4cae30ae52f1e2cf828a978b0e945e1c3cd01012f0623e84e6977f0e642ea4bbd801e05ea5ddc2ed06c60caa5dcc03d00d12ede0138087176a1a4c2f485c8976b043402d42a983de0b3c1544bb38a8a06025d8c1ef059e177431782a8975f114c0904b29804a0cf41928b2900912eb621b8a3a975715040ae801b0906060a5d4c133048203725d3c08b0056017a5d2c03d00d52e8e1b980529743143c2c94b9f827e038a25cc4b9097e15025cec58f0a29115622a859297370be417b854097330bcc18b4b9787460cb20ebc1d700d52e5628285a297270dac0274b91872217525c7c13f01012e3616b85929717007c1a78b8980922bc6578805c970f0d645c2c0491707171c32e83bc970305040744b7f8212051a5bec03900d52dee1268b79801e012a5bbc20504492dd62e1804896e7144c2c94b7183ee19225b7c03900d12da604c803b16d12db6158808096d7080c0a18b3096d307540354b67828629725b2c043062d2d3609f8b4c96c7051c5b0c05d0b96180a5afc3af066529761088a5c96bb0ebc1984b5b8bc617325acc13f04cd2d5e1768b55875e0caa583c041160d18ce1d1832a83b708dc30f863305a107660ed81d90b252d4e1768316968f150c2c945e587da032a2dac5e50b692c6e17683329623)) (q (ReplayFast.packedGroup 6 0x8f420c842102ea1bfa68cc0c91a2b1eec66cc17504792f063af8ad90c9e1a8435b86630b0a189c064875915ba08f411c848f1b0d2b662758d368e8b006400987448f1b01fc03c8cd88d1711fc27c84e289cf0f1c28a416782220df40da8ad902ce139c2218d151a321a2a08fcad91a4a34a408f468b8b061d543d387ab08fa2f040ba86870d1619cc30c8493038e1364109878c9a33044427384431a2a112468c8d309a2b150c6388d149a631d04298c29701f610f429885929a330df40da81111a52349456c816709ce110c2248d1917821a1c6948d2515b2110c08f8a378d462a1c224872102ea28dc1f5823c9a33047c39e44e789ce044456c8167036a0df46b844e79a32139c0888ad902ce06d41be844b18e214c421e80fb1a621cf2273c11115b2059c0da837d019234c469b84e69a830a4c11682ad05151bfe23883c70dfd34de2768758823f0a5c07d811e9a33044468acd151a320e0c00c8d23837a07fc69b4d1980fe33661128d4297af0e8423a4ad9802a005c69141679a4a059c00c874585fa0bbc66c416782ce006a088c11108860a5456c8d471a960b0c3a24ad99a820a540888443168e0df45eb8d8d0f161eac3c2829508862d1c2c187ad1afe14cc2a282890f4e0a7c23e8ad90d421aac342863709c60b4427b82130a32077c35a81e297af3504088837d036a0a542218b470f161eac14a8443168e1eb46bf85450f4e2f0434386a315b329b456e478d83c21e423c5c4490da5044614a8d411ad6363c0888b4708660a34147853d046608b43c5878d14d62c840408d8903c51e366c78d8d05951e2e03a807d0706004c177806903ca12740c04111852a35046b58d8f15b2350408882951ad636346b6837d17ae1e346bf852d0a5e15143c48c7909ee13e4263878a97af0a541be8d7f0a661514144829f0f4e13ac63c8a4909ee084c28b4111852a35046b58d8f02222b6668782c50e8b112c6a28bd682233504088844b1afe15146c2874115b21482088c2951ad6112c6bf8d190a8a03ac07f80c90b761d1408880571b22078a6adcc4b1ab5364623a83a11641363e03b807f04360e0c0f1801300d1363610f8d8b83be078c01d80691b13026c28e4d878a520fd23a2c4eb0f7114862c286b70c9e2f2431386630d4214842a58575146e0fc424787449b0b13ac39e4bf1969e10645f84d6b9ad615146bf4d83870636061d083ad0a2935866b083829aff112c5ef4d438742350a6bec3df020210f26bdc173180d35e61598d470b4e10cc53ac53914e935de1d083829aeb0b046b9c5670b4d35ae0da837d1ad635c669887a69ad70a546b5844b168d35ae0da837d1a6206d46a0837d08962b646b580c90e7935ae3dc8c4b0ae61a841e78d6a9adf08b46094d6d85ea0ea41c14d6b8cbe0fcc064868517821cf26b4c375006e0de26a0c44f01f63502687cd0f0b4d299623e84eb14ca124a655c229195531e623e84eb18f116f62aa84590b79349e00d80cf1a4d359e03e82ca9acb005c00980d4978313ac5e0459b84ee20422abc5570546166a6b1cb210a31355e23f854d0d2e355a6b0c2fd05de12720b3c16702b2127a69fcd3f0d89357e1148a67189d357609c80b90205356e2b98d598d42187c32f8bf09aaf1a842b84d558902354e2b084c69aa3187411b4d4f81921b72535c55f17291a36535868c9a8b35145ca46cf81921b3a6a6c0430301352e1628d469683136c5a04d49802606026a3c5a71a8b14b42c94d43875a14622ddc3cf0b751afe35f857289670c8c2594d41887a14c45ef45bb8a9e16ea69fc6a315b9139e2c284e70c4e149c11c4d3d950e08e233cc2290cf21a1a69dc64f0d422b7269cc3f70cca08f269bc20b0a2d34d62af85a69a6702cc06b4d3189d634c25f8cbf107e534c623e84e6822303240884d2f8a962f22571cae30ae9333e2a78bc8800f07bc00346b3810e1aca5b1c08716c5311e2c38c46999302340a34cb7876a32da65dc0a9199d32e60148cc8992308046484bbf86922efa587ccb9197504c60988b0e982f026c60b4d2d811601725dac02717692e2e0458b8a836f07d40db469981261a62569c1f715a52bce00f8af298ab114462a4d1f889e347a67ac44d19e933c61c68cf09a5704f466e4ce9813233a2669c02719a5309e2758c26991702e464546b982861ae261cc09b1871075e04d81d694eb0a4c53a4bad827a2eb2694cd151a4a01aa693c2ef08092f6e1c2838305f62f6a692c0110026348e0de807f070534862c685a30b5214dc142843c9a3f03ec21f4d1d8b1e163468dc0fb1a3310f429f828e9a2f163423a4d1580ee01e40de80190705344e1d9820b010134461d78bba9a1f14e41444cf581f633d2686c3d71805342e15b8c209a13134c0b884ef180d341e10081989a0b005400781809a07055c0cb4ab995720122641c1551905340601f80d68e77111439d4cff9422286c27089de8e77112439d4cfd88a210023e6c5590a9e15543e647118e22111438447118e22111c36a4cfb814211da65bc343144132c62b48481098d29ae6588a6a94f30a3c0e58a788d1b32c4459868d11691cce3cd80c90e6532c665b8cb094bb025c52e4cf986e631fa35dc0970d7529660198a5899ef112c67ac3d7087933ce244801a99e30b9c1bf4a8182be2a02391c16f02e61c8a18fc453063d33be26584c704ba) (q (ReplayFast.packedGroup 6 0x1b7c69b86e89b6b147459a83769b672e6c1994da5802200546d24db18236047401c80d49b5f12746d6c04302f5290652085729b570eac1c24da98022005406a4da78706004c6d2c0d5023514a62948d449b47161431387571a361dca6d0c24b0511367e1608d269b3b193c36185989ad70acc6b54d9b85962a226ccc3ab0705365e03b8b7c9b2b14141e185149b2705646154bd18a9e2f426c8c4f11111363e1808d8d89e212926c4c4ed0ea9361e0088019062d30462a28481182135c62c286271ae208da6c2c45714d527a610b82d0837735e4144416982d206ec040489b9396226c0d189e88f03152c2a8854d0f01360e071825e9b0335e41454d7f852e35e400d8d7d81ee29da655c2971a4203dc14b8d21195603d40714d79846608d400d4d6b851614e46b54a7594ea35826b8c523179135ae1598a89051a082c2d24cab845a0b042b38cab04d12a0e1448a830a81358615985a69aa70bbc1c14c3189da1d7a605c47f09f2302c6184d4b81d60a2a6a3c2ad045a31da6a2c16f046d350e26684c91a7b0ec41954d2980f6050c54446c98aae0a8c3644d278ac608b468bc2971a2d348611682c10515347611682c10511346e0b78d309a3312042504d1785160a2407a80f7150231da1c3c2ef070d32a656e8a45948a1a842938ca89a2b148c64e4cd989e62f7a658c4f118f30e846b04bdb8402145a088c11118f211445ed4cab95020a2253bc28f14ee0a2a648c0c5189d2f5e1778bd707051a565e486950a4634f263dc7c5184d31e60888cf507ae11346be8bd7070600640098d2697df11341eb8043007e1012550caa101d62fba524c2a3149131662788514989313ac3d34bcd8a8608b42b185408e8b13c41c2838707420eb45e6874497f308b414841db8546076a33bc4eb0cee124233ec49118b219f25f8cd170a2926a622287ae822304444d4858d17b72f5c1c24afd8ce618d257ac4450f692b5e27686b6953715345e44a6b89f2154c2cc4a6587a22fe251bc2290d2e2a6a4d5c019037926a60888d8107091e36296852f098d16ee63a8c4e82230444383411f813a3242088c111023e291c2c68587135616ec51b87411aea31bc27489a908fa05d43c64a478b1a34745ed83ad1a411e3639f878d0e4926a627889a90e7928de2798721135316344d48d1d17b234824d5c55f1a6a29ac2d1838318fa0bec21e82830a8116ee2248111023e35d427884f309d2032434a8a87135633642dd49ab819235d44d5442198920fda08fc11109e6047c3698a37022213c42c684e9148e10840ba8689819211246614421819211241be869b0d6e1a543448663150e1a2c2108bf0948f13c427980c90892345251bc11109e61b7a4d5cc4f0e8d047e2c6811f1a3926a607f82c5087a14dc2d349638452156c2dc44b388fe13e425947c598a208f23e1caf50a391e2657e851c8d0f08b42b4826489c705d41f7ccab14710f9e2b986a10792187c61383ef0479059e2af85a2822304440b384e30f121a1c56c8d7506fa1f0c3d3847d0eaa1dc41f387aa8f872b6463787a708fa1d543d4877102ea1e362ad8ad68f131d1469246878222059c3c4837d1aea1e34637868715b21cf423e87210e4a1d041f3c1750452157c1f382368d0f1cf43e186870a9a1cfa3e1cad90d2a2a1c6a187208f1b113c14b8d4517b51e2608881671aea0df4290878887cf0f9c311478995b2032422485850c4e1e2463c84f70b46157c62787768f1303242dd4679884e15e22ddcc4f0ee9148606484490b75138e1498d7887cf1a242d184f709c5059e08883e7088619e41f3811102ce14843d68755088635b43d381750f121eac2a18b4718e21e143c683830032004c17d82fd030610f413d827d0a82158c3b88c0d0546258c4d5841113511e263d3817508fa160c2b6854b14da2912290c4430a4219e62a2874518e23492290cd1b08921d0c221858306fa1cf423e87890e82150c5a38c710f1a0e0c17d82fd087a09f41e785550a82158c2b087250cf214823c4c4490e7a152c343c4490e4205d423e8583146e1a1c2718a4509ee136428a83c70e5d0f9e0888cb107ce059c088837d1ada291c56c87ad0d361a24345878918121e9c63c84f70a2a145c1d0838300322b9c26587a88f130df456c869b0d121a2c32786c30f1231e427b8d6d0f521eac6a9878d18f51e266b687c50f861e242a1878d07060bec17e8d6f1aa6351c3bd4a478f5a299452346ff89ee1bfa532c56d0f4e05d45368a64948f2b6432786a10ec6152c26d85708dff084c28d43e7822232c41f345218e861a2c39f43e78222059c68d86ff0a421c846948c091b0a1a54339873d0e863464392847d02ea0f9c1148a469a8f13dc2ab4d299b0a1a6c3448d6d06fa1d0439e87430f1a31e4345838309ee1cfc17e8d528a43346c2908d289a871cf43928d3782ea34c611482368a43361434a86730b0a189c39e817519b214841f68c269a531c8468dc44f052e346a661ccc30b091bfe08886ff19631d146c14bc19112132c28d8cb115bd1bfe08886ff1782032468c4d258f1a0e0a68ccad90d361a2435b86630b0a189c1be8d150d1633645f8c7b917e21eda68acad90b0a189c68a4bc195b21a6c3448d6d06fa1d643af875d18f21a2c27b875b1aa6145417e8d768dff112c56c8bc10b0a189c68c84218a96161431380c91792) (ReplayFast.packedGroup 6 0x114c14b84230b262b64339829701f633d42de8cc51b2e366a2cec66d0b3a0f9c17f85fe8d8b0de46b4804a8cdb167408987c10ada09c450b845309b22b6c2dc459d87ce2b6408984230cda0bfc33984db0aea1a7c51e86a10d0a0f2414b8c4d02ea1d7c2a58c0b0eb615a468b829f0b3a11643ab46738b721364339466d8cda044c1f387c105fe2b64339c5750d420f241f4c47d189a05d43ab874707a60fa2336c11309b21f041f38423022616e63a884e30ed9060e0ba8ca882270f9c22985b9022614fc29c8233045a1004066857d030609c40b989a28cc303ec220411382260f9c17f85b90bff114c2398479198a2c6217fc29707ae03ec53b801905fd16e61f383fb884a1c3a17fc45319ea0b0e2ff844082ff03ec2298297023a16e4544411387ce151c22982970b26044c0bf82ff0a720b0a17fc4530a8e0a5c2c9817f18e60a243e08a8105fe14dc1ff827108f22dcc526889a85ff114c161c5a50a1a11e20bfc2c50586114c2398169978a11e2089c45307ce151c14b8593084610946558271022614fc29c82330b7a2a841fd8aa30b4e16940cd8b5d08c6143c1c282ff024231fc0bf816885ff14f429f80cd07fa0bfc6bc43fb82260a0c162853907ce151c2298cab052e164c523846d0d722df408e80990a35044e1f38547084a114c655827108460a5c2c9866105122a04089812118fe19b42028a9307f519b601e8ba5063201dc4d543fb8a6e1694287816982e61862089c5310a8e0a5c56b867308c60e142118aa316ba11b41448a81051632ac6de8105019a0fec1fe81130ec214d417f8d7f02b205a404186c5013a05cc33646c58d8a05cc4b0898f132e266c4d0813303da0e345a546c5933e279c0ce89c68ce7114c5ee466195ae14c414b83e708a632ac16186610ce6046c635828508c61ae41c2842504e205f40b98995134e13844cf4673852e108c2128cab15ae0b0c33085311afa151c1388105019a0fec1fe8c6b08c6167c35c8385175630fc142811300a233fc336848f140622541ad87968cdb21d447589a117162672330c3c51785186643a898f0346265a20ac453052e105429985390cc2164a20ac4150a5a1d3220ac453052e2b5c15982dd16e62a3c63543e78cda13ac1f3822d082a1864339817519e61d5a339cd7107de11143b9466d87ce08b433643e78ce6105427586c515061d241f384451a5e1d7a1f3c4eb0ece152c697817307cd1d2620a8ce30d8b11f42758673082a1d2436287648e9311f427584150ada05d4536874897b3115c6354673882a2f643e0853109d619cc679c445199d19ce23e867319c7371c0ba854f07cd2f663e0866d8cda1d523e0c5670582345a336c41502ea0fbc3b8442f85460b4220ac415085e1c3a330c2b305ba143c2d245b980ee01aa217c539052e114c5a3867909d208b411a85330f822f646d880eb050603ec67982dd16e616e4635844507a2115c217866d0cc2338c613c3030df52f6611685390f9309b42bd47c1852e114c5a38bd9045a36fa30cc2350a7e114c14b80fb17da110422e8da68b7b117c5f644e595de0eea20ac4e515b2105414b85bd15061ecc30c87be8b7b0a5c3e48a83184e16f43e04a83852e114c07d8da48f3f0f1423c45b987a616e42aa87550ee22a0c3c845b98eca1e7c3be84dd0aba16e2679c7a50f6a15541e787570f261dcc541c4dd0b7119f62138ada882b33cc07d8ad915060a5c33e861908292bd62b18678882b11642aa83d315ea158c6938679053e16743aa879102ea105257ac3d308fa1dc453387548cfb0f4c23e8cf301f61eb457a875f14ce1de42b186790f320c0c33e4a8388fa1e9468a856302fa19e418a8a830f2605cc26e89b09a2b0f3c3ab8a670ee533ce14b84531b49331614b80f51a51186622285bc839318640e44b418ac219e22dcc47d02ea08a42dc44e58a6213945a08c278f6611143d54b418a622d025ecc2b305ba143c5484b41968211143834b419b3e1e943b9875708fa0f3c5334ad7852e0b1407a828a95430b0c28385a4950f118c2d444e595b213942af875d0abe15943de869b0cf63422272caa10eba2a1c55083d315b20a5c23e85850c4e370c6908d1d05821392550cd9f15b216143138db6950f14c43d985311b3e368a541c3030f25291e2298bd90b451d8654185a48a63114c22f8d1f148e14c22dec4590b791d3614b82b31ad6169407a8ad68d8b152c5a046c3950a0b8235bc3d30e9919be68a84928ccf121c679441589d61b0c36283c90cce313420a8c268b7b0f4c35b85bd0cde0a7c6a5842e8cd71164350869f0cd628f4550842e8d7f152c35f4749998a124a339c7610e920f3c1f444978ce62a1c11e8237018a149c24b840494cf05d41148a66882b0cec20a4dc189d231c23a6c3e90e9931ee54080f51a8d2b5e2828dc08d632bbc1db44e581d606d456b86b10cde1a0c2178c7b09c9372604a83b89b8f13bc0ba8d709b8b13fc637851716d614526e1cd370eed335e31c85c8998b19ec6624c7b88ae13dc2d54a3783d6335a1f4c551146d0f9e1f383e907d631ea6e0ca8505b935f614b80151af9299e2ae8a671a6116e62dc8675189936fe1368c5c9b4b369453b4dbd981a039400a823514ed125e1808496987f30fc53b46198c3219fa6ddc175193a313233ec4dd0cf936e61058a909b472b646d14db78e16)))) (q (q (ReplayFast.packedGroup 6 0x494054899a82930f8c166808701e235f40138d6b00ae269c0878451029a18143018acf0bc6172c6cd80cb1976016c19a80ab028a1b6c2128479152e11cc6d38aed1afe256a0a2c41f0a9e137c2b78a9d1a8903c6087845101e211e42118425028a052402b89a708ea11e468886db09be25541a1894c829311446b5810f01e211e4211814508ea216c6888ca4828b015c4d386d081e335ac02b89a7021e03c41af801f028a0524092812b120a322c4884149810e35ac0878057134e03c41af801f059a2d840a44145859a1cc423683db1b4e23fc09281448e63049c0a2435f86be11b41ed885d10ae0d84368435f88a211cc42f842307f22bb442b84111096322c4268cf7185e216439840f19ad6015c4d3810f01e2322c6d38419084a11b41af8903120f212c208885e92070d7c1a48c8b066a2bb4209cdbb120d0d7e645833515da0ed4180890312961b6c26f841306bd03c619a8aed010e35ac08782cd1b5e04940a486030b9603c4612885681e30b34043810f1ad636bc09281490c0617dc078895090bb2174206884a92a3369405780ef08560e044a8846d12ae32f26d2cda5109503c61668087021e35ac6d781250292180c2fb83db19ee0e04078895192a20d2442f8859885a21624a8c959085a25421edc45108da050420083db01c536be19a8aed1b5d24160958127120936ee4ac8411129936961a48906821f043c6d28db7878a0f341ee4da788a2369a157c2af1b6d25be1ae834712dd36de0a18bc49b4b369414982da9b5f213448683491225369e2398bad080136962a38451021e369464b495d8632005c067495b90c625741a3895a9b4b0b5c5b94da386c22bb26cfc4510a8e31c26cdc01f0091365e1d08d52821f114423c84250e1e11442a38c7108a211e420c84e9021e333a6bfc14101cd35ae22880371ad6027c23c842300a135f60538127021a009c4cdc99b029535ae2288037149a013c1b884789ab719042e94ba3813e2e8a6a5c035030205ec27a849c9a7f024c0a34d2f82be081c0c94d2d833201ec0734d2980660352693c3a905ea0cca68fc1ad10a1345e19f83b6948b0bbc6cc466f8896117c21e451f948a147c3374a45948a15c268ac0c90892356a67ac38d07711b960218d43031e05ea2ccc54d09f2166217ec53b087a110417e8d98836b06d437246c78d021b1a1afc35f0add33ce2c88474960b0a645824ce389e631c25f0c41d17c22faa670cd810172006a665c42d12f1331625884ab1419279e01080a9020e023407789e700912cbe0a18b2e99730d845ab4caf815204940774b8986a62e22655c12b199132a605c8d2a8bc300842f04c9587da0c125f6c4f518c92ae6046869300422ae25e3cc170241105e29c853701f62fb414b8bc687ab029c1ea8416990f2b645e44ad18192313a0a2c08d028a2b440244c4d867a28921fbc44907ed30fe279821f0a2d2f863508bdd8cbe29f25e9cccb09452f0e278830f18c905961058165191d2ed626185bc892313ac2484a5d82862972044c0891971113e0438bb481f3113c07c417789ea05da5d8c12917612ef61a7802500912eae01a8a949507112c54140d1808229ec0684b9f8abe168c1088d34971700cc0274b7d88e6114422980d296ef13c45b6cdc515452b5e0208316957b119423a4a938a0a2f4a547c46317292a2615d82b901012a0e22f84748f131e2428a4a65807a010408b46e7961e229437388b4948f14dc29c80c29483025c035499d89060c3424e4787933a1e1a003c089000d1d7e3af84a4888b11145324a178a7a14d413149e78bee17024d5c4c10a81269e14d8bae82ef12140bb849e934713c45f049a1890a223a4cfc2c319ed2676222878493372adc065499582860a2a20dc03500a103e607c841a90d301fc4344961806e0142475c07b1579226e2a48b76911f13c424f486980f208923e0c02b1a59056e29e815b1b5d1e0600a8bbc8ee7010c24e476f85de006a3b3c21f03cd1d861398ca08ebf0c5c241849e8eaf09945cf82608ea713c42a2874d852e0fa23a4c2110a151bde2768d3a8dcf0cec45546b78ad2185c2a046198042012226cc4d90c311abe05e85408ce70d041ad88968cdb1e045e44617845e185a330c03d0d5d152603b80790a1513662a484d88c2f08c400d45ff90d2104445645bd841e06522dcc54b148116762a58ce08a9306a40ce887e85ff0bfc37b44e3913e27ac0d189ce89b326f464a888e892f010406a43fb87f626f40d3888e88370f7c21e441584ee360a1fdc1a5035e21fa1f4c4530b250f9e69f8cae87bb0abc5b642ff883a1bc2119c3dd0705071e1d783788227044c38b41b5883a1b820bfc41d083e1d4a089c41b0e050336229829707ce151c0898dc107f61054066822d181235041568d7d036a2a0407a82dd1a8e084c5b985370a9215a46358457038e1b9c2b9869f147a29ac3ad40cd819a10542ff842302fe152c2b986a1079216e426c83e882ff1de423e84e30d6e1d9a066c41508a60a5c1eb80fb19ea0bfc330811b08ae089c1198235190e033462a817f053e1afc3af8dbb09c613643b741c782ea125c30b81c687f7044c22983e70a8e0a5c2c9841507f611e41e68b7d01f617fa089c3e708a6044c2ce853f045a16f420083ff019a2b64336831905de1984339466d88a62b6c2dec59d045a14fc08983e70a8e) (ReplayFast.packedGroup 6 0x29044188829039a0da441585eb85ca303a2d8c21f0a86086c11f826f0fe206fc2cd87e302be1f4441285890b621fec3ea84788b63043401381270d650ee61c783b88b37087c10d823f02be183a10dc15f043e29a441285471a52166c3f0821f0e6e1e8c3f2858b09e6086c6978ae70ff620443f881e5029e029c349802d18fe17ac1b583710b6220ac17288288437166c10f87a30fca1f740af852d0a66088410d84f304c61f4c00881950a2a140415f8b208fc300d43f047e58e6e057c412821f0faa29a23eec73702be088410f87dd0fa60d9c47147dd8a22166c0af852f0a5a088410d821f098e065400887d28e6f08843ee87368fbf0ec43ef47e18a8a2cf23efcbb509860064199459b82be087c534859b104a08843ea87dd8b122b6c02947d58b122bec5d184748f47150c13b473782be087c5344733871e345a2cdc59b0a86087c13b815f104a14b42998547043e06fc13287d10fc61fec5db8d290fe1166e0af852d0a66087c2cd82650c1f2aec3e8459b8a86087c13b44cf802201a20afc83b02bd075601c80d6839b15142a3873709b61cca0afc21b043e057c04680850ffe2ba43ef415f8d5a057c4128547043e06fc0ea81cd099e20143f28af3020a043468087f2899f072c51085450a8e010c18e415f82be075610f81d5039b150c2cd415f843e057c0e68025104a16242c58547099e1fa43f0834f0396288402485c70cba1a643f5860f076633d43f38389085610e43ee811d024a279c68087da8c1f1a943f644cf904a087c0df86ad0a86166c012854700922bcc2e08105021a172c6808ba70fe907362a189be82bf086c10f851102be1ffc4058ae9039628844008d77100d057e41f86ad0a222094297852d0436087c27981bf0c1e132426383a316422db43d1832706ce057c40a8ae902ae2ecc3f2803f15e604343f9415f824600940af81cd03aa203c40e81f71ada205c267804882bf150c0af8157176600fc13b8835105a1f8c012810d1711057e023858b0a8e06fc0f287e102be2bcc00d810501a601123d1c3a30a8a14cc2c5832b0032004c5738181103a23fc15f881910261e862cb87988c1f086c3078c41032a311400c880f0a2220746bb84e1102d183e41f86ad0a22086c10f880d15d2072c51083c7172e1e8441c8a41108a208c413883d047e0b941ce8ad30962183a3d0c5450a861f543d184db0f4120fe28885450a5e14b42a3821b062a0d84263883f032a3534406c81b034e203241fc5450a8e004459f483b843e150c13b81ad105d20d62a182770fe1209641285451a0a150c10f8277105e06b44084833811e2e1a412c00f0442087c3e9482187620cca3eac7d5095612b441f47d5904a12a441047d18a8609bc3e847d3809629a2356c221066a21f454e86ad0fa6210441a883b069201543ea47d3953a1ab443a883910660d141a4883717461f4a43ac33510e91ab63568a9d10fa0cd42a28547062a20d2356cacd13362a7419a8aed03aa1ab440a81ad0fa52bb64cd8a9d066a2d8457687d296c30e8c19a832b1442072c5668a9d066a15142a38315035a2052566ca9d066a15142a3831510712a762a1821f04ee2a741aa882e953b087c4cd8a698a8609dc3e84a418a8609bc4174a218032004c62349bf84ee200a4cdc3351329238e009863290fb0cd443e834d069e26543ec46ad807a1ab243ec3350a8a151c18a833510720d6c4ca87d290eb15142a3831490e321c44d289cf033e227a438c871034e068443a4871931e06b443f44e394d204ec14443fb87f6138a0adc15b02f91aa6354887d11c621c24ccc09f17151e6e247879a90fb1aa40d581ad034221f24cbc343066e229a4cac09d00a50c6e008801906351ea622487a893270f3c20e83f2931b108c56d4973861e300462a495b88a2108c5f9494786b60d544a349578a7214f42634951869228824a6ccdb0a39238e0d381af035a2632457c4ad115d237e08588e286bf237c1af494b88da147248cc8bf091e232a439c44b088121c643988708a3f191c192423985260a32115c4db0a3d031e11580c704711b3637580c90d99149e2a88acd1a6108de2938236922f172c6694915811e2ef239bc5430a8e1e740648736900f138440346ad8a8a151c356491187961472486c5030a2d242e2b48268921313c462c88dd0a2d241603281e688ab151c14e845492070bec21a838881db083412580ec8a3f05cc28f48ff827a2652354c8ff0d5221ea47fc8ff0346067c4cc48ff932606a44df48e58032004414b81ba8307152c277818291bb059c5b58a9091b7112c229810290c700c4520443d80820ffa05bc0b3016e10f242fc10d020e236a42ec3a30661067642e89a513d606744e7485d90ba06ac0d089bc90bb265c0d2898e90b31124327484d884a15e2425c84b0216041c472484b91ba04344b9435f86be2332166c2cd11811d2e31987318026013a1edc90b0212245a1afc91902122432166c90902122452157c17302de1d2a0a6c023009105260cc819504a20582078cd9f08a203c41fe847908e6151c2c78b73055e0b720a2c01f00b5043e30185f7023103c60438d6b021e015c4d380f1004e0f8c1668d7d02920d7c0a686db0c0a180c2f185cb019632ec02d80ab07b6108c0a286d087b7114423c84731b4e0f6c431435f859a11441f18425152e11cc6d38d7f10c6)) (q (ReplayFast.packedGroup 6 0x165e0d1859683e71cdc462407180e207cc46280b9040607fc05d829084bb005c19941f38e6e2304463824f03e501c612e80710fab2304360c4c511ad097603c825d119201c446085b1108e2dec463464581e60e542158389119d131606d81a5034e23144058846873f036c041883101020e9c468425d81720a7c05d8015052232340de40718faa01c212cc4bd098a15020f9c0db01cd07b646880a1013e0e7a0b2c1af108d04c600a819480e300540c9400583da07a400a819303da001446c81fd0d8100160f983b10766233446a85b3002a07b40f4807103361f6c05c80bd04ba09644648165000901c60f983b1119a0eb446782eb076623541d388d103da01c40528017001e1f6c25388d706820c9432285f71af204c413c80c1117516ce20888b883e707a40f68017001e00543ed8d7903e6065413cc4bb135507ce00b800f1af207b40f4801501b602f41ef80c1117207cc26188cd03f6104458188d483f73234540829083e7066c28582c1191e2fe20f6c1e9002a036c46081ed03e6231446181fb164206f20fdc8c103f623641d688cf0762233417583b311aa200446881f3118607b446281f9119201c40528017001e35e41428279117604c42fc864714f222fc0a885b30046211c3f687ea900307ec46c80db074e200240ac4e1119d203e095881489fb0b2c2ca84fc8d5b049c45e469187260e744688b33119917a640788c4800b07d44614001826620c400080050b7e2b3c32185e901ba00244cd88d90fbe23341c786911006129c3564005906201241ad88d6800304cc41880050002008c06e88bf0be62b0c620864b094e1a4446684c311b2266e1c981fd0c91246646689190952235a48cc8cd05ca0e3c19a8903864a191c32c8698876b232c46682e5071e0cd441880db0756240c46c88bd076a02744058b1d1646080c46088c3119212c4094851f10050ed61da837692070eac1da80db040a1f764058376886b20c421a8733119910d619a84350d32235221ac2f5066a10641da87db06f637241c988d918fa29bc3ee8435117e208425f815d1a9523fe41888e399ea233a1dfc65d077d21f61d880db10eb08144054845840a2b52420c08d009120fe04f8052907b0d3437d483b81b607a40f8880b118920d61b58a609063024c45e4827918216c60d388d681b7036c4608827108e235c41885b1118920c646b80db105706944604827904e235a414c08d1179209e06d81a7118120962c6851c903b104446a46c18fa22322103c36b19ca013a0e6c3c708ed036e06d88b900ea01ec0e68847009600443ea8192839b036c45c807b118e205c1278aaa81b7073406d8206839b01d403d81930022055c0258817108d036e40e8075031e036c46b81cd118a06ac36088be903b01d403d8b2d0329081e46b884700f606b445f88c71556093c45c82071179205e40b88be8bdf1144202439986ce2982103c847011a048c03d87db040e23641cf81ad117e231c0ab8aab18820e641288249047e129c25d88cd0a820d2420888d5027a22ec60c8abf188617cc2f788cb0c9617143fd804907be0014348832511a20e5460e439f873e211a103c847040e0e7e0d788c4840f211c0468207117604f446a839f103a048c03d87db035a22fc46381571556104462082510492233425e854101821fec4658aaf16010e6603d84c31875081e40e8847073223341ce820710490e664238399040f055c1034399815e2074423882507260e6446888cf040e0bd4091807d00f6211c555823f1886232c1b0832a904b02bc091807b0bb1207642381fd03e223244628207057e2b7a3fac3c31639165e0258846840f06b445f41cd813a08040ca804b117222f440c88d7003a00d401b8919118e092c46482071196235c468834d013a080402981cd06d623341c782e50fea191431e8306839b234445e88d711a60dd4261832911b2020423b8393027a073445d4207813a2e8c469805306d210344664095840e230c10088c5041e23640f4807f00f602541c985df0bae18c42fb84fd09c216542cb88cf11aa119c2158439117630640794819824e04a445c82591191205e0d688d68d5f02ec35746b985aa1ae240ac39114a1204e468809f1023211c407c1af11ad203604f809d06d614742c68ada90170274040480799520a5c5d74805825207bc2ea480383ea1922400c1ed03e6231459288c28fff0bd452547fb85e630523fac325181e129c25688d911822cb42de47f3812a0cdc32c8cf48fdb0cdc4658037066a01423f5c3250fd312b446b47e7872623623f2c8bf0fc706ac46247e1813a23143eec1ab11ad10ce1958079009d0e1610583ad07060e1400c843319b206f23eac24f118d1f4e1d589028fa3092c46347a386ca015239bc1a511ad1b8621c83848d97024445e46ad988a230a349c38f068206940d588c7118222fc56088bd119204a4675460f873a31f446c45db91ae16c60d08b35117d166e14e80650241138e0408a930bb62e52227c44f114a0d0c511444f866e0cf445842a1852a138a137cd4f0e31086e37080c90d95058e00c8163111e0c720e6c09306ae0ef432c86550cb62b0c2ea8607157e0a84659415f8a86087c13b880302be20942a3821f043608fc3e88d29043e057c10d823f0fa2150c13785890b1606fc3f8859b02421f8c22785cd0c8e16c42888a4d0d5a) (q (ReplayFast.packedGroup 6 0x232c06089190c8e235432c83b511c5030e07988cd11ae0d04418839d0e66196432e8647064a0bac204840d119e235445c80c3075620ec2ef40f389ee03cc1d783a317e103ce46b800501e623140d281ab118222fc01a815700360bb417c8d4a81e7036c04e8b1d0bb62302075c3ad10e9030e45e812b024a235440388ba81830e3c19b86bc814b0e3c3f68dc8812b0ebc199801905ea233c62285bd02ca230a000c8c7047e093c12588b900022322038c0a11089002e06d800b040a2cc2005c847118a002c06d8bc48017083c0d188c0800b005c04a88cd018222ec002838b07360e5407988d4800b030c46a8095119a01c445c840d11a607b403888b90d5a029446080eb1192001410181f2800b0294460800b118e08fc07588c9012a233406188d5000a036c2ef86310fd21cdc46286b905aa13f446c400b8186002c46a40eb80e222e405288c101862354120800b81d6002c46c83b3014a1f52005c0eb014a230406188d5018222ec04a88cd000a12c432486470c161cdc0c588c5001605445a18325117e23441a18b35108d03ce07988ce81d703ac4628077014a2304007859681d702944608095119a001410281ff11b2230c25881851905029605280050402231436580711172083446481330baa180445e82cf0266052a052c0711172030c46a80eb000a029400a85d90266232400a8136825b0eac079c439071103ae06d8083106202041d288d0818701c445c809508222332060c095119a01c445c881d073e0964060807101d6291c04a88cd01860e54467860f0999030e09888d9018623242d0839f118a055406d86cb0556020403888b9025a001405285d70bee03cc2158b3a81870e7c46280c1118201c445c824101850e7e09888d90182230403888b9025a02544668005014a036c102839f0556020405088d1071e231c208861b11aa08fc12086b911910aae09888d900e222e404a82ab1199096609888d900e222e404a88cd04b20aae1d9881c84b3025446680711172036c09888d9118a055412c80c111820904464881d1912020212cc8c50186232409888d900e222e404a88cd082223546448b668187055436580c11182030c04a88cd01b60e2c1c7808111a2027c0d1884682ab1b2c09888d90182230403888b9025a025446680a5002e01fc108820b1192230c12081550c8a030a098c0c1118207cc0988095119a030446080711172080c46482410822103412c88d511a607b6418846d11a104c604a88cd00e222e406d8131018223040f98071117203044608259118e09044648095119a0e7409680050bba19c40f684b101b6334212cc095119a0e7403888b9025a0014052861a83db0254466839d00e222e40968005014a08fc30d8095119a01c445c80db0263020c418808111a20e9440e40c1802a030409886cb19da2312098c0c103da0054098820d0402232446285fd018504c6060813083db025446680db07160e741cd838f11b22354468820f1662020404f85e9108d030600a80c1041a04de3e8819281bb168459d40c18182235a061cbb11179030646480eb012a233403880db0182083c061838b071e07b404040c380e2025407580c1041e0e7c25d88b9025a23340028017001e005406d87db0bba18bc12c841111aa0ecc155859508ce0f7c35b81928183291c4ab84c70a76030a04ac0c11182025412e40c181ba08fc00a8ae71a5e064c46288c3041a1b2c06088c8812b04dc25380dd047e01c445c8015117a049c21a88c904822304219819306d202544684435886604dc06d8329101a235c0408203041a20ac4624433802e003c21942a980f20caa09bc01706660e8c468883100e222e41c583af11aa04d400285d50b7e005c205832f11a60d8c1b588cb177a211a06ec0711172001400b80dd07160ebc1d483a311aa233c46881351062177c32e8137065e0cd467a413781ba0ebc46a807111720e2c09a83a311a220c400285df0cba01e40078329009e211c58488d681bb005c19580dd108e10d446085e9002a036c09b8201055110d606e825d8b62211a06ec0dd0be6197419a836906ca0dac45e88d111a623fc21a88c5026e21f43f340dd80e222e435680711172029406e413780e222e40528137040a080410181ff11b2230446488c311ae12ac6418ab30be22ea209bc0711172001405280db0102020c45e81270c35030603888b9000a029400a80db0266030446281371182080412e861b05531a4446c84c3032909761008259802a2c320b2c4e111b104de03888b902660014120816507160ebc1d8807311aa2364316813682cb01c445c8241018223140998005002e17ec3158649055613ec46c82050d81030603888b90266005c06088c104820aa41c583af076230f446a860d11b103060b288bb018202fc03888b9026600543ed825904ba01fc1c583af0762066c61e88d511b208fc306c62f026d09763ed8165117602fc060825904b917ee3058b11190505960528071117204cc0b280f3085618542fd88c10482005c154c333094e320c306862d055222f230ac3af0752235421688ce8bf7005c2fd88d914de20522fec23f032d17ee261833282cb01c445c8133000a17ec0398155118217f410788d90726234400b88d7149605922fec38b002e036c0408333098623641c9881282ab17f4317861502aa09040db821716a1) (ReplayFast.packedGroup 6 0x1b0639c87410e762f4228cc3cd0a3117fe2ff88b68d7b0acc14982888aaf28e451f85568d732bec1344111822217f209ac12b026a257a356ca1b198a273a34dc6eb083a1bba349c08d010a239a348c2b30149192e27a864b02ee318a0e4c4ef042e05c40e446718a7214f4264466b88be31ba332c58f1b22074c28e464581161912325c64b0939035e00b801301ad192e5f38179094919161c68ac88c631c5c06486da8c5f14f4075462d8f0a345439641f983f207d44dd45e998fa10ea11dc6650475038605d80e08aa704942f444b58aa612d20ffc23103fd18ae09289e68c37024c39946158682265a097c3931b91033624680cc800f04bc003452f872a32b2120c52f0481183e0428d9a8c1b041c657460b8ada1f322f8c4f30be117f62268be48bf70dcc4cc45f381362ee22f8c2990ecd130626081128bd700fc54a45e9810e2dfa2f0c0cf01a6010468641458382051218cc03d05de0c622efc13b0411176e19d85ea889f0f0c278850106522f020c5c18b089e0d1c19f83391145062e0c585db06a60d2c45445db943a0d64450418b8316287a2eccca71411090629a853d0481066610681988b6713cc22a45b1832a3104242849e8b57088c2cbc4f11221083e2b08d55192622241078aaa86f70dec58d837885a7342457e82d28b2b114c239451f8b52144416e45098a8e301227ec4d70312276227dc46508c62a142d082de8317062c51543f781920fda25ac47f09f212d2262c3c70851130620f841d0df9035602083fd14f60352258c7c5180d1256229847881d7098c132820d01d5124e2128a56886b05cc1da443380560c146ad805c876b1a6c2c2867b0c4e0ed21efc4ef02ea0f2430f83b5846e124a1cfc0f309910e7614b812087132a14052418182fa06042798af885f3050c2d0845305f20ecc199c0fb08cd0bee093814685f30a5c08e422f8a7a08c41178c6319450bd62b284630a12168a172cb9b06550b8e36c80c90e2904ce0e58132855734fc55b85e484bb02a42f04259872e308a12bc11d0072046a128cb390e920a22125c0b3020509065cd832e83cb05cc0f2823c8393072424941ff9a82302415680b9188a09a20f9c4f3043e14720f6c29d023507966288494835713cc28e41a9802e004c06741a585360b6a0c5c44f069e22aa0c2cc8b04c505961e9866a82c3178c06541518c42346a09bc29f0b7104c65268b350a3903ce29e853504c1036e0488136814b0a6c16e40a180662e4a04ac0931721002e0ab8c4102fa36b46634005807a1dba000c001000a01e403b87d5000a029442380db117e002c46880a103522312005c00b119a0e441c988d511b2130c04a400b814a0e3c1ce839b11a2002c46c40db82ae001403b80a5108e06542f4800500ee036c050869111a223641c784c31199000600080f311821f440528847155a205a000c0a5108e209c09888c5000202944238adf102d04c600080a5108e06a40d18131117e055c4604131800a01dc05288470346064c4604001919203cc460823f014a211c09880010bd104c6002808311a2028445e8bb1118900060528001108d03ce052825c81870cd4530400b80162352002c005014a2042002c8c5000a235a011cd2f15be0792002c005094e030a002c0a5108e001406d87db0046069c0d680c3118222fc4638b1d15be055c1288ac10716092441487fb11960d540798b29119903ce46488d9075e0ca446a85ab0f4103ae0b081948047036c10280810046030e0528847034e06b44608c41117d008e06d807111a2029442383ad119e0ec44668b130c96171c1d988d506b620c406188c1098201240528847000a1f6c0128023119622fc56f81570ff6095c2d940c3814a069c42340a581b6030c46c80eb02a2029446282050a020202052c1510186236446b80db014a23441d380f2814b054407584a70262233406188d911ae036c1c7834102ca083c04083ad014a233c32c82eb0a3d054607584a70262233406188d911ae00143ed8077013a027c46288d1071e0d040a888c1098206ac45f88c7006a2aac0ab8249003609e43fd82e305f6232c19288cf0c8e1fca0a8c18511ad03ae46b8151118203ac0c2c07700f21312075c131119a235c0a888c1095a030c46c88bd01b605944628071040a03ac4688081119e0e3c1a083b305d6240c46a41658e6e23020aac0370095054606188d9041e16f461d8011117e1f84025413182a2030c46c813107622034198415191ae030c46c887d118a130c4154133806a2bda098c0c311b221f446283b111ae036c079c081041e20aa061c8d7000a030c25384ab095223044668c45118603cc45f803502ae006c17a881481e71f8446b80c3094e12a446684ab1182311446180db102a0ea458e87e28187030c46087370bb62312061c133026203cc466839d11ae030c4688a4d11960cec17283250c96027c45e80db188a230c0fb81511032177c36587f51189054646b8d071a061f92099c0f3119a0e7446b80c311a22934465833b05ca0c9432384f7117a001406d84cb026600d40ab801b090e131c677856911722b7c6978aad024e231446188c90d96200a099c4f701e604cc265413783e21922099c8d701862344098809f01b61fd43f24131818620fc46840c381e6233446b8693118a265406188d301e6233446b8693118a0d0441888bd06e2))))) (q (q (q (ReplayFast.packedGroup 6 0x98402282c706220b242b3856d0b462a4c21485ea8623037c0228b77194607fc2b680f2858f2ddc27885670a8a0adc63482f102ba16f41638701160a2a92163c53d0d722c143c0426181be15b40228b7703fe223c27884850b7a098429e8d95056a03cc1c1851d0592020404e827710e10ad60ff85670b560adc6348081028209a2079c27701e5098602280df1b1a223c35f8a7b01c6037c2b3804509e22ddc24285bd0a7a0b04134425f8d2a2a6c17141ff858e141c610413f845a302a075c5350a7a14ec2a280eb0162038c03d813f01e5037e02284f107b2037c1e38789008a13c41ec81ff0c96003c0f082210ada0f1c0f9827709ce005c06f86c508321f0c2d8817709ee0ecc23a8591044a16e414f8ce104bd037e02284f107b207840ff8221078e07cc32584e709ee08bc4b985450ada113c193827701be0a7c0a1831f08ee10642dc84bc844b135438e41ff808a13c41ec84e7078e1f0c0f0822f03fe08942a483c709e231942b48d9106220c2c3c0817b0e72324c60883630e6611e20ffc1ff008a13c41ec83c70f862f2c60441ff808a0f64005c4f10016127c3c7853503fd05a622586dc801716ac27884e703c208bc2a285691b22113c25d82b50016324c485826102d22e321ecc0450e6e1b9436884f108a210140bb83d9133a185c60846dd88c211d2202c00f0626101436e4795888e1ec2372c0450e6e1b943684405933a151424e853b0a6a1012372c4f1133a15a46638d9109021b9239bc6d1008a13c41788545090235bc38046c58e6e1b122dec1950b7a2f6a3c7c4f1094a268463140f3890a0654079473790421452380c4f119462d9424f46dd894a127c1898be68da3135426f8700829308040a446bf8ace0b2436846af95b2302c3db4671883a1c52290c44b0b25132620c8494886f13543c74045808a136c21b448989b613543e5443789aa1eda022c0450ad208b41568d41181210dc24444c788a211e2244cd4118120ab4116856903e6122225dca85121a020221bc3cd078a10dc244ca81079d10de61f850301020ad4582426399e60b6a0c8c82708e903fe6a08c0902022a046a080ff1a8d037e2b4826104c6064406f808087070b2416383c086f3004c1c14327964206aa022c7950ede0112161c2c701010af62c7851684cb0af415f8080831f161c28e4169864e12e405e8732808b1e5402284ff0a06140427b85690ada09dc132818f0fbe12ec161845702d210642ce822d030a050c5b380dd06f22c7c17c84bc86f30f1c36d851d037a161c2c78541086e0a3a0b4c3c706f235a402580751676112c0b44471878e17ac36242c3808a14042818795078e31ac13284bb031e15b413b84ff09ee15a4116818505860afc2c685910b12112c04081e10a82088451d8a7685870a7c1e3848908e10616116818484cb08b42b68277008a140c28084ff09ee15a41308265191604fc5c780e3002e02f426380dd08960b0a263c29f0bd6122620c85b9090f136c38d40458f2a139c27983c70a3621a4475858d173a15a42b682770912064458f880b15b611d420c8457008a131c1bb8487168a32040718baf142e0a7c35f82c1097b1c6429086dc808b1e54273858d078e1cdc279851b11d612240c8847515b61064434880b163e063c0be8b9d0ad20c9c25e83630992089c30b8045018a153c62b44c991d61abc2b682770a82098c160886911d6119c21b8a7689131e5427384f30ada09dc1e38b9d0ad219c426482650912322c53b48318b1a11ac28a41fb85da34f20c2c18503f520ae04088db17a920a60af88ea904f163423785148f2b136c26f8794887b10f420045eb99f60f344128472880b17ac202481d88a62b6a265c5010652132a40ccc690766342a403c22d058235d413484651916038c1488015191d1fd620e8712873f15a41018205073d0fce229849508e611941e043cf991609a211dc3cf019208ec1f9472f900e1cba3c8c7f50f21205e23a84c508e520565eb85fc902708b40a0813d03f609a2408cd5d04d10e1615982930a8e11442c98811070a2a2a408c2b3052611942d48ba105b9203627985088223117c0884807888e1e4a368c4650b4d1af6232838505b919fe06486d0870b088c1c246138362159c6a08c6903fe11940814385950a2a4c54342178a721af20d8c45f070901b604c806c82e305c468482170cfe184c0d8480189a635ea3fdc31f019919be22f8d748467117c3378233087d1fd6224872e8fe72f8c2e847ed82e611ec11489631aa11fae5478bc51ac51fa62b38c2116d6168a222c41908891f9e178843a8bc304042f045d188be168a1c2cd610a5a14dc15985a90526343c53a844b070a10ea0dbc45f08e5054e01481c302a6016c2e881b68d5f1abc07147e585360b823f1c51307f51f8618f806a8fb711345fa47d5909a109429b8cfc815f02bc3e8c42b01dd115627a84548f9b046c61c81168f8b04ac0a347a1811a2dd224bc3fd092d1dbe228898c8ecf0a1c2a046158c2a22cc6268a2c8c2b32dc30a88ac8363134c0d84739890a055c24f410b8e72042c084891a8e73000408388e88e6f161c28a40078212001a399c44b08a20f82396c8f1021a26121ddc8f713122edc4b642a985da0d94154405f80be0eea377c38d076e017e577805e8db713cc0f046cb88a2101a184c3ed005e0c222d2c5a508cd) (ReplayFast.packedGroup 6 0x360068551044a00442b886a10c3e095413040bd8da6111c384400d844a0044006870a805b02f4112801104c615442b886a10c3e08a42938c4f02d6003463a84f5005a2b44383402d8daa22241f28d570db100362a885710d42187c6278527005a08a4275847d0cee05b412f88590d2e031c174800d0c82107c18242638aa200442b886a10792114420c8229153e0314203830109221c2c4ad8261883e1bea05ec011044a15442b886a10c3e313c08282291a62097c05e870a84bf00b42b886a108fa19dc0b68697015a0ba42da85e484ab32444ad424582e634c2112c2250dd108be63f8c6d024108961178225002209142a8856f0d42187c68d86de848b13c42a8856f0d3e18a435386810d42187c1148d31189e05ac6c8825505c611fc0c48963048a103c25b42558a8a11445ef42358d9e1bc2117c753044b1544008856f0d42187c112822f0b7615442b786a10c3e0f0468d86e2845f00441178225046a00442a8856f0d42187c62780c515b22f2464d842e846b15b413a882f063d08be11280110aa215bc350861f045216cc6a286e2844b00442a8856f0d420f240b98890840308041cf41b9857e204a0a2c0850289038612a80e0835708042d841a58122201204ac12b0129064e181870683230ae439e41518e761b0422387a481fb1ea439f40df84520f82011c30f1b1900460088295101a008a05ec545063d008e008802309e602f40af874c817b00440d583c701bd008e00880df004601d403c83cb064d008e05e807d002213cc06f83c3004610642738a5f076211c2011c0df002203f4325800f008a02f4011807d09e636541e181f309ce297c27b83b100960ddc1808475008a110c112826117d6155c3508bdd0dd503f6022801109e6037c05e8d9500460f0c0f9822f0912069407e84190db6139c10983b106ea0c045f084051892292207ec01109e6037c05e8d95008a008c24483c303e6069400884f301be139c27b85570321008e1e1807f09e61404265851b173a064c2678022817b004406f80bd02a206e432582c501f906e600884f30a9e037c36d815f05b215cc3508bdf0cbe110c66784db189231d44c940bd802213cc06f81b90c9608d436d80bd037636420dcc01109e6037c022856d0372121c36d84e7042613dc12f82ff0d921a6a12fc5b90c5a0a8c0c841bb9642072c15041b9808a0f6400840fd852a005c00781bb1b0206e407e80808323101468a84d482a313cc5908a930a2d02f61e387888023054412f84f10a8a1d3406f80bd04be13c40c88d95078e0044131837b08322a0c38883ee8323037c05e825f09e236540c843ef8a9e0b445e442cd859a217c46f897084bf02f4008825f0a620fbc210842f93521e9a210c01104be0fbc2a787f5190d0fbe26886710199097e56c801104be0b6626d87f484bf08bc12f42638a3a1f0c475880a832301142b68273078e098c2c6858f05c2143c5428adb08ca0642131c3c70a3a139c11184fb1512098a09bc5a10d7902f600880df026e02f427883c709ce1e241d98c6a85a313b436f41518ede037a09bc0df017a13c44b98011026e14141e384e70f120ec41d984710832054209bc0df002202f402283c717fe13c4273878907620ecc27b856d04e6226c238841908ea164409b82da845f15b426f41a589b610da0a8cc31008a19b208fca4d1b19004606f876f01be047c22180110aca13fc551829f078e08bc2e8851b0f0e084c16884790c6a10643518cc08023054406f8045002213c46c8816b078e139c40e8419034a0fbc3bc4011823e110c06f84bb0021069627b8bd90b390046243804501be05440be856d04e600441e38beb0d42187c0668775085e346c3a7416384e60b6208fc1510ea6054406f83c709921082008c3c70fca069419484cb15ce047c0088162834b069411183dc88432b64210416382c60dda282c74308921eb226fc4db14da112439e442f94721aac31b85570dfe10ba26ac04509b61c9a25ec4eb09da1d8a0a8c0df017a2f0c6c8816b02a20114227844307de12ee20c8ada889f1dc4224872482a31b7c0a88d1b07de189c20e8d890b09054602287250ee2032411e84ed0c4102f60a880bd09b61d6205ec44301be136c2278adb083202f2227c0450ee9054656c81510dbd10865e48551084105460a8804509b61dd2210c045055e35c2202c04509b61dea01fc44b007d0f8622480c9084100fe29a803e870713d41c143d98ada1d821e0c4f307070a54284431189da1d42185c951177e22841a688a8858f19cc44c834914110ae622387ae845f159454784ff154631bc15d82b9150a2f1428d40f381a6000206fc4df0df502f60b783ee808b03cc06f804507b20c3c2788b77089e08bc6c6899d104236d41c180bc807f14ec22f85e90ba100ee01d803f02410ad62408c9305da350a130c4d50de902f65bb85670a8a13c422785051b6607fc2d382b5017a050404083c10fba165a079c0df008a13c422785050ace151413080f309361cdc117830b0a8202f41648383064e1e0454183e0817b15142b3849b045e15040ff8b770b4e0ad405e8afa856b30ec13440f381be0114278844f0a0a07fc5bb85670a8a15b4651853d090a36cc2de82c7056a03cc16483830fba1472079c0f319450b1e02280df04c213c422782c7080a1684188444f8a2a1fa428b440581be)) (q (ReplayFast.packedGroup 6 0x12ee0f58148896f02342d744b591e2285444f8a19003e0e4402f44b38cfe1bf2255c16f0eb9128e010883284b30b9c12c8cd700b9128652e82f8892301c42f6448b82e605bc3b44441845a11040784489802234ea243c3cd0145113e136856304ed0eb6163870281ff14d429e80ff142d05762788cb10a2a31f41d68d53194500562a2801502ba10542b5429182b60a42226ccf505ce2fa221fc3950c9110f6090811d016634a220fc16f0ec510761cf8b9705d10fd61fa833b06aa21b21ffc38d0d390ee619b83b887ef00940248915011a26021fac987069221aa1f8c51111b90fbe029809f08f1066e0cd810314ed0f9662c889b17fd0f861018a90879f0cc419780790e610e265ae8c2d0b4508c6118848a870702341fa431388a211d217ec9c507362732147c127024a25ac645897a826f1b4c09b870682170a3c1af8337021625dc08588e1121d0b26475886908cd06ae27881aa857b155453586c709650aee18a82fe856f14cc1f442ad80f601f428542a1865618cc1d78c6a851700646a4428982fa031a131c63915310986005823b8e1608ae275822a84531e2c383419183261bea0c2c2bd05660b720c1c401087a25741ff4163889a098a016c44d00590526049880e826f112411d40ff829209a2063c0c701fe04dc15b88190d7e0e2209bc0c701fe15b40b1829b026e060a0b1c16305760a6c0c1846304e61b0a0c1c29b18d60f341f241638b52118c2328a85057a058a07fc56d018e0a4c1598aa30c2609cc16d40c7818e15b407bcca104e60ab458240c7818e002c56c822a818f002c3dd80c70016060c2b480f70ad201142a58ad915ca03fc0c840f79812350407b8c7a8307002c0638759008a2b7434f8a3d0d421a1430f8d45044e0a4c35740c78022031a0b2cc510931031e2b680c702e60fda063c16500161dfc063876a82cb002c0b2818315ba1a8430f818482cb2b74350861f02ca1b8a0c2cd1b0ee905961158245059103f663a81750435002e6c8800a81e308b41e7828a8047022c377400b8ea608a400580230ada03ae0ff85670582201c13b8184804703ac07e802304c103ae07e845101e20044305856f0d4e1a0401184f1001608a42a2856d19b2142461880eb02ca0a845e4416581fa0c4c228819517ce223a075c27701d503c607e83830452002c00880fd0046223c29a85450ada11440b282fd191603c20b2c60b0ade1a9c3408165054234ea0b2c16506210656080826282cb13b4259875a81e309dc0784151883e1c1207ec545045203f40a889a103fe06542b3822d052a0b046908d7519b210c4223415181fa13d411480110a8a05443058571045a0a5466c8521088605920a8c41d01fa0a546c680110452182c2b786a10a8a03f427a85210ada054432f830114fa08b40b2c7a502ca1eb207ec3f1045200442b683e107de110c07e81510aea19bc35086a70d3e14143428681147a08b427c84b50d161664554818706fa115c14f8289087e14dc1e743ef80222b8c1f0c5831b120f84369416d8f220c4457240f18a7618ba005c44f043e03c4005822881e31d4c227821f089e05b41f7806d002203c21f7c2d7090d05b6227821f089e08a46048c2b1b0e0fba075c4a101d605b2243c4f10a11113e1148293055a0b721f8c41d0e0d08a611483f1053600321fbc27313490fc6278854507d108a62438707083a36444d08197001a15b4114821f0be21aec24443e181920fc2114c4870452113c6c880111b1e0f821f8cc4b1ab215ba1f0c3f10d4215bc291854d07c21ca21f8c61f0cbe0fdc1f885290e3d0f961e283e4845336444d08197001a00442a885710d42187c1148a9f0192346c390821f0be21aec354448984e61362078cd8d01e223c2243c451001a11fe27884718a8a31c202fc08b00bd11662c881e6888f20446464441988a3682144cc670d3e28f42a58d3b051203f46c2843a859313bc3a3419d90e229cc0ce41e189e20782161c2c905850f6e55d8b3503c50dee279859f0b421faa0dac4f30369071e0e3837a851f212c1ed800085131c445e741bd8d7e2a4a0cdc07b037a0a2409d828e80ff01fc0cd4437985a217428a4421966e294c1e6851c881f01fc6b343c38dd20624386430b87860c2a202cb7308f103461fe80d087eb04240a9439f87ea0e7c1ae835106ae228a174c6e7161e32fc17443f5873e0fd41a9834b11650fd6453835914490e7e1cf83f5069a0d3c45a43f591620d5451a43ef89e2121425143e59512147a1d8c3b110fd0f663df84590f650f2e1e584ab095a283a1e5c9c509522742187c30f110612a444543c3878622141a989d287870d641a58880876327141a189c8873f289c511835b11490dde5738c1b05b90c9e2618c2c861f12ac457430b910e27541a789da8607072c6c9414b811a052a17fc30b0c290ba65878cb485b328cc51484e113c103c60788984858f0b1c16c42b98bb20ae45ad889885b3227c50a834314190afe5ae8c2d02cd08ce22582328573327c19b889485431cbc2a782b9054212cc223874285731e5439f42a18f6a1e4c25987b084eb159c2e8426387ae00b4177844084bf304c33386b6836f112c0db42558a4a0fd2112cc7f10fd06d65908905010105462c1815082db16442c78bd2805b0f5c4cf400d8dd200341128011005a15b40da80c78aa215c4350861f1a35) (q (ReplayFast.packedGroup 6 0x32ac09489cd13820e942ef8b6b137605144de43bf92fe02bc43f80231386154c3028acf0c1e0cd406a84fb13950ee6229847918d634441d842f9803e0d6c13140a186ca2d5a02dca4d138500ae5fe83148047008c043897e80470414001802b1396016c4b382f90bf602845c589c9138a0cd41c7802285f3041443f897f05f60b9630282a9959e2c044e7405b8056272c082800301622bec4e68ac710fe25fc09581470c0a2b3c02d860e8057000c01582a912f20d4c30785c50c0e0a1e2a9897e8057041414389c5067200aa16fc439162900ae015800304c60aa6563887e850f25fc0158105000601742e78607028e04ac09489cd13820ebc64285df050b2d9c62f4283878e2982131c60f010a2bc210ac87f0c1e0fec4388acb11d907ae049860f0b82172c612414d90fe025634c812b0126196432d8095159e181c307814d029623b410a898f159626f206dc00301b607bc4e88b671381070643f8acf038107465b788ec8383183c47683fb16d221c20d2cb8b10fd04be2058b55139903861c88832817f102420689cd15fe259a05dc70f09a21c3205aca61138d02be0018ac6812f14444de40899b462712041c35b139d015e045805680c3000c5bc8ab1138625e4496810715f6018419a837306d6272417e809300462aec47640618006014a02dc0b1092e270c00f8047066a31841a78a61139218cc64589c7035225e408282588007074400180611399015e358805c805304244bf40238d621f02001c0570a160f34041897f0146000c4e1802910fe0fdc2e28607028e016c476897f011225e4083892d0072015c05a8023019d022600189c30a160f34014887f07ee16fc31c802300ae272403a80bf020634ac131405b8006270c28583cd005221fc1fb85bf0c72008c4bf8057139201d408481eb12f2271c05f8103085633c2014c02312fe015c04b88ed00520434496803314e100a600189c3079a272404b88ed013a26f402b897f0146142c3e085c90ba617d432e812f13a200a4070828301ba259c057897880530f344e4809711da000c4e187c10b9e181c04e89bd00ae25fc05180830051008e00189c300ae25fc051850b079a272404181050046027404b89bd11da1f042e785d30c0e197409789d1094200a659589c08047041400189c300ae25fc051850b079a020c43f85c307ed000e02b897f01460f344e48083011221fc04e8097006e26f44768003139634444e2838f004600a405d892d022e009c0e0805b0b9206942ea89c103e20be44e840bb86e231b2014c97f011221fc01b809711da000c4e5802306e2344404e80570a7a14e42858029139e133439a8c89079500a64de897f13820b7c3954023820a04240868979125a0ff46994003811221fc04b88ed013a26f402b897f0146142c1e689c9010601d4014810903d625e44e381c1071a008c1438003146e26ea014c08910fe015c4bf80a3079a272469f86090cba02ec01482ed0c36271205dc3cd139225fc02b80a31a7e180c2e5808910fe025c476808300b9028e0948127138203844b34029812e23b402b85390a7e207c0148027131e24b405a8baa811325fc03a80470176259c09380a30b8a171c303865d19920a144e3808903d704340f54285879a27241c6852284cf18ac4bc40bb80ae02ec57d42638856099a0e0c0570a7a14e429f881f0382098a133ccf1138d098e3b389ba814721fc285860f0113028c476405783a225fc02b887f003e022428588410b82171c2e5865d0a160f344e4808300ea334c02e83b7125a0e3428741eb89f224b202bc0890a160f344e4808300ea025c476897f00ae270c0f58105021a0424496897909f2092c4e3842b071a098c67841eb812e23b41e689c900ae270c28580830f820efc2e9405780ae0aa44e24057879a27244bf809711da015c4e580750c36195c2e58cd3125a1034133405781120f344e4808300ae27141c781eb11da0b944bf84b9138600ac25f89c1139e0ee432c86570c8e19442e580c1050a0f2c21580dc897f25fc04e89bd0a160f344e4808303de04a452844b985ca0dc428586fa85cb07ac02b89c511da21fc1e689c9071e1492142c08300ea334c02e852f0a3d07ae04b887f013230dc4de405780ae07464768097014702641fd40578a160f344e4808300ae26f404e887f01461a944e881eb1a4e07420f5c3cd139202242858083103e12e43e981d199ea271a051c5310cb1015e04483cd00ae207c03c821303a20dac05141d196ba0b9425f851a811327340e888ed00c325fc1e689c90a1605241e689c9072214a443f809d137a07bc0f589c11376148c32b85cb010601dc044898f179606fc142852700c114c628584bb959e183a0e8c9cd12fe02644de83cd1392142c0e884bb1375074604c809700ee13640e88bca8a530f344e483910a4b142c0418b830a49149e08489788a4b142c30745238a160f344e48083076d025604a86548a170f344e48079066a142c4e5834b067e270c57589c48a3f24b4287c4f9138d142e1e689c900f2142c4e7834d1776270a285c3cd139227141a089ce8a0b0d244e7450186aa273a27dc35d139d13e6082810912f202cc66e44f582561382133c26712cd138623689cc89bf25e426acc8b12cd133e3fc859289972bf468444c98ac210a2261c2091a2616921e8c3d10192357a12ac66304a9) (ReplayFast.packedGroup 6 0xcd419b8a61138901364bf80570732013a002c023125a0014476804d001204344bf404d80ae02c4042400585de015c011892d000600f40348105009a21fc010805d066a0db44e4808f0092170455a8005063a0f8c06580a70152137a002c003174a05dc0028d53007a000c03483ab01f20e1a02ec03d000601a45d282ef062e115418c404d807a000c02680578046034447680c30062020c02b89c306ca017202bc05701a223b40618031000601a2041c083139a038606b89ca8187020c4e6837d0185020e04180131b31020e52289c301a223b4001806900af04144bf8023125a272c02b8979015217942f1812280af272c02b89cd0872020c4b3840d0229020e02b89cd027a0eac00180b9170209946c14057810627244e580e112fe04ac04981470c12197402b869881c30344476837d0186041435d408385be020c4e640d788122712068c023125a25fc08680d10012273406b82df12f1035e4bf8023125a043400489cb0152049409185e30bca039c4e18603070217dc3e840d186fa030c011892d13960434004840901a1030e4e589c7004624b443f8021010603844e4408b804624b409c826712fd020e4e584090506271202ec2ef17ee29ba02bc33f01862712004c9c90116008c496802700ba272c02b89c306960fb43e084330b9a00240b0405780ba272c4e48023125a009c04189c7071a015c1ab89ce8107020c06189c912fe07ac43f836514c1020e02e8023125a009c4e489c5071e272c001883302aa21fa02ec0831392022c011892d004e035c4e2836b14c2271c1c684e500b9035e4e48023125a009c1c780d713860cdc02b40d78106000c1b880548107008c496802710fe020c13140b186c62982041c9c9010621fa057c0d712fd02164bf804f938a000c40f8085009e21fc23689cd016223b4018806b063e1aea027c085138a0e84011892d0006023405785bf0b8a190c303804f020a0434476837900d1013e00180ef1386273c2ed89d10a2213d408789bd158a02d402740d788da035a077c2ef025a035e3e289cc815f0234011892d004227142828048810b008c49689790152041c092808510fe008404680af0c0a180c56785f7009203bc06b8c60815f021443f808d004624b44bc8125015d02164bc8023000611bc04288ed00621f3403440e7804624b408380a91396039c2f2887f0212270a091c023125a17e408c411594de2712087c205042226f405a89c082130bbc01b836f19a9039e011892d024a34fc4e4808d195609744e689c319720e044e2842b068e18aa06bc42b070103463ff89c4816b024459540b192fe0e6c011892d000604ac043810d0b5e07a456281390822259a042c023125a25fc08785528083104426a4029800600a43d1802905da2724011892d10fe0084047804106560e2c4e7835b170901064e4887f011e008c496802100060cd41b180490b8a171c303865d00820ef41c583931636020428189d0808311dc01cc023125a050409e896712fe25e408382fa80532724011892d138600a40208123010a21fc48a808f0b8a181c01c8391139a04f44bf8979015f041c0a34039939200e443f408580fa000c10340418052270c4e48023125a000c4bf8093008221fc1a78915006617142e389c70c0e19741d48d2701020214073896705f6041c4bc8c850d322732042c20107f50106011836b14c201044b38c8b00c101064e489c7071a024c011892d024e2d8c47686bb020a193417d4033922a2c2c1ff40299386272c011892d07da273c52b80110e2d008e01180b50066259c05880291392131c52c887f010a0342014c041138a0e8c1e3832b0082271401480b500460bdc60180d68067008c0018033016625e408480af042a17143038b6f12fe154c47641098052270c05a89cb017f0d444e740338052270c05a89cb000600cc19a8353034900ce01180bf12f2042443f8033019d04264bf80291386008c01285c50c0e154c5a488ec81a3075447640bf817e273405a840b139502fe01480b500462eb460180d2804b0094420404f82762702014c029138a010605a80bf139500a60208003005221fc1b2804e805300a46d189c8805305144768029010b02d44e583590c1e171c32e85c50c0e021401183b707220e344e689c71a560a1c4bc40298046000c0e880b312f20bb4068836506c221fc4e789c900520be2068c0b112ce02d409789ca816b034408a80b5160e270a05ac003158e21fc0a288ed003e021405a89c908de11b44bf89cd02560a944e3839705ce04244bc82590296092c15486528497271c011881f06fe10ac125813b13820b3c4de851118be09fc5b94259810a0b92084c10904b10a96068811514c102d608a80d100062b1c43f8039071a02d20a2c00300462dba068c003158e21fc4e280d113920ec41c780391386023c0118003177223b45c1860e81a30454011814501a2270a0a2c97f08da27340958003158e21fc04682fd022a271419e80250092171456784110c0e259c0a580b115c2038c5ac86bf138219241528704822b008c21180d280732454585869c8047207c01188ed000600e43f0402b949a21fa011c1050046270c057887f12fe00ac4e483b903d500ae1df8979022a25fc057887f0046270c229814513960ff41b6802a828b021408280031b4627141a3860f0b8217142e58607028e)))) (q (q (ReplayFast.packedGroup 6 0xac0128039066a0dcc1b3887f138a02340248acf087d00e6013812b004624b401c8b6311d900e60128029007227140268cf918c101360158023125a00a44e1802f004e04ac00289c7010610fc5678049008f010443f40398006207c3198013182e01a461c83e8804b272c01489c3000a271c011892d004e011c4bc804f072e04ac015802510fe013401c404f800a271c01489c3004e0e5c095802b004a21fc1b480d6809b207c2048c0d138a0e8c319833105ee35ba023c0a9020e10b42f28ccd0c1900ae0138003005621fc02380410e962712020c02700461024020841100c2272a023c36906e60382018c409139500ae03781e90052270c00289c7004e0e5c018804700562712023c33500060d9c1d189cb0816259c0268080806300a44e185010052011c018806f004624b44e1802f004e01242e28607009e271431982f7015e17bc08284b2809f01bc00289c7072e0c84015cb290822259c01589bd0a220f2c4e7404d800a271c09c8ccb011500c643f89c3004624b44e583ed06a61b2c37e402b800607bc0f889c1169a2742014c029149a21fc4e78349011100a6014802b004e04ac011892d004300843d04029804624b4082810d0be623b2013c005138e27340138395071a27144e480291972270a014c9cd005200144e38027072a271401889cb004624b4026887f004221042e0863d07da0b9c182404d939a00a400289c7004e0e544e2838d139200c44e58023125a0da45ab89c307da00e40a08b5d0c6615fc00b8403139e1e7402280e88073008c49689cb07da259c0538c7f12ea23b2018c9cb066a2d5c05f89c2804f00a44e68027006201344e440318052272c01384fb10fe016c01489cb017e009e01389d1009e270409489cd004624b4001803110fe00840468841011e17140fc86070072344a018c02713a2013c4e080291396273400289c7004624b40018057006207bc0fc89bd1a2604cc09e898f12f202a40838067149a273c4e1848f05ce179418486410bcd019e011892d139a009c4e88003009e270402b803103f2344c09e8979020e02a40a08967025200a44e589c9055610344e180a11389015e0498091010900c64e6802713a20ecc02789c10252008c49680030bba17542db860100ae23b40188095020a041c0338979037e04f40408205043226f204ac1290baa180405a8d3f010b26f428889c880af04a4011892d021a002405a8096804f013c4e08129004624b40fe8057138602144768027010e002404a808f0055025604288ed0012015c4e180291396273465c89c5068a273a047caaf1081021602b89c3009e27040fe89cd103e02144e486610be60a742798a4e810b04a400180930b5e01760828bb880af00a44e5804f138204a40fe802510fe008c496805700ba23b404389170bad017619a8c7e80af00a44e5804f138204a40fe802510fe008c49683ed0602273402b8093010e02444e488ed137a00c40eb89cf00ba18ec32185db138a0da4529846b131e1294203879a80bb00144e382e7004624b4184848f16d2263a02bc005138e04a40fe82e7004624b41f6802f0c9218fc182402586a602345578024809f2734027814300060e9410480050509013e01489cb004624b44e4804f094621fa027c0291396272400189cd001223b45b389d1009a013c4e28005138e0bac4e78c0f0c8e196430d404f875e0172026c9cb066a0d2c19f89c316ae2712014c9cd0052013c02684e10012015c1d8405d800a000c52e81430412317a026c9cd08da008c49689cd010a21fc010808d009216fc2fa8acf00ba00a44e2800911da00f404a8967024e01340474095939a017400488ed007a00a44e28005138e0e541758023125a021443f8021011a01242df8643064a156456784190006207c0a0808f024a028c0948979138202e46068b6704b6274417984af0036053c2d680ab015a14ac1ea408f800a271c1ca80030baa07a406d8081137a0ecc4e88b71186626ea042c05d009e000c02a4009804624b408680088107021c046822511d901764e1804f000a271c01489c5072a008c496846d1392024c01983b710fe195c2e58cd300af31fc476404f804624b402789c3005e0cd400289c700522714175839508da109c4e48093076e1964323863f139e030418384a70175013e19a8005138e00a44e282eb072a008c496800306da0dc44e4887f139e024c0108049038216fc2fc8643064a0f2c5b389c10252200c4dd8d13009b04f408c8978805300144e38d11138611b44e4809300520cd41b5887f122a171c32e8cf48053008c2368d11075e0cac17b85ef00510016011892d00ae25fc00288ed021a00241cc800511da25fc011892d021a00240278056800b25fc00289c3009a2724049805d07520eac4e289cd01060cdc0958147020a1aec0a6405d810a01344e4897f00ae008c496805d011e27145378a61190a10ac1b589790c5621fa047c08500ae008c047887f0d76218c23481ed087236aa047c04d139200144e189150b8a181c1c7808512fe024c011892d000600e404081e9011e1b844bc408f824a041c25b408592fe01344e48093000a270c4e6812b0106051c08286bb10fe0d3c04a4083800a270c02b8605159e245443f8083106a2712041c00513861814567891510fe27344bf805700460104208806180c2259a02ec0051386) (q (ReplayFast.packedGroup 6 0x16442298539033609440dd8516803b001c01584f1086e012400e87d500be0bc400085450aee150403082b700b10186000802b09e2001c02487d505e22f34278802b000e10dc024801d00be15dc14987c880bf00dc278800100ae001c015804d0a8a295c4c18a0b02561bec1638cdb18722d8c4774049806200ac02680d516f9007601b800709e200ac21b80310faa215c6c3801c807b089c3a68136803b13c42de81a7125d00060188387000e00dc015804d0a8a14f429a8483090a120424d8a7f04822e642bd8ad714f600f400e80e319160934072807b14ca323c69a824f055a01241af82d900b2000442b8927128624cc349815280b312cc26b82e28093012402c805b89660c8c17140598002218448f892b122625141c18934809313c402484ad05c6017c030884e80930b3402482e30e6a0d24428404989520c3c498834909650076018800714fe151429e802b0a6a2e6401e801d09062b5c24082410936121401b804d09e2012402c805b00be241a030c1a10b7a214202fc4f1035a069c2de892080b7215c0d6892680b313c40268037000e12142408031093600ac1208535090629fc56b85450a7a2e6400e803d00921bec02c805b00bb0c8c386405b909221b44338879021a049c35981bf0386348c4464059869206b40d385bd132101262ff8413009226e40cf85bd13b9012609a8049082223ec4c589b5021a05bc359404992ca067c2de8968806313c42a28007093a14d4018857908de31c42788545000e127429a80310af211bc66c84f1094a1e042788545000e1294663849d0a6a15ec01883cd0af2336c0248517078a121429e84f10b7a1f240de8749055a31da024c5350a76074c16b878111d6307c3e480e301fd00c601584f1198e10dc01b82ff0df5001e3878037009a13c42a2800b002200c40df831f02f203dc13b889f130a2864095804902ba27fc50880590d6a007c4a080d3019e142405981d3039e001a00fc8f1003e261439686b280b328644c2812b09e211d428e8a1508a20c0c5b480d313be23c461481f50c89012601884f10a8a004418f80f704ee0124026829f00b211d428a845109ee034c521826f12810166005803109e2004407b827718f20164181851119fd0166005854500620c7c35a83c509e203dc006804902f200ac02685170e92331c2b480590b2211cc15a842907f2094c13c405989e2151428481e305022e62024c031009a01646508c6904e500c60268049006201666ba800c8063002c2788049009a00c415982170b4d012601587530022013402482d1017a2b8a024c0110832012423940578ee6127a01bc02b009a13c4210849f1b1a120c01b8a4d06260c5a015c04d0ede0f1c6358477084e015c0f0802b00da0cd4387800b00222cd450a889f130a23c450c869909761962015c1bf044200ac005801116d22cd425a402b81a606fc318893f127a0e44325800f00d2012c0158853003e017a02bc04d078e11dc213805703e609da02bc04d078e11d42218477084e106463581e10ede0cd4036848d01a609cc13b874518d20b5402b800100b60f6448e8953129e021c3ae84ab0e821eac02c844d1a71016e00580110606247c4ac8955126a25140fa814880af086c318826f09da1222027c22d088d013602684f1009e016c2318b210a2e14741e68a92809f0134278807d027a050c232804f00ae1e246c8866503960a3202bc143009a2c1402b404f8a8a0134278851d08d63362026c4f1009e013402e8b6d169e0b244a5405d809e13c402e82c900b60ab428b405d809a013c278890918e6157c283846d0f9214740d58806809b0134387404f809e013427885451062145c28a846d171a295c387404f809e2c5c09e8b3b16ce13c41568d91006208e2027c4f108ca013c28e81850a0e2f12026c00b009a11ac2c884f10062147402e800d1a3a0b2202ec4f1009a11ac28e88310766002c0188223150a2d9c09e8238809b11fc026405b96762c6452f404d89e2002c2b6800d00ba2ddc232804d03fe145461d85a100b50176278800b00622cec164851d0a2e2c645b3813d0521016e3c0841480af11ac2a28b73052a23aa027c46308ca2a12026c46503fe2f12024c4510886054437b817e808f17fc4b78347081628c2020cc790fcd00e61588c96800f27fc4be898513be27ac00388f080670f2c356403182b2348a004c173001100be0c685bc805718c40794029869a2152013c11d04ae305a012c1430665008e6328889041e010c5a940218ac21f22004c16f0dc5001622f85d10422169a001c97f004e00944e48093000a271c1cb812b1696009400488ed0042270c00180271392024c00289c7072e04ac014802303f627440f881f7137a26ec674810519bd008e0018025001223b44e2802318fe0ec2011cacf004a27240498023125a010430c887e805300944e48093000a271c32c8a5a8043000c012800911da272400289c700660892001c027004a27240498005138e0e5c011892d066a00a44e28003138600bc1738033076e21fc32c836b0c7e32544e540038052271419a8025001223b4013812b004624b4001836510fe01740104029804e00ac4e18029006100ae00289c7004a2724019804680530cd4012800911da009c4e480930256000c1b881c10c0a01740a34025804e04ac00289c7004624b401489c3005e) (ReplayFast.packedGroup 6 0x6c13982d5008a012440486a70c22013406984cf010e050440b40878a8609cc11f82130a5a14cc3fe82691572061c0d9404d90521624026401b8a8e16242a2858b05b604ec00d80871b6102262a1870e80cb162419484910f19013e111809d0a86084c2a2854704ee29a4417870f001a011426d81ad0dda1c6c0ed86f2803716242a2858b0a86151c2c380d30035009e24587ee8037006c01340238b0620040b98c9c803f00942a1821f09e60a644a6400d803e003402486a1009e07fc35f8085151e0004229829d00460c7c0af8081007601940c0404f809e01141e48001000a2b6432789a901122242027c0450002001425e864f085e0f7c3aa401f84c2007c279800d03fe021454786bf000a2c84040851909fe098461d82c1009d02260b9842e810b157c2b3870f001b00340008084810f34140634085851207cc61f83a7160a0f34544407f95ea09b2039c17500fd00b609481ef005a181c039408388c6130a03fc4ef076901ee09d813d1a6901c635f826c80df01c446e406d884a009202cc84d089e124a026c29b056203d401c811b023a30d411c404b8002044c06687b88093011402440379a4210c46ba403393ca27ec1678982804f1fc42c94025804a0134228804b0065009602684510a860a6c24a8025004e0fa2012c04d08a2295c2a180370d220a6c2a18a57009a11442ca803705ba1e7c012404d969e012c54b805919ce0134553885d0df60f0c18540598e1a012c54b80590df601b41918d870dd2065c27e406d809620fc17486fa80b3012c036896100b21bea036c04b0df6062c1f78053132a16342c8844b08ee0b7406e8518809731cc56d806d08962d040e6846b16760554025801316be0dd2036cadb039a2d0423581c680d3068468f406781a6018655d843c80bf059469b405d89a612c202cc68d154e0e7a02bc001062901361978331003201fa024c54f0ae1011e10283e0808716143348627046d010623d824502e6134c629403f899627a2018c6df0a8600fc18f8451091a1094018403f8a860c7c24686fb007e0c540c984f30a8605cc26e8041132a26c4503828b03a6113c5a38579104e336c69e82fe80831bec26e8173091a00fc18a819301a613cc28e89b1140e27c44a486b5083609b4453823f03460eec12789d6807f1bec26e854309e60a64290871103261c1c36980c9007b05cc11e81e504aa189201bc2d7080900ce0008031830614dc426402f83fe15f200ac3f5002900b609480b4805711941bd4023853a06d200fc00102f9000e0cc8002803b25541a78948800b19ac22f8a83003a007c002855f1a6a2e7c2868511079a138c09d8232800b2a0c00281b708be0f1c21485fd1b2e1f6a00fc45f0b5209d40d885d10a6e059c138844b0876349c0cc8033001a1ef200ec45f08960e841d387f2800b0074225845f016e2a0c00f85d1074e0014119401f9506117c2258537087606a46bb400588be169c002801e803b105c54185d1074e001422f85a7089602dc00e801f827620aa00eca830ba20e9c119401b8c6208ac63a40159316262419e886e80170a5409f40078aba0f42000c0070002112c005867d0e1d002e0ae8001089613c4005843b08be0004278844b0a8a0054009899d0ebe336455240158002112c2a28cd90002057422584f1001610ec00a801b08da0f34011845d06561d4c003801f003a0ba418b804317f61c3a00ec31109e2002c2a287990aaa0072011cb37023d007621d845718e21e643c8801d0426145c27b8d9c803f006c3a98001089613c4005815d087611b443985e1080100763c1879914c61db200dc001089613c4005815d08761174195801508c2001c3e1851d0f12202c6c88cc70086008c13983ac802b13c40008015089611c200ac0010896151466c84f10002002c00a8d9102b6304200ac4f10002002c003844b003a31e421d8457002a158c3de87970f7e135c15e401589e20004225800b003a31e421d8461178a00bc23680150036300c0ca822d04ee1d5a00ec001089613c423a845d0f11006e00a84f10002112c00583c5079a31e4020887308c22f1401782650202105200ac001089613c42bc884d07ca11b4020400b87ae0bc2003c7530002112c2a284f118e2002c000844b09e2005424e803f1346120c29d8cc7000e0044692843b0c1611743c483c7079a11b459b841d02d900560038011001615b42a284f10002148422580d3002a06fc07b81d903a604c413b81e11282261444f842909820a3c00f40158016010c003856d0002112c2788aa502f61e0418b815709ce07841e38475150605a452f8afb08ba2a142a4800d04ee1a1a003c00b00022fbc1eb80070bde06a406781010059001e2b680070002002c5f783d70a8a13c42908163061a0074230829304fa040413d800d0036097c0ab8014803b00042258814800f0444000c01d09e2000402b8031000e00ac011805d0df50076278800100ae00c400380370056013400e8023086e01243ea8a7b0df600f42bc8a2f0ac60394023403d8062007400384f10056000402b8023086e01243ea8a0d111e05ac2a284190aee00f45cc402389e21514011401d89e2000402b8007006200ac2a2801d0047316c5a78561084a0ad4178802314f6092412f401d800e000444784f1006200ac02680490faa29ec6c3801d08ee11cc6398579078a))) (q (ReplayFast.packedGroup 6 0xf2024c04900da007406980368093011c000806d011e0c5462d829b05b60b844ca820304460244229804918d502465ae8b2f0069023e008804680fb214c03e893a80d301b46d4400780d2001a046c06500eb000463a406b954e01ac44b806b00ea2832045cc5b008d01de553885d13f201dc4fe407580ea2822041cb4f008d01ae035807101062262035c08b113d018e031889500fa2802031c08500ee225a02ac9f9010227ea021ccc307da010a026c1910e1500de4a0803712722a9c49d80710106214c49e809f00a900de41e804d127a217449d401d803a01b401b8039003a01b40008c7500ca03f40be8c75062a06444d84037802200da00ec0c5011a00740528db7053603144d3808d003a0b84052806b00c62d9c546406b853603144d3801b08a6046c046806b00f204f40028332803b0874229829b02362d0c24a84190446000400d89a715762e94035808701260072046c453053611d4024845308ea0f141e683dd014901b60368046811701f450a4089885213242bd4085866e1bea041c3410df5020619e86fa80fb0d0c37d407b868e1bea03bc34f0df501d61ad86fa80e30d2437d406f86a61bea032c4dd0df5013619d86fa80970d5437d402f86721bea016c42b08cd00ae07d8708804f112c38440158ab6090a006c0150df5001e42781a7124100160028709002e0f4c003802b0002007423e800d14ce03ac016400d870a005c000801d000e00ac0ba800d004e021400b8007000200745508087009610641f9400d802e00bc2758688800f005c000801d08fa00143848067004e0f040178007001a00b201cc4f30532006c10f81f3187e362c1e283cd041600e4040401d803a1ee2025c01d0095011e00e870e806f0074318402f803a1eaa016c01d0eed00ae00e875c804f00743a0400d8ace0b046b981b9154608b414a8c8d0002009c5d68037001a040a014cd2f032e0664472401f812200b200ec0010475006e22980888033326c384401798e6109c37d802f00de00a417f8017005231cc026842700362d5400c801305ee31742af817b0d520c9c0328a90802f011c026846508c6020404c802900de31cc01784270df6109400d82ff16ba2d5400c80170026359400f8117003a05ec68c4029809a118c2328029008e202a014cc73084e31fc037802f0df6006c20d802b00520144636800f003e045c0858720805731cc2138ce6805301c4014834d066e23ec4da81c513e900a60158029068223dc0e289b080e301c403a833b13de26bc0e288f480eb27dc4db81c511f901c647c89f3038a26ca00ec17d01a6007463a80fd09ba26dc43d834f13610136026855f0b4e00bc62e87c905aa01c2026c1670abe169c0178c73084e1bec026806f05fe2654038c82508e901be6398427084a015a026c55f1a7a3174123804c805f31cc2af846d02ce144464c8d750f9100a64d681c511e5007e002807b11b60e74081401b98e600a4213841b003611b42af85a702ce0e9c00f83cd0119006e213802f057e0bd45758bed0052109c01782bf05ea006a017c425084e1bec00082ba805300a41108c730052157c01784690b4e2a3c02382c5010100be017807d08c601bc23a402f808e02041f88abc8053157c01481dd011600bc0388167164e00a42af81dd005e01c42d382c5012901c60028465010500be639802f0052121a017c0290116013c002842700a200a40458c6d00ea166c00781030abe163c64c8d210f9100ae4f8834113d900a60478a55004a00bc2c6859103be00a4038802b012a118c23b402b805e16342c881df011e2d3c0128a55005201dc0158c450abe03c4136402b805611da04ac081041236e2014c55f013611ac2d38167074e0b0c136401d803a251c014885a803b00744304093884e1bec0098b5505fd00be017808f884e1bec63f84250abe000400f8a8f09e60c545b6838905fe11b404d85a7011b0b0c3e4402f88e6118c232847901360204012855f005d022e2c68458801b00341184089801a338a043c00d0ff5019e006831e80cb00340764061801a1d32027c00d17bd01360068b9a809300345b9404582e6107a01ac2b90df5009e0068cd88023109c012400b89d6002a006c093009215142c58587001a00d40be8bb302b20f6a006c011018a003404385430a8e18c402485431576269c13b4011809216242c5854700ce161c008858b0112079c00685450a86009a006c547001a13dc0278457009a01141f3806104dd01160438543008a09ca026c04d0092106c130404d80ca018404687f70a8a151c026406580920dcc03240618a8e01242c4858b00c1022655d8048809f01242c48475174611ca024c08b011e02242a28547062a1bec0278048812700442c38516811f0f1c032408d8a8e034a043c065010e01942a18547098a20b2045c0650a86151c262408980ca150c2a38087098a1f5a043c5430a8e0f1c26040658022063a026c22b0fe9006e145832a8023013400d85450a8626543ec801102be05f424587ce809b151c00d8545062a0132027c35d06a620e2026c01b0df6150c2a384c10852012641b83551085006e044801b002220ba00dc01b0112013c2a1852d0a66162c13b827305aa01140248269163a019422040498a8609cc2a2824f01c6208c0078d0514e6206c0cf87d88037151c0448543066a16242c585871052) (q (ReplayFast.packedGroup 5 0xe00a8002800f000c00a804100060054004800d000e00040b7823d0c4619ec00986d7005e309c24c401388921c2c017803c801f00e4001400d80a6003403a804f011a05bc2768229076900361718005000209bc63a84d3007e0b4c23d82a716c60722001c01d0002000c0728d05001e022c696819c8007022c009801b0096001400183cf0662015c03b88928007006c010800d003e1b3417180130096016c4fd81890005007e00d8021001a034c02580510036008400680d3002624dc002804b00ae0cc449d890100fa00942368411127d004e00d8021001a034c0258005006e09bc36682a300a50036229801b0096009c00d802100960184006808900b200a43f1400d8036012c0068025006a011c14b8453000a31ac00c811b075e04f4016400d852e018400d8453020a0084025846d0a26004c006801f006613cc6d4868f18361362019c005052e0184229811b024203d40248c17041a00ec438401f80aa224a009c633002635945e3400d853e006c0258005001a017c03189e5141600cc00f845b0089018e04089e3140a0e6c00f405f90ca2274208889680b3006c010804b011201aa023c01b0042012c6b280470036012c06a404780c6022c19740318062011a003c007089d015e003840e80a7001c11a404f9682011a025c427008d012600382ca808b001c37c404195ea011a01cc00700fe011a017c0470cf20192013c297045d00960238581004a284c0178027141100be0178039079e226201cc02f004a284c0378aa7140500be0238025169d009e03d802f1132258450140258002009450180210099009602b8021884a011a00ec0d9008d006e52b8046802f001c02c8046802b001c1364011808e001c004801700221df43c2800100421e9c3e380410fda05c427483d30eca009c02740118022000438940118022002400380470042001c3c282a3048a187431480150e2900463b88009808e2bd4114804700021c4c018806500e5001e0238011007200040048047000e05f4036801b01a6009400e808d107a012c4278ba3125100760be806d0036034c00e892a800f011c024817d00da006c069826b004a01140348ab10636001c49586cd18ea017c10d4007808e014c024806d0036034c135808d000e06bc573892280d301b400d80d3124a02344d8405380da006c069884f011a21ea022c04700360124135802508320abc02280df0e45006e02380490536114c008822f00360074135806d00020c540be8009009a24944d888771aca01a403881a705420ddc4c8404580da0112024c04701160044024405192c22e8c0298051127224f403c8013010a0cb449d403d984e) (ReplayFast.packedGroup 3 0x1e000400380110026000c0048775052e0064015822d001a29da001c01300062b64041800b000a1112005c003000e020c20c80870015004e03380068023000c04184190021000e001870c8023021c003400d802e36a2005c0170f4d001e3858017000e00c2002c0170099000e000870b002e1234008800509a6000c25e8801086a19d40118a3d0d06089c00682971815000e2758005100219d451e86830016000a002c0170022001438c40118026004406486d2802700440b98061010e13a41f58042802305cc275805c801b005c0084009847e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21485 : (runProg 6 (evenMask 217) (s21485,get4 s21485 0) p21485).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h38 h64 h76 h80 h84 h90 h93 h102 h107 h112 h116 h117 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4005 u12 12) u38 38) u76 76) u102 102)
  have u67 := (R (R (R (R Z4006 u12 12) u38 38) u76 76) u102 102)
  have u5 := (R (R (R (R Z4007 u12 12) u38 38) u76 76) u102 102)
  have u69 := (R (R (R (R Z4008 u12 12) u38 38) u76 76) u102 102)
  have u20 := (R (R (R (R (R Z4757 u12 12) u38 38) u76 76) u84 84) u102 102)
  have u43 := (R (R (R (R (R Z4850 u12 12) u38 38) u76 76) u102 102) u107 107)
  have u53 := (R (R (R (R (R Z4855 u12 12) u38 38) u76 76) u102 102) u117 117)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s21485 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6302 u80 80),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1161 71),(R Z7741 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2185,Z3469⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6810,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u93 Z1484 93),(R u121 Z2535 121),Z3789⟩,⟨⟨(R u93 Z644 93),(R Z7043 u28 28),(R u93 Z644 93),(R u93 Z644 93)⟩,Z1712,(R u120 Z2857 120),(R (R Z4844 u12 12) u76 76)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z7418 u80 80),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R (R Z1919 u69 69) u102 102),(R (R Z3123 u116 116) u128 128),Z5502⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6422,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u120 Z1224 120),(R Z7801 u116 116),(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2256,Z3566⟩,⟨⟨(R u71 Z370 71),Z6856,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1558,(R Z2610 u116 116),Z3859⟩,⟨⟨(R Z704 u80 80),Z7082,(R Z704 u80 80),(R Z704 u80 80)⟩,Z1765,(R u57 Z2940 57),(R (R Z4926 u38 38) u102 102)⟩,⟨⟨(R u20 Z974 20),(R Z7526 u28 28),(R u20 Z974 20),(R u20 Z974 20)⟩,(R u71 Z2007 71),Z3257,Z5693⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6682 u116 116),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1358,(R Z2346 u125 125),Z3641⟩,⟨⟨(R u65 Z431 65),Z6888,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u93 Z1592 93),Z2657,Z3881⟩,⟨⟨(R u71 Z749 71),(R (R Z7135 u28 28) u116 116),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1824,(R (R u121 Z2964 121) u125 125),(R (R Z5010 u38 38) u102 102)⟩,⟨⟨Z1079,(R Z7588 u28 28),Z1079,Z1079⟩,(R u112 Z2061 112),Z3352,Z5766⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u38 38),(R Z6746 u116 116),(R (R Z271 u5 5) u38 38),(R (R Z271 u5 5) u38 38)⟩,Z1389,(R u112 Z2431 112),Z3710⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z6927,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,(R (R Z1658 u80 80) u128 128),(R u53 Z2735 53),(R (R Z4774 u12 12) u76 76)⟩,⟨⟨(R u65 Z851 65),(R Z7205 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1845,(R u121 Z3046 121),Z5269⟩,⟨⟨Z1125,(R Z7671 u116 116),Z1125,Z1125⟩,(R Z2131 u107 107),Z3413,Z6046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z6342 u80 80) u116 116),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1169 71),(R Z7749 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u43 Z2194 43),Z3475⟩,⟨⟨(R u7 Z337 7),(R Z6816 u116 116),(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R u93 Z1495 93) u125 125),(R u121 Z2548 121),Z3806⟩,⟨⟨Z654,Z7055,Z654,Z654⟩,Z1736,Z2868,(R (R (R (R Z4851 u12 12) u38 38) u76 76) u102 102)⟩,⟨⟨(R u20 Z926 20),(R (R Z7466 u80 80) u116 116),(R u20 Z926 20),(R u20 Z926 20)⟩,(R (R Z1923 u69 69) u117 117),(R u126 Z3205 126),Z5611⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6538 u28 28),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z7821 u116 116),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,(R (R Z2292 u76 76) u107 107),Z3572⟩,⟨⟨(R u1 Z392 1),Z6864,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1574 u29 29),Z2619,Z3863⟩,⟨⟨(R u7 Z713 7),Z7090,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1797,(R u57 Z2947 57),Z4961⟩,⟨⟨(R u20 Z982 20),Z7532,(R u20 Z982 20),(R u20 Z982 20)⟩,(R u71 Z2016 71),(R (R Z3261 u125 125) u128 128),(R (R Z5712 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z6724,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,Z1369,(R u62 Z2367 62),Z3649⟩,⟨⟨(R u26 Z459 26),Z6892,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1598,(R Z2661 u116 116),Z3886⟩,⟨⟨(R Z782 u48 48),(R Z7150 u116 116),(R Z782 u48 48),(R Z782 u48 48)⟩,Z1828,Z3018,Z5214⟩,⟨⟨(R Z1102 u30 30),(R Z7592 u28 28),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u112 Z2074 112),Z3372,Z5788⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R Z6762 u116 116),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,Z1393,(R u112 Z2481 112),Z3722⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z6941 u80 80),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,(R u1 Z1668 1),Z2772,(R (R (R (R Z4802 u12 12) u38 38) u76 76) u102 102)⟩,⟨⟨Z859,(R Z7225 u116 116),Z859,Z859⟩,Z1851,(R u121 Z3059 121),Z5301⟩,⟨⟨Z1129,(R Z7693 u28 28),Z1129,Z1129⟩,Z2147,Z3422,Z6082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6362 u28 28),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1175 71),(R (R Z7757 u28 28) u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u43 Z2207 43),Z3512⟩,⟨⟨(R u7 Z342 7),(R Z6837 u116 116),(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R u93 Z1499 93) u125 125),(R Z2581 u58 58),Z3825⟩,⟨⟨(R Z677 u30 30),Z7065,(R Z677 u30 30),(R Z677 u30 30)⟩,Z1754,(R u120 Z2914 120),(R (R Z4860 u12 12) u76 76)⟩,⟨⟨Z961,Z7494,Z961,Z961⟩,(R u7 Z1986 7),(R u126 Z3209 126),(R (R Z5653 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6566 u28 28),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1277 121),(R Z7830 u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2325,Z3613⟩,⟨⟨(R u65 Z415 65),Z6874,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u93 Z1582 93),Z2632,Z3873⟩,⟨⟨(R u7 Z720 7),Z7106,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z1816 u67 67) u107 107),(R u121 Z2952 121),Z4994⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R Z7544 u116 116),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,(R u71 Z2022 71),Z3319,(R (R Z5727 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z6735,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,Z1376,(R u126 (R u112 Z2386 112) 126),Z3663⟩,⟨⟨(R Z488 u76 76),Z6896,(R Z488 u76 76),(R Z488 u76 76)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2668,(R (R Z4739 u12 12) u76 76)⟩,⟨⟨(R u1 Z814 1),(R Z7161 u116 116),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1832,(R u57 Z3022 57),(R (R Z5247 u38 38) u102 102)⟩,⟨⟨Z1108,(R Z7596 u28 28),Z1108,Z1108⟩,(R u57 Z2089 57),Z3378,(R Z5990 u28 28)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z6793,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1443 u76 76) u90 90),(R (R u112 Z2501 112) u128 128),Z3756⟩,⟨⟨(R (R Z623 u5 5) u29 29),(R (R Z6999 u28 28) u116 116),(R (R Z623 u5 5) u29 29),(R (R Z623 u5 5) u29 29)⟩,(R u65 Z1694 65),(R u126 (R u120 Z2809 120) 126),(R (R Z4828 u12 12) u76 76)⟩,⟨⟨(R u20 Z877 20),(R Z7294 u80 80),(R u20 Z877 20),(R u20 Z877 20)⟩,Z1859,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z5454 u38 38) u102 102)⟩,⟨⟨(R u7 Z1139 7),(R Z7710 u116 116),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2157 u58 58),Z3428,(R Z6130 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6390,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1206 u56 56),(R (R Z7766 u28 28) u116 116),(R Z1206 u56 56),(R Z1206 u56 56)⟩,Z2242,Z3534⟩,⟨⟨(R u71 Z363 71),(R Z6843 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u126 Z1541 126),(R Z2586 u58 58),Z3837⟩,⟨⟨(R Z700 u80 80),(R Z7075 u80 80),(R Z700 u80 80),(R Z700 u80 80)⟩,(R Z1761 u102 102),(R (R u120 Z2928 120) u128 128),(R (R Z4867 u12 12) u76 76)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z7520 u116 116),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R u7 Z1993 7),(R (R Z3232 u61 61) u64 64),(R (R Z5662 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6622 u116 116),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z2336,Z3620⟩,⟨⟨(R u65 Z424 65),Z6884,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1588,Z2651,Z3877⟩,⟨⟨(R u71 Z742 71),(R Z7129 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1820,(R u121 Z2957 121),(R (R Z5002 u38 38) u102 102)⟩,⟨⟨(R u93 Z1051 93),(R Z7564 u116 116),(R u93 Z1051 93),(R u93 Z1051 93)⟩,(R (R Z2053 u38 38) u56 56),Z3327,(R (R Z5741 u38 38) u102 102)⟩⟩,⟨⟨⟨Z264,Z6742,Z264,Z264⟩,Z1384,(R u43 Z2413 43),Z3691⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z6900,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,(R Z1654 u128 128),Z2680,(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R u65 Z843 65),(R Z7170 u116 116),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1836,(R u57 (R u43 Z3032 43) 57),(R (R Z5262 u38 38) u102 102)⟩,⟨⟨Z1119,(R Z7616 u116 116),Z1119,Z1119⟩,(R u121 Z2117 121),Z3385,(R Z6022 u116 116)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6799,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u93 Z1475 93),(R (R u112 (R Z2506 u80 80) 112) u128 128),Z3778⟩,⟨⟨Z632,Z7017,Z632,Z632⟩,(R u65 Z1701 65),(R u53 Z2836 53),(R (R Z4837 u12 12) u76 76)⟩,⟨⟨Z909,(R Z7322 u28 28),Z909,Z909⟩,(R Z1869 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z5463 u38 38) u102 102)⟩,⟨⟨(R u7 Z1146 7),(R Z7733 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2164,Z3445,(R Z6162 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z6310 u28 28) u80 80),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1163 71),(R Z7743 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2186,Z3470⟩,⟨⟨Z334,Z6811,Z334,Z334⟩,(R u93 Z1485 93),(R u121 Z2541 121),Z3801⟩,⟨⟨(R Z647 u69 69),Z7046,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1726,(R u120 Z2858 120),(R (R Z4847 u12 12) u76 76)⟩,⟨⟨(R Z915 u90 90),(R (R Z7446 u28 28) u80 80),(R Z915 u90 90),(R Z915 u90 90)⟩,(R (R (R Z1920 u69 69) u102 102) u117 117),(R u62 Z3191 62),(R (R Z5587 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6442 u116 116),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u120 Z1228 120),Z7808,(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R u112 Z2279 112),Z3568⟩,⟨⟨(R Z386 u80 80),Z6858,(R Z386 u80 80),(R Z386 u80 80)⟩,Z1560,Z2611,Z3860⟩,⟨⟨Z705,Z7084,Z705,Z705⟩,(R u43 Z1773 43),(R u57 Z2941 57),Z4931⟩,⟨⟨(R u20 Z976 20),(R Z7527 u28 28),(R u20 Z976 20),(R u20 Z976 20)⟩,(R u71 Z2010 71),(R (R Z3258 u125 125) u128 128),Z5700⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6694 u116 116),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1363 u28 28),Z2348,Z3642⟩,⟨⟨Z436,Z6889,Z436,Z436⟩,(R u93 Z1594 93),Z2658,Z3882⟩,⟨⟨(R u71 Z751 71),Z7138,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1825,(R u126 (R u121 Z2992 121) 126),(R (R Z5011 u38 38) u102 102)⟩,⟨⟨Z1082,(R Z7589 u28 28),Z1082,Z1082⟩,(R u120 Z2062 120),Z3353,Z5774⟩⟩,⟨⟨⟨Z284,Z6748,Z284,Z284⟩,Z1390,(R u112 Z2435 112),Z3713⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z6933 u80 80),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,Z1659,(R (R u53 Z2740 53) u61 61),(R (R Z4778 u12 12) u76 76)⟩,⟨⟨(R u65 Z853 65),Z7206,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1846,(R u121 Z3048 121),Z5271⟩,⟨⟨Z1126,(R Z7689 u28 28),Z1126,Z1126⟩,Z2136,Z3415,(R Z6062 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6346 u80 80),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1171 71),(R Z7751 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u43 Z2196 43),Z3501⟩,⟨⟨(R u7 Z338 7),Z6817,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R u93 Z1496 93) u125 125),(R Z2556 u117 117),Z3809⟩,⟨⟨Z657,Z7060,Z657,Z657⟩,Z1741,(R Z2877 u117 117),(R (R (R (R Z4853 u12 12) u38 38) u76 76) u102 102)⟩,⟨⟨(R Z943 u3 3),(R (R Z7472 u80 80) u116 116),(R Z943 u3 3),(R Z943 u3 3)⟩,Z1977,(R u126 Z3206 126),Z5612⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6542 u28 28),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z7823,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,Z2295,Z3609⟩,⟨⟨(R u1 Z395 1),Z6865,(R u1 Z395 1),(R u1 Z395 1)⟩,(R Z1579 u29 29),Z2620,Z3864⟩,⟨⟨(R u7 Z714 7),(R Z7093 u116 116),(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z1813 u67 67) u107 107),(R (R (R u57 Z2948 57) u58 58) u61 61),Z4979⟩,⟨⟨(R u20 Z983 20),Z7536,(R u20 Z983 20),(R u20 Z983 20)⟩,(R u71 Z2018 71),(R Z3263 u125 125),(R (R Z5715 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z6731,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,Z1372,(R u126 (R u112 Z2377 112) 126),Z3651⟩,⟨⟨(R Z462 u12 12),Z6893,(R Z462 u12 12),(R Z462 u12 12)⟩,Z1604,(R Z2662 u116 116),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z7155,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,Z1829,(R u57 Z3019 57),Z5216⟩,⟨⟨Z1103,(R Z7593 u28 28),Z1103,Z1103⟩,(R u120 Z2075 120),Z3373,Z5856⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R Z6785 u80 80),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,Z1427,(R u112 Z2482 112),Z3735⟩,⟨⟨Z599,(R Z6949 u28 28),Z599,Z599⟩,(R u1 Z1672 1),(R u62 (R u53 Z2777 53) 62),(R (R Z4803 u12 12) u76 76)⟩,⟨⟨Z864,(R Z7253 u28 28),Z864,Z864⟩,Z1853,(R Z3069 u107 107),Z5302⟩,⟨⟨(R u7 Z1132 7),(R (R Z7695 u28 28) u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2149,Z3424,Z6090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6366,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1182,(R Z7759 u28 28),Z1182,Z1182⟩,(R u43 Z2208 43),Z3515⟩,⟨⟨(R u7 Z343 7),(R Z6839 u28 28),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u126 (R u93 Z1530 93) 126),(R Z2582 u58 58),Z3830⟩,⟨⟨Z683,(R Z7066 u116 116),Z683,Z683⟩,Z1758,(R u120 Z2920 120),(R (R Z4862 u12 12) u76 76)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z7499 u116 116),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R u7 Z1987 7),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R Z5655 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6602,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z7832 u116 116),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,Z2330,Z3615⟩,⟨⟨(R u65 Z418 65),(R Z6876 u116 116),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u93 Z1583 93),Z2634,Z3874⟩,⟨⟨(R u7 Z722 7),Z7111,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1817 u67 67) u107 107),(R u121 Z2953 121),Z4996⟩,⟨⟨(R (R u20 Z995 20) u28 28),Z7547,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,(R u71 Z2023 71),Z3321,(R (R Z5730 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z6738 u28 28),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,Z1378,(R u126 (R u112 Z2390 112) 126),Z3665⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z6897,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u20 Z2670 20),(R (R (R (R Z4740 u12 12) u38 38) u76 76) u102 102)⟩,⟨⟨(R u1 Z817 1),Z7164,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1833,(R u57 Z3029 57),Z5248⟩,⟨⟨Z1113,Z7607,Z1113,Z1113⟩,(R u57 (R u43 Z2095 43) 57),Z3380,Z5998⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6795,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R u112 (R Z2503 u80 80) 112) u128 128),Z3763⟩,⟨⟨(R (R Z625 u5 5) u29 29),Z7009,(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,(R u65 Z1695 65),(R u126 (R u120 Z2813 120) 126),(R (R Z4832 u12 12) u76 76)⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z7299 u80 80),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,Z1862,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5456 u38 38) u102 102)⟩,⟨⟨(R u7 Z1141 7),Z7713,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2159 u58 58),Z3430,Z6138⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z6394 u116 116),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u120 Z1212 120),(R (R Z7768 u28 28) u116 116),(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u43 Z2244 43),Z3550⟩,⟨⟨(R u71 Z364 71),(R Z6844 u28 28),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u126 Z1542 126),Z2596,Z3840⟩,⟨⟨(R Z701 u80 80),(R Z7077 u80 80),(R Z701 u80 80),(R Z701 u80 80)⟩,Z1762,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R Z4893 u12 12) u76 76)⟩,⟨⟨(R Z969 u67 67),(R Z7522 u28 28),(R Z969 u67 67),(R Z969 u67 67)⟩,(R u7 Z1995 7),(R (R Z3233 u61 61) u64 64),Z5666⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6634,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z2342 u125 125),Z3632⟩,⟨⟨(R u65 Z427 65),Z6885,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1589,Z2652,Z3878⟩,⟨⟨(R u71 Z745 71),(R Z7130 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1821,(R u121 Z2961 121),(R (R Z5004 u38 38) u102 102)⟩,⟨⟨(R u93 Z1060 93),(R Z7568 u28 28),(R u93 Z1060 93),(R u93 Z1060 93)⟩,(R (R (R Z2054 u38 38) u48 48) u56 56),Z3337,(R (R Z5742 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6743,(R Z268 u5 5),(R Z268 u5 5)⟩,Z1386,(R u43 Z2418 43),Z3692⟩,⟨⟨Z493,Z6919,Z493,Z493⟩,(R (R Z1655 u80 80) u128 128),(R u20 Z2681 20),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R u65 Z845 65),Z7181,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1837,(R u57 Z3033 57),(R (R Z5263 u38 38) u102 102)⟩,⟨⟨Z1121,Z7623,Z1121,Z1121⟩,(R u121 Z2119 121),Z3386,Z6030⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z6804 u116 116),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u93 Z1476 93),(R u57 Z2509 57),Z3780⟩,⟨⟨(R u93 Z635 93),(R Z7020 u116 116),(R u93 Z635 93),(R u93 Z635 93)⟩,(R u65 Z1703 65),(R u53 Z2839 53),(R (R (R (R Z4838 u12 12) u38 38) u76 76) u102 102)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z7358 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R Z1870 u116 116),(R (R Z3119 u116 116) u128 128),Z5467⟩,⟨⟨(R u7 Z1148 7),(R Z7734 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2166,Z3446,(R Z6194 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6318 u80 80),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1165 71),(R Z7745 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2187,Z3471⟩,⟨⟨(R u7 Z335 7),Z6813,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u93 Z1487 93),(R u121 Z2542 121),Z3803⟩,⟨⟨Z652,Z7050,Z652,Z652⟩,(R Z1734 u38 38),(R u120 Z2859 120),(R (R Z4848 u12 12) u76 76)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z7451 u28 28) u80 80) u116 116),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R (R (R Z1921 u69 69) u102 102) u117 117),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R Z5598 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6446,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1229 u84 84),(R Z7810 u116 116),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u112 Z2280 112),Z3569⟩,⟨⟨Z387,Z6859,Z387,Z387⟩,Z1562,(R Z2612 u116 116),Z3861⟩,⟨⟨(R u7 Z707 7),Z7087,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1788 u3 3),(R u57 Z2945 57),(R (R Z4955 u38 38) u102 102)⟩,⟨⟨(R u20 Z977 20),(R (R Z7529 u28 28) u116 116),(R u20 Z977 20),(R u20 Z977 20)⟩,(R u71 Z2012 71),(R (R Z3259 u125 125) u128 128),(R (R Z5709 u38 38) u102 102)⟩⟩,⟨⟨⟨Z87,(R Z6710 u116 116),Z87,Z87⟩,(R Z1365 u28 28),(R u62 Z2354 62),Z3644⟩,⟨⟨Z440,Z6890,Z440,Z440⟩,(R u93 Z1595 93),Z2659,Z3883⟩,⟨⟨(R Z779 u12 12),(R Z7143 u116 116),(R Z779 u12 12),(R Z779 u12 12)⟩,Z1826,(R u126 (R u121 Z2996 121) 126),Z5046⟩,⟨⟨Z1088,(R Z7590 u28 28),Z1088,Z1088⟩,(R u120 (R u112 Z2064 112) 120),Z3355,Z5777⟩⟩,⟨⟨⟨Z287,(R Z6754 u28 28),Z287,Z287⟩,Z1391,(R u112 Z2437 112),Z3715⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R Z6938 u80 80),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,(R u1 Z1663 1),(R (R u53 Z2741 53) u61 61),(R (R Z4782 u12 12) u76 76)⟩,⟨⟨(R u65 Z854 65),(R Z7213 u116 116),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1848,(R u121 Z3055 121),Z5276⟩,⟨⟨Z1127,(R Z7690 u28 28),Z1127,Z1127⟩,Z2140,Z3417,Z6070⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6350,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u71 Z1172 71),(R (R Z7752 u28 28) u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u43 Z2198 43),Z3503⟩,⟨⟨(R u7 Z339 7),Z6822,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R u93 Z1497 93) u125 125),Z2560,Z3823⟩,⟨⟨Z663,Z7061,Z663,Z663⟩,Z1746,(R u120 Z2907 120),(R (R (R (R Z4854 u12 12) u38 38) u76 76) u102 102)⟩,⟨⟨Z954,Z7490,Z954,Z954⟩,(R u7 Z1981 7),(R u126 Z3207 126),Z5616⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6554 u28 28),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z7825 u116 116),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,Z2310,Z3610⟩,⟨⟨(R u1 Z396 1),(R Z6867 u116 116),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u93 Z1580 93),Z2623,Z3866⟩,⟨⟨(R u7 Z716 7),(R Z7097 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1814 u67 67),(R u121 Z2949 121),(R (R Z4980 u38 38) u102 102)⟩,⟨⟨(R u20 Z986 20),Z7539,(R u20 Z986 20),(R u20 Z986 20)⟩,(R u71 Z2019 71),Z3317,(R (R Z5716 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z6732,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,Z1373,(R u126 Z2380 126),Z3658⟩,⟨⟨Z484,Z6894,Z484,Z484⟩,Z1606,(R Z2663 u116 116),(R (R Z4736 u12 12) u76 76)⟩,⟨⟨(R (R Z784 u12 12) u48 48),(R Z7156 u116 116),(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,Z1830,(R u57 Z3020 57),Z5221⟩,⟨⟨Z1105,(R Z7594 u28 28),Z1105,Z1105⟩,(R u120 (R u112 Z2076 112) 120),Z3375,Z5868⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R Z6786 u80 80),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,(R (R (R Z1441 u76 76) u84 84) u90 90),(R u112 Z2485 112),Z3737⟩,⟨⟨(R (R Z620 u5 5) u29 29),(R Z6961 u28 28),(R (R Z620 u5 5) u29 29),(R (R Z620 u5 5) u29 29)⟩,(R u65 Z1689 65),(R u62 (R u53 Z2781 53) 62),(R (R Z4807 u12 12) u76 76)⟩,⟨⟨(R u26 Z873 26),(R Z7270 u116 116),(R u26 Z873 26),(R u26 Z873 26)⟩,Z1855,Z3071,(R (R Z5443 u38 38) u102 102)⟩,⟨⟨(R u7 Z1135 7),Z7705,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2151,Z3425,Z6098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6370,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1187 20),(R (R Z7761 u28 28) u116 116),(R u20 Z1187 20),(R u20 Z1187 20)⟩,(R u43 Z2210 43),Z3524⟩,⟨⟨(R u7 Z344 7),(R Z6840 u28 28),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u126 (R u93 Z1535 93) 126),(R Z2584 u58 58),Z3833⟩,⟨⟨Z684,(R Z7069 u80 80),Z684,Z684⟩,(R Z1759 u102 102),(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R Z4863 u12 12) u76 76)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z7502 u28 28),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u7 Z1990 7),Z3211,(R (R Z5657 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6610,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z7844 u116 116),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,Z2332,Z3616⟩,⟨⟨(R u65 Z421 65),(R Z6879 u116 116),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1585,Z2635,Z3875⟩,⟨⟨(R u7 Z723 7),(R Z7116 u116 116),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1818,(R u121 Z2955 121),Z4997⟩,⟨⟨Z1023,(R Z7550 u116 116),Z1023,Z1023⟩,Z2030,Z3323,(R (R Z5731 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z6740,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,Z1379,(R u126 Z2393 126),Z3689⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z6898,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,Z1637,(R u20 Z2675 20),(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z7165 u116 116),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1834,(R u57 (R u43 Z3030 43) 57),(R (R Z5258 u38 38) u102 102)⟩,⟨⟨Z1114,Z7608,Z1114,Z1114⟩,(R u57 (R u43 Z2099 43) 57),Z3382,Z6010⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z6796 u28 28),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1445 u76 76) u84 84),(R (R u112 (R Z2504 u80 80) 112) u128 128),Z3775⟩,⟨⟨(R u93 Z628 93),Z7011,(R u93 Z628 93),(R u93 Z628 93)⟩,(R u65 Z1698 65),(R u126 Z2816 126),(R (R Z4833 u12 12) u76 76)⟩,⟨⟨(R u26 Z882 26),(R Z7300 u80 80),(R u26 Z882 26),(R u26 Z882 26)⟩,(R Z1865 u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z5458 u38 38) u102 102)⟩,⟨⟨(R u7 Z1143 7),(R Z7716 u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2161 u58 58),Z3441,Z6150⟩⟩⟩,⟨⟨⟨⟨Z35,Z6398,Z35,Z35⟩,⟨(R u120 Z1217 120),Z7798,(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u43 Z2245 43),Z3563⟩,⟨⟨(R u71 Z366 71),(R Z6845 u28 28),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u126 Z1546 126),(R Z2607 u116 116),Z3854⟩,⟨⟨(R Z702 u80 80),(R Z7079 u80 80),(R Z702 u80 80),(R Z702 u80 80)⟩,(R Z1763 u102 102),(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R Z4897 u12 12) u76 76)⟩,⟨⟨(R u20 Z971 20),(R Z7523 u28 28),(R u20 Z971 20),(R u20 Z971 20)⟩,(R u7 Z1996 7),(R (R Z3234 u61 61) u64 64),Z5670⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6646 u116 116),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z2344 u125 125),Z3633⟩,⟨⟨(R u65 Z428 65),(R Z6886 u80 80),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u93 Z1590 93),Z2655,Z3879⟩,⟨⟨(R u71 Z746 71),(R Z7132 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1822,(R u121 Z2962 121),(R (R Z5006 u38 38) u102 102)⟩,⟨⟨(R (R Z1072 u69 69) u117 117),(R Z7578 u28 28),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R (R Z2055 u48 48) u56 56),Z3341,(R (R Z5745 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),Z6744,(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,Z1387,(R u112 Z2429 112),Z3696⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z6924,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,(R (R Z1656 u80 80) u128 128),(R u20 Z2682 20),(R (R Z4750 u12 12) u76 76)⟩,⟨⟨(R u65 Z847 65),Z7184,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1838,(R u57 (R u43 Z3034 43) 57),(R (R Z5266 u38 38) u102 102)⟩,⟨⟨Z1123,(R Z7630 u116 116),Z1123,Z1123⟩,(R u121 Z2126 121),Z3388,Z6038⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6807,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u93 Z1479 93),(R u57 (R u53 Z2512 53) 57),Z3782⟩,⟨⟨(R u93 Z637 93),(R Z7029 u116 116),(R u93 Z637 93),(R u93 Z637 93)⟩,(R u65 Z1704 65),(R Z2850 u56 56),(R (R Z4839 u12 12) u76 76)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z7360 u28 28) u116 116),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z1871,(R Z3120 u128 128),Z5472⟩,⟨⟨(R u7 Z1149 7),(R Z7736 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2177,Z3447,(R Z6226 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6326 u80 80),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1167 71),(R (R Z7746 u28 28) u116 116),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2188,Z3472⟩,⟨⟨(R u7 Z336 7),Z6814,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u93 Z1490 93),(R u121 Z2547 121),Z3805⟩,⟨⟨Z653,(R Z7051 u116 116),Z653,Z653⟩,(R Z1735 u38 38),(R u120 Z2860 120),(R (R (R (R Z4849 u12 12) u38 38) u76 76) u102 102)⟩,⟨⟨Z917,(R Z7461 u80 80),Z917,Z917⟩,(R (R (R Z1922 u69 69) u102 102) u117 117),(R u126 Z3204 126),(R (R Z5600 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6486 u116 116),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1235,(R Z7813 u116 116),Z1235,Z1235⟩,(R u112 Z2285 112),Z3570⟩,⟨⟨(R u1 Z389 1),(R Z6861 u116 116),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1563,Z2613,Z3862⟩,⟨⟨(R u7 Z710 7),Z7088,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1794,(R u57 Z2946 57),Z4960⟩,⟨⟨(R u20 Z980 20),(R Z7530 u28 28),(R u20 Z980 20),(R u20 Z980 20)⟩,(R u71 Z2013 71),(R (R Z3260 u125 125) u128 128),(R (R Z5711 u38 38) u102 102)⟩⟩,⟨⟨⟨Z141,Z6713,Z141,Z141⟩,Z1368,(R u62 Z2358 62),Z3645⟩,⟨⟨(R u26 Z446 26),(R Z6891 u28 28),(R u26 Z446 26),(R u26 Z446 26)⟩,Z1597,(R Z2660 u116 116),Z3884⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z7147,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,Z1827,(R u126 (R u121 Z2997 121) 126),(R (R Z5211 u38 38) u102 102)⟩,⟨⟨(R Z1098 u30 30),(R Z7591 u28 28),(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u120 (R u112 Z2073 112) 120),Z3359,Z5782⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6757,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1392,(R Z2453 u107 107),Z3719⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R Z6939 u80 80),(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,(R u1 Z1666 1),(R (R u53 Z2744 53) u61 61),(R (R Z4783 u12 12) u76 76)⟩,⟨⟨(R u65 Z856 65),(R Z7217 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1849,(R u121 Z3057 121),Z5291⟩,⟨⟨Z1128,(R Z7691 u28 28),Z1128,Z1128⟩,Z2145,Z3420,Z6078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6354,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1174 71),(R Z7753 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u43 Z2204 43),Z3505⟩,⟨⟨(R u7 Z341 7),(R Z6829 u28 28),(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R u93 Z1498 93) u125 125),Z2576,Z3824⟩,⟨⟨Z667,Z7063,Z667,Z667⟩,Z1752,(R u120 Z2908 120),(R (R (R (R Z4857 u12 12) u38 38) u76 76) u102 102)⟩,⟨⟨Z958,(R Z7491 u28 28),Z958,Z958⟩,(R u7 Z1984 7),(R u126 Z3208 126),Z5638⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6562 u28 28) u116 116),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 Z1276 121),(R Z7828 u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2318 u61 61),Z3611⟩,⟨⟨(R u1 Z398 1),Z6868,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u93 Z1581 93),Z2625,Z3868⟩,⟨⟨(R u7 Z719 7),Z7100,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z1815 u67 67) u107 107),(R u121 Z2951 121),(R (R Z4991 u38 38) u102 102)⟩,⟨⟨(R u20 Z989 20),Z7541,(R u20 Z989 20),(R u20 Z989 20)⟩,(R u71 Z2021 71),Z3318,(R (R Z5726 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z6734,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,Z1375,(R u126 Z2384 126),Z3661⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z6895,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,Z1614,(R Z2664 u116 116),(R (R Z4738 u12 12) u76 76)⟩,⟨⟨Z811,Z7160,Z811,Z811⟩,Z1831,(R u57 (R u43 Z3021 43) 57),Z5241⟩,⟨⟨Z1107,(R (R Z7595 u28 28) u116 116),Z1107,Z1107⟩,(R u57 (R u43 Z2086 43) 57),Z3376,Z5974⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z6791 u80 80) u116 116),(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1442 u84 84) u90 90),(R u112 Z2491 112),Z3739⟩,⟨⟨(R Z621 u5 5),(R Z6994 u28 28),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u65 Z1692 65),(R u62 Z2790 62),(R (R Z4811 u12 12) u76 76)⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z7276 u116 116),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,Z1857,(R (R Z3092 u58 58) u64 64),Z5453⟩,⟨⟨(R u7 Z1137 7),Z7707,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2154,Z3427,Z6114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6378,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z1193 20),(R (R Z7764 u28 28) u116 116),(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R u43 Z2212 43),Z3530⟩,⟨⟨(R u71 Z361 71),(R Z6841 u28 28),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u126 (R u93 Z1536 93) 126),(R Z2585 u58 58),Z3835⟩,⟨⟨(R Z699 u80 80),(R Z7074 u80 80),(R Z699 u80 80),(R Z699 u80 80)⟩,(R Z1760 u102 102),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R Z4866 u12 12) u76 76)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z7512 u28 28),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u7 Z1992 7),Z3231,(R (R Z5661 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6614,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2334,Z3619⟩,⟨⟨(R u65 Z422 65),(R Z6881 u116 116),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1586,Z2637,Z3876⟩,⟨⟨(R u7 Z725 7),(R Z7128 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1819,(R u121 Z2956 121),Z5000⟩,⟨⟨(R (R Z1044 u5 5) u29 29),(R Z7559 u116 116),(R (R Z1044 u5 5) u29 29),(R (R Z1044 u5 5) u29 29)⟩,(R (R Z2052 u38 38) u48 48),Z3326,(R (R Z5738 u38 38) u102 102)⟩⟩,⟨⟨⟨Z247,Z6741,Z247,Z247⟩,Z1381,Z2401,Z3690⟩,⟨⟨(R Z491 u90 90),(R Z6899 u116 116),(R Z491 u90 90),(R Z491 u90 90)⟩,Z1643,(R u20 Z2676 20),(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z7168 u116 116),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1835,(R u57 Z3031 57),(R (R Z5260 u38 38) u102 102)⟩,⟨⟨Z1118,(R Z7610 u116 116),Z1118,Z1118⟩,(R u121 Z2115 121),Z3384,Z6014⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6798,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R u112 (R Z2505 u80 80) 112) u128 128),Z3776⟩,⟨⟨(R u93 Z631 93),(R Z7014 u116 116),(R u93 Z631 93),(R u93 Z631 93)⟩,(R u65 Z1700 65),Z2825,(R (R Z4836 u12 12) u76 76)⟩,⟨⟨Z897,(R Z7302 u80 80),Z897,Z897⟩,(R Z1867 u116 116),Z3107,(R (R Z5462 u38 38) u102 102)⟩,⟨⟨(R u7 Z1145 7),(R Z7725 u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2162 u58 58),Z3443,Z6154⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6410 u28 28),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u120 Z1223 120),Z7799,(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u43 Z2250 43),Z3564⟩,⟨⟨(R u71 Z367 71),(R (R Z6846 u28 28) u116 116),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1553,(R Z2608 u116 116),Z3858⟩,⟨⟨Z703,(R (R Z7080 u80 80) u116 116),Z703,Z703⟩,(R Z1764 u102 102),(R u57 Z2939 57),Z4922⟩,⟨⟨(R u20 Z973 20),(R Z7525 u28 28),(R u20 Z973 20),(R u20 Z973 20)⟩,(R u7 Z1997 7),Z3256,Z5671⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6650,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1341,(R Z2345 u125 125),Z3635⟩,⟨⟨(R u65 Z430 65),Z6887,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u93 Z1591 93),Z2656,Z3880⟩,⟨⟨(R u71 Z748 71),(R Z7134 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1823,(R u121 Z2963 121),(R (R Z5007 u38 38) u102 102)⟩,⟨⟨Z1076,(R Z7586 u116 116),Z1076,Z1076⟩,(R (R (R Z2056 u38 38) u48 48) u56 56),Z3351,(R (R Z5752 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),Z6745,(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,Z1388,(R u112 Z2430 112),Z3708⟩,⟨⟨Z531,Z6925,Z531,Z531⟩,(R (R Z1657 u80 80) u128 128),(R u20 Z2686 20),(R (R (R (R Z4773 u12 12) u38 38) u76 76) u102 102)⟩,⟨⟨(R u65 Z849 65),(R (R Z7200 u80 80) u116 116),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1839,(R u121 Z3045 121),(R (R Z5267 u38 38) u102 102)⟩,⟨⟨Z1124,(R (R Z7650 u28 28) u116 116),Z1124,Z1124⟩,(R u121 Z2128 121),Z3390,(R Z6042 u80 80)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z6808 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u93 Z1481 93),(R u57 (R u53 Z2518 53) 57),Z3783⟩,⟨⟨(R u93 Z641 93),Z7037,(R u93 Z641 93),(R u93 Z641 93)⟩,Z1706,(R u120 Z2856 120),(R (R Z4843 u12 12) u76 76)⟩,⟨⟨(R Z913 u84 84),(R (R Z7413 u28 28) u80 80),(R Z913 u84 84),(R Z913 u84 84)⟩,(R (R Z1893 u5 5) u38 38),(R Z3121 u116 116),Z5498⟩,⟨⟨(R u71 Z1158 71),(R (R Z7739 u28 28) u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2183,Z3458,(R Z6294 u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21485 ok21485)
