import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s32608 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85770966990876) (lf 57349) (lf 57349)) (node (lf 15100813471) (lf 1103486371437723656) (lf 15100813471) (lf 15100813471)) (node (lf 47833655337027) (lf 675621313334919188) (lf 47833655337027) (lf 47833655337027)) (lf 13503516619794991923246)) (node (node (lf 79791760605864921497911300) (lf 1117012562409111563) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 134700509888538) (lf 1400875) (lf 1400875)) (node (lf 120959836651660) (lf 747682205907861530) (lf 120959836651660) (lf 120959836651660)) (lf 2007261)) (node (node (lf 5436219409) (lf 15033090088) (lf 5436219409) (lf 5436219409)) (node (lf 26941055115281) (lf 1103509465343000646) (lf 26941055115281) (lf 26941055115281)) (node (lf 1549287205854937160) (lf 8191210143922015158310) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3326241)) (node (node (lf 10404368998033136959498) (lf 116561118134336) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 103366039781530) (lf 855758701897170952) (lf 103366039781530) (lf 103366039781530)) (lf 57731273252903) (lf 3260753))) (node (node (node (lf 1204357) (lf 116557292929064) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 1103478675124649996) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 8560027921910960783380) (lf 1646665) (lf 1646665)) (lf 974931)) (node (node (lf 9887580933094851559428) (lf 10469310492) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 26941055131661) (lf 1103492970386636836) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 7305793446681575456800) (lf 14966972615) (lf 14966972615)) (lf 3350935)) (node (node (lf 12013707411) (lf 1008922876306948140) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 630578720528236552) (lf 12282388643) (lf 12282388643)) (node (lf 999920078253867210) (lf 891809488611885104) (lf 999920078253867210) (lf 999920078253867210)) (lf 3391789)) (node (node (lf 10477894764999764770828) (lf 1008926176720928840) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953575583) (lf 1071931485487497224) (lf 12953575583) (lf 12953575583)) (lf 131407143526567) (lf 3244383))) (node (node (node (lf 2483101701) (lf 425995) (lf 2483101701) (lf 2483101701)) (node (lf 94569074278532) (lf 1103475377126588436) (lf 94569074278532) (lf 94569074278532)) (node (lf 57730333810761) (lf 1044916484390387732) (lf 57730333810761) (lf 57730333810761)) (lf 1108019663920054450)) (node (node (lf 385035) (lf 10469687324) (lf 385035) (lf 385035)) (node (lf 103915460010125) (lf 134702523826218) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107586579) (lf 792723700276658212) (lf 6107586579) (lf 6107586579)) (lf 3162383)) (node (node (lf 1237015) (lf 954873077803057204) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 7305631303900850290696) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810645) (lf 122058139484240) (lf 1810645) (lf 1810645)) (lf 3408183)) (node (node (lf 8117414157133615939724) (lf 128657088397396) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 869299194305118368) (lf 666609716033650700) (lf 869299194305118368) (lf 869299194305118368)) (lf 66527500509225) (lf 3309935))) (node (node (node (lf 13221666949) (lf 13422878792) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981061849222) (lf 1103486372377247766) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12175328519692063694858) (lf 101165136805910) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 7986667575)) (node (node (lf 1433735) (lf 15032811560) (lf 1433735) (lf 1433735)) (node (lf 7449600047) (lf 134703463465030) (lf 7449600047) (lf 7449600047)) (node (lf 1098999269653364932) (lf 999889283538681892) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3326231)) (node (node (lf 12416458903) (lf 1008911881861595190) (lf 12416458903) (lf 12416458903)) (node (lf 12953526455) (lf 7305676339897124077576) (lf 12953526455) (lf 12953526455)) (node (lf 122610177917086) (lf 1044943972181082182) (lf 122610177917086) (lf 122610177917086)) (lf 3260741)) (node (node (lf 12819112095) (lf 15436873830) (lf 12819112095) (lf 12819112095)) (node (lf 15235375299) (lf 7305649320498383061004) (lf 15235375299) (lf 15235375299)) (lf 13355938164155175485482) (lf 3219847)))) (node (node (node (node (lf 548869) (lf 819740897712504843) (lf 548869) (lf 548869)) (node (lf 106113677893777) (lf 134699301863432) (lf 106113677893777) (lf 106113677893777)) (node (lf 98530627489893313900199942) (lf 7010456383720266088468) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16040911055)) (node (node (lf 13490069641) (lf 136354475212811) (lf 13490069641) (lf 13490069641)) (node (lf 10994736874783047434250) (lf 134702523744288) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5436465223) (lf 738678305724858400) (lf 5436465223) (lf 5436465223)) (lf 7449862207)) (node (node (lf 10805715081) (lf 136354475212840) (lf 10805715081) (lf 10805715081)) (node (lf 11215908654132681342992) (lf 16442392656) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52233044189267) (lf 91265371340838) (lf 52233044189267) (lf 52233044189267)) (lf 3227943)) (node (node (lf 14698127515) (lf 15033958464) (lf 14698127515) (lf 14698127515)) (node (lf 1548445) (lf 882780299661443080) (lf 1548445) (lf 1548445)) (lf 108203214782563847118798886) (lf 3490133))) (node (node (node (lf 1335431) (lf 327687) (lf 1335431) (lf 1335431)) (node (lf 12013854883) (lf 1103490769752735756) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852103) (lf 747678907909849108) (lf 48933703852103) (lf 48933703852103)) (lf 679987)) (node (node (lf 95118293082253) (lf 864776894657495068) (lf 95118293082253) (lf 95118293082253)) (node (lf 59926403915789) (lf 1103509463061299236) (lf 59926403915789) (lf 59926403915789)) (node (lf 184723389923400) (lf 87966836457504) (lf 184723389923400) (lf 184723389923400)) (lf 3178761)) (node (node (lf 14161207443) (lf 11543429164) (lf 14161207443) (lf 14161207443)) (node (lf 1387172460461703204) (lf 666607517547266056) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 999919527894007962) (lf 891817192172601406) (lf 999919527894007962) (lf 999919527894007962)) (lf 3178801)) (node (node (lf 10478164982626875768844) (lf 1053965471529648200) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 864796144030826654) (lf 5534689831825006821388) (lf 864796144030826654) (lf 864796144030826654)) (lf 131407143297191) (lf 3514795))) (node (node (node (lf 4630618117) (lf 900819990092513334) (lf 4630618117) (lf 4630618117)) (node (lf 56628540153895) (lf 1103489670777962516) (lf 56628540153895) (lf 56628540153895)) (node (lf 128106595147973) (lf 6125057705276382412822) (lf 128106595147973) (lf 128106595147973)) (lf 2040053)) (node (node (lf 647199) (lf 1035951070067343388) (lf 647199) (lf 647199)) (node (lf 846771849111306380) (lf 134701583630378) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698569923) (lf 891813892295540772) (lf 14698569923) (lf 14698569923)) (lf 3293455)) (node (node (lf 10256777044238822162438) (lf 1117002666804314164) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135802102669463) (lf 7305649318299359805448) (lf 135802102669463) (lf 135802102669463)) (node (lf 6376087639) (lf 882809985938522174) (lf 6376087639) (lf 6376087639)) (lf 3277119)) (node (node (lf 2214846491) (lf 1835094) (lf 2214846491) (lf 2214846491)) (node (lf 1597507) (lf 8781316788803793485836) (lf 1597507) (lf 1597507)) (lf 15638257865) (lf 3391859))) (node (node (node (lf 73735) (lf 123159530528852) (lf 73735) (lf 73735)) (node (lf 22542605918217) (lf 134700241387542) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698504387) (lf 891795195497594902) (lf 14698504387) (lf 14698504387)) (lf 2039929)) (node (node (lf 1695919) (lf 100061329932328) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 134705074077790) (lf 16040468655) (lf 16040468655)) (node (lf 1098999269653250196) (lf 7305703377987562766374) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3277083)) (node (node (lf 12416360585) (lf 954863182332723254) (lf 12416360585) (lf 12416360585)) (node (lf 136352328261814) (lf 792708307113869320) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709958095008) (lf 127550328864848) (lf 123709958095008) (lf 123709958095008)) (lf 3227975)) (node (node (lf 14966579355) (lf 136354877866086) (lf 14966579355) (lf 14966579355)) (node (lf 1459205866317692932) (lf 747674509326467084) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 130857656139978) (lf 3441021)))) (node (node (node (node (lf 286731) (lf 123155772432412) (lf 286731) (lf 286731)) (node (lf 15101075617) (lf 1103512759717183496) (lf 15101075617) (lf 15101075617)) (node (lf 127007083520195) (lf 7010483405318030360596) (lf 127007083520195) (lf 127007083520195)) (lf 1076488969238724782)) (node (node (lf 352267) (lf 15704612970) (lf 352267) (lf 352267)) (node (lf 129204227498147) (lf 134700912541728) (lf 129204227498147) (lf 129204227498147)) (node (lf 6375989323) (lf 747685504442744864) (lf 6375989323) (lf 6375989323)) (lf 3162371)) (node (node (lf 1204243) (lf 11543150636) (lf 1204243) (lf 1204243)) (node (lf 12953460911) (lf 134705073340504) (lf 12953460911) (lf 12953460911)) (node (lf 12765561280206010400794) (lf 101166478983210) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3424553)) (node (node (lf 14698111123) (lf 128655746220096) (lf 14698111123) (lf 14698111123)) (node (lf 1564735) (lf 891787498916200456) (lf 1564735) (lf 1564735)) (lf 128108608643239) (lf 3178841))) (node (node (node (lf 1597579) (lf 126452897726504) (lf 1597579) (lf 1597579)) (node (lf 8338730055520019054755) (lf 1103503963892465676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964745) (lf 855785094202769428) (lf 48933166964745) (lf 48933166964745)) (lf 2007251)) (node (node (lf 11610988677) (lf 105563585773596) (lf 11610988677) (lf 11610988677)) (node (lf 103915728511147) (lf 134702523793446) (lf 103915728511147) (lf 103915728511147)) (node (lf 1513254010252492816) (lf 747687703466000420) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3293449)) (node (node (lf 1220629) (lf 15033794604) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 7305586267904576503816) (lf 1499191) (lf 1499191)) (node (lf 6241820701) (lf 107764488208452) (lf 6241820701) (lf 6241820701)) (lf 3326257)) (node (node (lf 86322065875085) (lf 136352864600136) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926223028256) (lf 6124985642184786214924) (lf 175926223028256) (lf 175926223028256)) (lf 8781695141208057757862) (lf 3228009))) (node (node (node (lf 9463472261) (lf 105562176667712) (lf 9463472261) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 1103503964429336596) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127556839325892) (lf 738672807629848598) (lf 127556839325892) (lf 127556839325892)) (lf 8121147495)) (node (node (lf 1187975) (lf 128653330300956) (lf 1187975) (lf 1187975)) (node (lf 3288719399) (lf 1103489672657010736) (lf 3288719399) (lf 3288719399)) (node (lf 48933972254741) (lf 1071957877390688292) (lf 48933972254741) (lf 48933972254741)) (lf 3227925)) (node (node (lf 12282159251) (lf 704564) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322647) (lf 6494001586253917896712) (lf 135802505322647) (lf 135802505322647)) (node (lf 12913148743045081579550) (lf 104459510874174) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3408193)) (node (node (lf 2080595991) (lf 16643981398) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 6051225687487578062860) (lf 13356277955) (lf 13356277955)) (lf 1925227) (lf 3375481))) (node (node (node (lf 1122439) (lf 15033491542) (lf 1122439) (lf 1122439)) (node (lf 57727112241161) (lf 1103512760656707606) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634058124478159274122) (lf 6051252716781923729434) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1693419988130267224)) (node (node (lf 2214731789) (lf 900825483422728232) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 134702925807678) (lf 12819226791) (lf 12819226791)) (node (lf 52232641470487) (lf 882806693175001126) (lf 52232641470487) (lf 52232641470487)) (lf 3391773)) (node (node (lf 101165808402580) (lf 1053942375477067830) (lf 101165808402580) (lf 101165808402580)) (node (lf 12685041819) (lf 909828288926007304) (lf 12685041819) (lf 12685041819)) (lf 15772475619) (lf 3162443)) (node (node (lf 8191210140627843104918) (lf 1103464381204840456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14295802051) (lf 792710505600253964) (lf 14295802051) (lf 14295802051)) (lf 1071985919098699946) (lf 3359103)))) (node (node (node (node (lf 548899) (lf 9060122664) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 1103469879031496716) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 828752501322055700) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1949872)) (node (node (lf 1400971) (lf 1117019160485757030) (lf 1400971) (lf 1400971)) (node (lf 15771984035) (lf 134702523777060) (lf 15771984035) (lf 15771984035)) (node (lf 7449862223) (lf 891813892027105312) (lf 7449862223) (lf 7449862223)) (lf 3252619)) (node (node (lf 1812127763) (lf 7822320301741961707564) (lf 1812127763) (lf 1812127763)) (node (lf 864788446912544912) (lf 5460866824533992112136) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121510733373595) (lf 101166881636400) (lf 121510733373595) (lf 121510733373595)) (lf 3244331)) (node (node (lf 18143888236557) (lf 116561655005256) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228309023) (lf 909801897425715208) (lf 4228309023) (lf 4228309023)) (lf 135805324288199) (lf 3359067))) (node (node (node (lf 7158066364012550996100) (lf 11543085067) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 29140078338053) (lf 1103466581033435156) (lf 29140078338053) (lf 29140078338053)) (node (lf 44535120437257) (lf 891794095449096212) (lf 44535120437257) (lf 44535120437257)) (lf 2023603)) (node (node (lf 139271) (lf 1008922875233206300) (lf 139271) (lf 139271)) (node (lf 103915460059277) (lf 134701315194918) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107603027) (lf 7305676355290286866468) (lf 6107603027) (lf 6107603027)) (lf 3244301)) (node (node (lf 117108525670547) (lf 12214255668) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503578646) (lf 6051225685288554807304) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832853149) (lf 108863999836230) (lf 14832853149) (lf 14832853149)) (lf 3473717)) (node (node (lf 103914654638229) (lf 119860995244116) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115691323553) (lf 7010429357724455305228) (lf 106115691323553) (lf 106115691323553)) (lf 1908841) (lf 3441003))) (node (node (node (lf 10000375941) (lf 12886040640) (lf 10000375941) (lf 10000375941)) (node (lf 127005875298467) (lf 1103472078725873686) (lf 127005875298467) (lf 127005875298467)) (node (lf 127556839309448) (lf 747680006884605974) (lf 127556839309448) (lf 127556839309448)) (lf 974935)) (node (node (lf 1302667) (lf 11543085096) (lf 1302667) (lf 1302667)) (node (lf 4228243499) (lf 134701986283568) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726248130400518164) (lf 891802892078989348) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3211543)) (node (node (lf 10805764245) (lf 136354475212852) (lf 10805764245) (lf 10805764245)) (node (lf 9076653869361651925142) (lf 747672310840082440) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008928926708908190) (lf 1044942872669454404) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3547567)) (node (node (lf 6375596055) (lf 1053965472737607770) (lf 6375596055) (lf 6375596055)) (node (lf 13624729795) (lf 7010483400919983849484) (lf 13624729795) (lf 13624729795)) (lf 61030076604459) (lf 3473785))) (node (node (node (lf 1122313) (lf 126452897726550) (lf 1122313) (lf 1122313)) (node (lf 57727649128457) (lf 1103475377529241626) (lf 57727649128457) (lf 57727649128457)) (node (lf 14832672909) (lf 7305649328194964455450) (lf 14832672909) (lf 14832672909)) (lf 1121531563521933496)) (node (node (lf 3288473609) (lf 1035937872303685672) (lf 3288473609) (lf 3288473609)) (node (lf 26941189365801) (lf 1103509465208782916) (lf 26941189365801) (lf 26941189365801)) (node (lf 48934106603593) (lf 101166210547750) (lf 48934106603593) (lf 48934106603593)) (lf 3178785)) (node (node (lf 1269787) (lf 128655075131446) (lf 1269787) (lf 1269787)) (node (lf 12013887643) (lf 1044936277747367944) (lf 12013887643) (lf 12013887643)) (lf 15772442787) (lf 3342667)) (node (node (lf 1297054836638056464) (lf 1103473177297993736) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 14295801989) (lf 891789697402585100) (lf 14295801989) (lf 14295801989)) (lf 61030076833839) (lf 3539327))))) (node (node (node (node (node (lf 90117) (lf 85764591550475) (lf 90117) (lf 90117)) (node (lf 10805813393) (lf 1103489669972656136) (lf 10805813393) (lf 10805813393)) (node (lf 56630151028807) (lf 675621313871790100) (lf 56630151028807) (lf 56630151028807)) (lf 16040943847)) (node (node (lf 9740205152082650513412) (lf 1835143) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 10994466657705893576714) (lf 1103472079396962336) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14765555852) (lf 828752502127362080) (lf 14765555852) (lf 14765555852)) (lf 2007229)) (node (node (lf 9731940489) (lf 704552) (lf 9731940489) (lf 9731940489)) (node (lf 35737416605713) (lf 1103512763877933126) (lf 35737416605713) (lf 35737416605713)) (node (lf 1549304248486510664) (lf 882796791798988838) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3195173)) (node (node (lf 87421711769747) (lf 123158187917376) (lf 87421711769747) (lf 87421711769747)) (node (lf 104465551409306) (lf 8191210127429340741640) (lf 104465551409306) (lf 104465551409306)) (lf 61029808365607) (lf 3293521))) (node (node (node (lf 1335429) (lf 9060401192) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 134702523580428) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453701) (lf 828753600833699860) (lf 44535120453701) (lf 44535120453701)) (lf 974899)) (node (node (lf 9887652990688889487364) (lf 1008900885000323100) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 24741897609229) (lf 134701180911652) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 882793493800976416) (lf 16040714439) (lf 16040714439)) (lf 3449251)) (node (node (lf 14161191059) (lf 116559775957036) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 6051198663690790535176) (lf 12282388627) (lf 12282388627)) (node (lf 999920078253867162) (lf 891809489148756016) (lf 999920078253867162) (lf 999920078253867162)) (lf 3457325)) (node (node (lf 10478164982626875818004) (lf 119860189937736) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115691372703) (lf 999873890375893000) (lf 106115691372703) (lf 106115691372703)) (lf 127008828350631) (lf 3277151))) (node (node (node (lf 4630585349) (lf 1138740) (lf 4630585349) (lf 4630585349)) (node (lf 11074289796) (lf 1103478675661520916) (lf 11074289796) (lf 11074289796)) (node (lf 48933703852041) (lf 7305631311597431685142) (lf 48933703852041) (lf 48933703852041)) (lf 991349)) (node (node (lf 647179) (lf 1008926173768138780) (lf 647179) (lf 647179)) (node (lf 846773498580123812) (lf 1103490771766001706) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698586323) (lf 8560081973902582349860) (lf 14698586323) (lf 14698586323)) (lf 3211535)) (node (node (lf 47832447049751) (lf 109956934729780) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015777091735) (lf 6125057697579801018376) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832803997) (lf 127555697705040) (lf 14832803997) (lf 14832803997)) (lf 3424567)) (node (node (lf 8117414155484147122316) (lf 136353669906516) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 869299194305052832) (lf 666609716570521612) (lf 869299194305052832) (lf 869299194305052832)) (lf 1621361843598311496) (lf 3342703))) (node (node (node (lf 13221798021) (lf 13422911560) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981531652230) (lf 1103489670912180246) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291233317385788735498) (lf 999900282413105174) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16712130791)) (node (node (lf 1695879) (lf 426024) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 134703731900490) (lf 11879702699) (lf 11879702699)) (node (lf 1098999269653364884) (lf 8560289139485441769508) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3162395)) (node (node (lf 12416376969) (lf 105565330604086) (lf 12416376969) (lf 12416376969)) (node (lf 136902151184567) (lf 828759097586614280) (lf 136902151184567) (lf 136902151184567)) (node (lf 123710025212065) (lf 999907975236354118) (lf 123710025212065) (lf 123710025212065)) (lf 3342661)) (node (node (lf 14966595743) (lf 15705309290) (lf 14966595743) (lf 14966595743)) (node (lf 1613893) (lf 738667310608580620) (lf 1613893) (lf 1613893)) (lf 131407411962059) (lf 3375485)))) (node (node (node (node (lf 155655) (lf 864776894657298443) (lf 155655) (lf 155655)) (node (lf 123705863938193) (lf 134699301928968) (lf 123705863938193) (lf 123705863938193)) (node (lf 98531217785703672605851654) (lf 693635711844433940) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040911023)) (node (node (lf 900799099506311300) (lf 15435874315) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745468587) (lf 1103486373048336416) (lf 11745468587) (lf 11745468587)) (node (lf 6376005711) (lf 8560027928508030550048) (lf 6376005711) (lf 6376005711)) (lf 210014640652382)) (node (node (lf 11879456905) (lf 15435874344) (lf 11879456905) (lf 11879456905)) (node (lf 11215908654132681310224) (lf 134705073340496) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232909840411) (lf 999890383050244134) (lf 52232909840411) (lf 52232909840411)) (lf 3260711)) (node (node (lf 10671579283) (lf 1053965470992777280) (lf 10671579283) (lf 10671579283)) (node (lf 12953559213) (lf 8560172030501967134728) (lf 12953559213) (lf 12953559213)) (lf 108203214782563847118569510) (lf 3539285))) (node (node (node (lf 1597575) (lf 1105960) (lf 1597575) (lf 1597575)) (node (lf 15235080355) (lf 1103492968776024076) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874311) (lf 7305703368091958116372) (lf 57729796874311) (lf 57729796874311)) (lf 13651122103079349665842)) (node (node (lf 10537279629) (lf 10469408796) (lf 10537279629) (lf 10537279629)) (node (lf 11068262641749675245580) (lf 1103512761596231716) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1513254010252492816) (lf 6494001601647080685604) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3211529)) (node (node (lf 12013756563) (lf 1116987273641639980) (lf 12013756563) (lf 12013756563)) (node (lf 1387172460461703188) (lf 6051207670890045292552) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1810525) (lf 104465953325118) (lf 1810525) (lf 1810525)) (lf 3211569)) (node (node (lf 88521223397525) (lf 1117015866312949832) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581121) (lf 5682263784414951669772) (lf 1581121) (lf 1581121)) (lf 135805189808295) (lf 3359079))) (node (node (node (lf 2483200005) (lf 954863182198259723) (lf 2483200005) (lf 2483200005)) (node (lf 56628540137507) (lf 1103490770289606676) (lf 56628540137507) (lf 56628540137507)) (node (lf 110514274869385) (lf 6493992586751244533782) (lf 110514274869385) (lf 110514274869385)) (lf 2007253)) (node (node (lf 647215) (lf 1053965468576858140) (lf 647215) (lf 647215)) (node (lf 846773498580074636) (lf 1103509463463952426) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14698569875) (lf 101166076264484) (lf 14698569875) (lf 14698569875)) (lf 3326223)) (node (node (lf 10256777044239291965446) (lf 116554004594740) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 100617327796375) (lf 738665111048454152) (lf 100617327796375) (lf 100617327796375)) (node (lf 6376087631) (lf 882809986475393086) (lf 6376087631) (lf 6376087631)) (lf 3309887)) (node (node (lf 2214846487) (lf 136354475212886) (lf 2214846487) (lf 2214846487)) (node (lf 4765294659) (lf 7305586270103599759372) (lf 4765294659) (lf 4765294659)) (lf 136904835915977) (lf 3424627))) (node (node (node (lf 188423) (lf 14227767307) (lf 188423) (lf 188423)) (node (lf 57727112241189) (lf 134700241453078) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772246211) (lf 8191246163922941165590) (lf 15772246211) (lf 15772246211)) (lf 13872496543863466164312)) (node (node (lf 7600842271574581133446) (lf 123157516566568) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 134705745166440) (lf 11745452199) (lf 11745452199)) (node (lf 52232775721031) (lf 792724799788285990) (lf 52232775721031) (lf 52232775721031)) (lf 3293467)) (node (node (lf 12416458889) (lf 116560447045686) (lf 12416458889) (lf 12416458889)) (node (lf 12819341483) (lf 8560081958509419560968) (lf 12819341483) (lf 12819341483)) (node (lf 15101313184) (lf 130849266401360) (lf 15101313184) (lf 15101313184)) (lf 3260743)) (node (node (lf 12819095703) (lf 136355146301546) (lf 12819095703) (lf 12819095703)) (node (lf 1459212463588810756) (lf 747674509863337996) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 130857656139946) (lf 3473789)))) (node (node (node (node (lf 548875) (lf 10469212171) (lf 548875) (lf 548875)) (node (lf 123708011454609) (lf 1103463281961631756) (lf 123708011454609) (lf 123708011454609)) (node (lf 127007486189767) (lf 720657309608706068) (lf 127007486189767) (lf 127007486189767)) (lf 16040927409)) (node (node (lf 614411) (lf 16644104312) (lf 614411) (lf 614411)) (node (lf 15772000427) (lf 1103473179177041956) (lf 15772000427) (lf 15772000427)) (node (lf 7449731147) (lf 747685504979615776) (lf 7449731147) (lf 7449731147)) (lf 3187075)) (node (node (lf 1543675923) (lf 1116987273641361452) (lf 1543675923) (lf 1543675923)) (node (lf 12953460909) (lf 134705744511064) (lf 12953460909) (lf 12953460909)) (node (lf 12765570287405265141786) (lf 891813893100847152) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3457321)) (node (node (lf 8043492070650799079562) (lf 136352327729216) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356211743) (lf 8191246156226359771144) (lf 35738356211743) (lf 35738356211743)) (lf 135805726957799) (lf 3211609))) (node (node (node (lf 1335443) (lf 126453166161960) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 1103509461450686476) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 7305793440084505690132) (lf 57729259986953) (lf 57729259986953)) (lf 2007219)) (node (node (lf 11611119757) (lf 1008916278163341340) (lf 11611119757) (lf 11611119757)) (node (lf 97318390292621) (lf 1103490771497566246) (lf 97318390292621) (lf 97318390292621)) (node (lf 184723389874192) (lf 747687704002871332) (lf 184723389874192) (lf 184723389874192)) (lf 3326217)) (node (node (lf 46732801187861) (lf 126455380754476) (lf 46732801187861) (lf 46732801187861)) (node (lf 30239992635415) (lf 675614716265152520) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305051) (lf 107764488273988) (lf 15101305051) (lf 15101305051)) (lf 3375413)) (node (node (lf 121506572230805) (lf 123159530094676) (lf 121506572230805) (lf 121506572230805)) (node (lf 175926222913568) (lf 6272559594774731063308) (lf 175926222913568) (lf 175926222913568)) (lf 9076843046387410583718) (lf 3309929))) (node (node (node (lf 10000343173) (lf 123158187737095) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 1103509461987557396) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 110514207752328) (lf 738672808166719510) (lf 110514207752328) (lf 110514207752328)) (lf 8121147479)) (node (node (lf 1302673) (lf 136349911810076) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 1103490772168654896) (lf 4228259887) (lf 4228259887)) (node (lf 102762974726248130400632900) (lf 7305766427282834440228) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3277077)) (node (node (lf 12282224791) (lf 14630469684) (lf 12282224791) (lf 12282224791)) (node (lf 135801968320663) (lf 828753600028393480) (lf 135801968320663) (lf 135801968320663)) (node (lf 123710025195727) (lf 891820483728162884) (lf 123710025195727) (lf 123710025195727)) (lf 3440961)) (node (node (lf 4228112411) (lf 1117019159478976598) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 828747003226963980) (lf 13624713411) (lf 13624713411)) (lf 61030211084363) (lf 3408249))) (node (node (node (lf 1237127) (lf 1106006) (lf 1237127) (lf 1237127)) (node (lf 26940786647049) (lf 1103469879971020826) (lf 26940786647049) (lf 26940786647049)) (node (lf 14832722117) (lf 828750302701420570) (lf 14832722117) (lf 14832722117)) (lf 136905775456441)) (node (node (lf 3288473613) (lf 12885426216) (lf 3288473613) (lf 3288473613)) (node (lf 16040452263) (lf 1103490773510832196) (lf 16040452263) (lf 16040452263)) (node (lf 52232641372183) (lf 891813892429758502) (lf 52232641372183) (lf 52232641372183)) (lf 3440925)) (node (node (lf 101165137297544) (lf 119858981978166) (lf 101165137297544) (lf 101165137297544)) (node (lf 12684976283) (lf 101164197216264) (lf 12684976283) (lf 12684976283)) (lf 15504007363) (lf 3195211)) (node (node (lf 1318945) (lf 1103466580228128776) (lf 1318945) (lf 1318945)) (node (lf 14295834821) (lf 101164465651724) (lf 14295834821) (lf 14295834821)) (lf 7315742765) (lf 3383707)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100059182333963) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 1103472078054785036) (lf 2885984291) (lf 2885984291)) (node (lf 1035937878814244998) (lf 7305649324896429572116) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 15973810352)) (node (node (lf 1663115) (lf 819740897712603164) (lf 1663115) (lf 1663115)) (node (lf 8633859947400709554314) (lf 1103486373316771876) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13893198023) (lf 101165807829024) (lf 13893198023) (lf 13893198023)) (lf 3260675)) (node (node (lf 5570224147) (lf 900814489246040108) (lf 5570224147) (lf 5570224147)) (node (lf 1466419) (lf 6051162634893771505672) (lf 1466419) (lf 1466419)) (node (lf 122610245066955) (lf 1044936280431722544) (lf 122610245066955) (lf 122610245066955)) (lf 3260715)) (node (node (lf 15944730714125) (lf 9150539933640156676168) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732417495893667069982) (lf 74772696924168) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 135805324288167) (lf 3391835))) (node (node (node (lf 1089541) (lf 11543863340) (lf 1089541) (lf 1089541)) (node (lf 10773096719422698307588) (lf 1103469879568367636) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 57730333745221) (lf 891794095985967124) (lf 57730333745221) (lf 57730333745221)) (lf 1859795)) (node (node (lf 253969) (lf 116558702215196) (lf 253969) (lf 253969)) (node (lf 103915728511141) (lf 1103503965637296166) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107619411) (lf 828759099465662500) (lf 6107619411) (lf 6107619411)) (lf 3260685)) (node (node (lf 14295474325) (lf 1035927976698888244) (lf 14295474325) (lf 14295474325)) (node (lf 11437512780695877238806) (lf 7305604282303086018568) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305045) (lf 108863999901766) (lf 15101305045) (lf 15101305045)) (lf 3506485)) (node (node (lf 103914654638221) (lf 15034122324) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557171377) (lf 7231790286609372577804) (lf 106115557171377) (lf 106115557171377)) (lf 66527500755017) (lf 3457387))) (node (node (node (lf 11074117765) (lf 109960223178824) (lf 11074117765) (lf 11074117765)) (node (lf 127005875364007) (lf 1103473178237517846) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 8191102048734865047574) (lf 1663051) (lf 1663051)) (lf 974903)) (node (node (lf 1433739) (lf 105557411659816) (lf 1433739) (lf 1433739)) (node (lf 7449468971) (lf 1103503966308384816) (lf 7449468971) (lf 7449468971)) (node (lf 121510330785989) (lf 8191246171619522560036) (lf 121510330785989) (lf 121510330785989)) (lf 3227927)) (node (node (lf 10134659209) (lf 15435874356) (lf 10134659209) (lf 10134659209)) (node (lf 9076626847213796245654) (lf 8560036922513145774088) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123160269373598) (lf 1044942872669519940) (lf 123160269373598) (lf 123160269373598)) (lf 3178821)) (node (node (lf 6375858207) (lf 1117015867520909402) (lf 6375858207) (lf 6375858207)) (node (lf 14161600707) (lf 720652911562194956) (lf 14161600707) (lf 14161600707)) (lf 13355938164705535475786) (lf 3506553))) (node (node (node (lf 40134926016521) (lf 136348502523990) (lf 40134926016521) (lf 40134926016521)) (node (lf 10920940892388331929636) (lf 134702523695130) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14765605060) (lf 738675006653104154) (lf 14765605060) (lf 14765605060)) (lf 136905574121656)) (node (node (lf 5435957257) (lf 116554004594728) (lf 5435957257) (lf 5435957257)) (node (lf 35737416622125) (lf 134703462613062) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526426882133) (lf 999900283486847014) (lf 66526426882133) (lf 66526426882133)) (lf 3211553)) (node (node (lf 10404098780955983101962) (lf 136351656640566) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 104466222563498) (lf 1071957875511640072) (lf 104466222563498) (lf 104466222563498)) (lf 1892455) (lf 3178833)) (node (node (lf 1297071879269629968) (lf 1103475376321282056) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 954873085387358340) (lf 891789697939456012) (lf 954873085387358340) (lf 954873085387358340)) (lf 7449960527) (lf 9060024331))))) (node (node (node (node (node (lf 155653) (lf 774704900767711243) (lf 155653) (lf 155653)) (node (lf 12953329821) (lf 1103490769484300296) (lf 12953329821) (lf 12953329821)) (node (lf 56630687899719) (lf 6051225691885624573972) (lf 56630687899719) (lf 56630687899719)) (lf 16040943823)) (node (node (lf 9740205152083120300038) (lf 1835019) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 90068884478223274941366282) (lf 1103473178908606496) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 7305649331493499338784) (lf 1695823) (lf 1695823)) (lf 1810621)) (node (node (lf 10805715085) (lf 14630469672) (lf 10805715085) (lf 10805715085)) (node (lf 91880723694654925561987088) (lf 134703731048522) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1549304248486494280) (lf 891803991053746214) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 3162407)) (node (node (lf 10671595675) (lf 12885606464) (lf 10671595675) (lf 10671595675)) (node (lf 1581245) (lf 7305793433487435923464) (lf 1581245) (lf 1581245)) (lf 61029808136231) (lf 3342673))) (node (node (node (lf 1597573) (lf 15033491496) (lf 1597573) (lf 1597573)) (node (lf 15235063971) (lf 1103486371706159116) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964805) (lf 7305658332095684329492) (lf 48933166964805) (lf 48933166964805)) (lf 811091)) (node (node (lf 9887652997286160605194) (lf 94568469331996) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 26941055082509) (lf 134701180977188) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 891800692518862880) (lf 16040845519) (lf 16040845519)) (lf 3547567)) (node (node (lf 10403111059) (lf 9150539918246993887276) (lf 10403111059) (lf 10403111059)) (node (lf 1466531) (lf 7305577260705321746440) (lf 1466531) (lf 1466531)) (node (lf 999920078253801626) (lf 96762929479728) (lf 999920078253801626) (lf 999920078253801626)) (lf 3506477)) (node (node (lf 10478164982626875817996) (lf 15034024008) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12819292335) (lf 1044909887320686600) (lf 12819292335) (lf 12819292335)) (lf 135805726941383) (lf 3318163))) (node (node (node (lf 1409392645) (lf 136347495333899) (lf 1409392645) (lf 1409392645)) (node (lf 11544076420) (lf 134702523645972) (lf 11544076420) (lf 11544076420)) (node (lf 57729796874249) (lf 720658409120333846) (lf 57729796874249) (lf 57729796874249)) (lf 958549)) (node (node (lf 385031) (lf 119857237147676) (lf 385031) (lf 385031)) (node (lf 792728653582860428) (lf 1103492970789290026) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916739) (lf 855785095276511268) (lf 14295916739) (lf 14295916739)) (lf 3244303)) (node (node (lf 10256632915856606773254) (lf 123158724673588) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101717107859607) (lf 6493992579054663139336) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810589) (lf 122058139484248) (lf 1810589) (lf 1810589)) (lf 3522871)) (node (node (lf 8117414157133615890572) (lf 123159932780630) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 869299194036617376) (lf 8191020978444014092300) (lf 869299194036617376) (lf 869299194036617376)) (lf 1621353597059530792) (lf 3482023))) (node (node (node (lf 7231862348606289805445) (lf 1035937874518523976) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8486322024707295297670) (lf 1103490770423824406) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698537163) (lf 8191210135125922136086) (lf 14698537163) (lf 14698537163)) (lf 16712130743)) (node (node (lf 1433759) (lf 900819985864507432) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 16443179088) (lf 11879702695) (lf 11879702695)) (node (lf 1098995421161226388) (lf 828755801064947750) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3195163)) (node (node (lf 10805747849) (lf 8633941017687197483062) (lf 10805747849) (lf 10805747849)) (node (lf 16711622839) (lf 7305703361494888349704) (lf 16711622839) (lf 16711622839)) (node (lf 15101313244) (lf 1044943972181147718) (lf 15101313244) (lf 15101313244)) (lf 3162439)) (node (node (lf 10671579287) (lf 16644833400) (lf 10671579287) (lf 10671579287)) (node (lf 46734143692805) (lf 8560027917512914272268) (lf 46734143692805) (lf 46734143692805)) (lf 131407411962027) (lf 3391869)))) (node (node (node (node (lf 548871) (lf 85770967367708) (lf 548871) (lf 548871)) (node (lf 123708011454621) (lf 1103503963624030216) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217821735768226848774) (lf 6051252713483388846100) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 131407411994831)) (node (node (lf 106507) (lf 15436177510) (lf 106507) (lf 106507)) (node (lf 129204361732267) (lf 1103489671583268896) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449747535) (lf 828753601639006240) (lf 7449747535) (lf 7449747535)) (lf 210014640652350)) (node (node (lf 11879587985) (lf 15704342568) (lf 11879587985) (lf 11879587985)) (node (lf 106114751783085) (lf 134705744511056) (lf 106114751783085) (lf 106114751783085)) (node (lf 12765570287955625001034) (lf 999890383050309670) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3309863)) (node (node (lf 120407194820755) (lf 1117015865776078912) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953559197) (lf 7453376393276635529224) (lf 12953559197) (lf 12953559197)) (lf 131407277777123) (lf 3359063))) (node (node (node (lf 1204363) (lf 327691) (lf 1204363) (lf 1204363)) (node (lf 12013887651) (lf 134699570298892) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453641) (lf 792714903646765076) (lf 44535120453641) (lf 44535120453641)) (lf 2023669)) (node (node (lf 11611021453) (lf 1008906382558543900) (lf 11611021453) (lf 11611021453)) (node (lf 11068532859376786243596) (lf 1103475378334548006) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1513254010252492816) (lf 828753601907441700) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3227913)) (node (node (lf 14161240211) (lf 1008926174841880620) (lf 14161240211) (lf 14161240211)) (node (lf 11363716796102272647188) (lf 6124994647185017716744) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6241869909) (lf 104465953390654) (lf 6241869909) (lf 6241869909)) (lf 3244337)) (node (node (lf 88521223397517) (lf 126457259802696) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356162593) (lf 5903624713299868942348) (lf 35738356162593) (lf 35738356162593)) (lf 9076870068535266394310) (lf 3424615))) (node (node (node (lf 4630683653) (lf 100064618528822) (lf 4630683653) (lf 4630683653)) (node (lf 56628540203047) (lf 134700107169812) (lf 56628540203047) (lf 56628540203047)) (node (lf 128106595147913) (lf 828752501456273430) (lf 128106595147913) (lf 128106595147913)) (lf 2023543)) (node (node (lf 81605370723245044590002182) (lf 1117015863360159772) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 1103512761998884906) (lf 1433647) (lf 1433647)) (node (lf 981901281160872082) (lf 101166076330020) (lf 981901281160872082) (lf 981901281160872082)) (lf 3178773)) (node (node (lf 84023517546408279781031942) (lf 14227767348) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642742935) (lf 738665111585325064) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376054863) (lf 891817185193279550) (lf 6376054863) (lf 6376054863)) (lf 3350935)) (node (node (lf 4228128799) (lf 15435874390) (lf 4228128799) (lf 4228128799)) (node (lf 5033730115) (lf 675616915288408076) (lf 5033730115) (lf 5033730115)) (lf 16712016073) (lf 3473779))) (node (node (node (lf 319495) (lf 1117009263874179083) (lf 319495) (lf 319495)) (node (lf 26940786663433) (lf 1103503964563554326) (lf 26940786663433) (lf 26940786663433)) (node (lf 15772377291) (lf 82469278318614) (lf 15772377291) (lf 15772377291)) (lf 1693419988264583272)) (node (node (lf 1187857) (lf 12214255656) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 134706147819630) (lf 12819226795) (lf 12819226795)) (node (lf 52232775720983) (lf 8560081975002093977638) (lf 52232775720983) (lf 52232775720983)) (lf 3326235)) (node (node (lf 828750302433935496) (lf 123157516828726) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12819341467) (lf 882806691161735176) (lf 12819341467) (lf 12819341467)) (node (lf 15101296800) (lf 1071978764487606360) (lf 15101296800) (lf 15101296800)) (lf 3293511)) (node (node (lf 14966579351) (lf 1103458883646619656) (lf 14966579351) (lf 14966579351)) (node (lf 13490495683) (lf 828759097855049740) (lf 13490495683) (lf 13490495683)) (lf 130857655943338) (lf 3506557)))) (node (node (node (node (lf 286739) (lf 1116978477548142603) (lf 286739) (lf 286739)) (node (lf 8265006124671624773776) (lf 1103464381473275916) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 127007486173379) (lf 720657310145576980) (lf 127007486173379) (lf 127007486173379)) (lf 1949928)) (node (node (lf 1155211) (lf 16643981323) (lf 1155211) (lf 1155211)) (node (lf 11745452195) (lf 1103475378200330276) (lf 11745452195) (lf 11745452195)) (node (lf 6375989319) (lf 7305703374689027883040) (lf 6375989319) (lf 6375989319)) (lf 3195139)) (node (node (lf 1812111379) (lf 100067101294636) (lf 1812111379) (lf 1812111379)) (node (lf 11879686289) (lf 134706147213400) (lf 11879686289) (lf 11879686289)) (node (lf 122610379350219) (lf 909828291610361904) (lf 122610379350219) (lf 122610379350219)) (lf 3162411)) (node (node (lf 1286173) (lf 954873077937373256) (lf 1286173) (lf 1286173)) (node (lf 4362592311) (lf 8560181037701221892104) (lf 4362592311) (lf 4362592311)) (lf 131407277777095) (lf 3277145))) (node (node (node (lf 1597587) (lf 128652189450280) (lf 1597587) (lf 1597587)) (node (lf 29140078338083) (lf 1103512759985618956) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933703852101) (lf 882786896194338836) (lf 48933703852101) (lf 48933703852101)) (lf 2023651)) (node (node (lf 6346382602072256233604) (lf 109961632350236) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915460059301) (lf 1103492970520854566) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728595) (lf 8560036937906308562980) (lf 1728595) (lf 1728595)) (lf 3178765)) (node (node (lf 10182981046450943836164) (lf 136350985551916) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34638307581975) (lf 675614716802023432) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853205) (lf 999906881764573252) (lf 14832853205) (lf 14832853205)) (lf 3391797)) (node (node (lf 103914386186381) (lf 14227783764) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691389105) (lf 6493920523659648335884) (lf 106115691389105) (lf 106115691389105)) (lf 9076870068535266164902) (lf 3359083))) (node (node (node (lf 11074084997) (lf 12886007872) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120685952419553286) (lf 1103512760522489876) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1044945627757707400) (lf 6494001593950499291158) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 8121147447)) (node (node (lf 1433745) (lf 900814488306286632) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 1103492971191943216) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726248130400632852) (lf 882795692287361060) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3326229)) (node (node (lf 100615985488019) (lf 1835060) (lf 100615985488019) (lf 100615985488019)) (node (lf 7010591510958326464662) (lf 7305658325498614562824) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025195679) (lf 891820484265033796) (lf 123710025195679) (lf 123710025195679)) (lf 3473729)) (node (node (lf 6375596059) (lf 15034171482) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 6051252709085342334988) (lf 14161584323) (lf 14161584323)) (lf 59930565173323) (lf 3424633))) (node (node (node (lf 1368199) (lf 704523) (lf 1368199) (lf 1368199)) (node (lf 57727649128485) (lf 1103472078994309146) (lf 57727649128485) (lf 57727649128485)) (node (lf 13624713357) (lf 6125057707475405668378) (lf 13624713357) (lf 13624713357)) (lf 136905708437736)) (node (node (lf 5435957261) (lf 954873077803057192) (lf 5435957261) (lf 5435957261)) (node (lf 16040583343) (lf 134703328395332) (lf 16040583343) (lf 16040583343)) (node (lf 103367511432038939215151174) (lf 909828290939273254) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3490077)) (node (node (lf 101165808402568) (lf 15033876534) (lf 101165808402568) (lf 101165808402568)) (node (lf 12819259563) (lf 101164197281800) (lf 12819259563) (lf 12819259563)) (lf 15504007331) (lf 3244363)) (node (node (lf 35736342749213) (lf 1103469878763061256) (lf 35736342749213) (lf 35736342749213)) (node (lf 13490495621) (lf 101164465717260) (lf 13490495621) (lf 13490495621)) (lf 1957999) (lf 3408255)))) (node (node (node (node (lf 1106053) (lf 100064886702120) (lf 1106053) (lf 1106053)) (node (lf 2886000675) (lf 1103473177566429196) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177416278150) (lf 738671708118220820) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1900720)) (node (node (lf 1155085) (lf 900805692213231644) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 1103489671851704356) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 101165807894560) (lf 14966972619) (lf 14966972619)) (lf 3285391)) (node (node (lf 10134659219) (lf 109962706092076) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 7305541231908302716936) (lf 3691421747) (lf 3691421747)) (node (lf 122610245066907) (lf 1071957878195994672) (lf 122610245066907) (lf 122610245066907)) (lf 3309867)) (node (node (lf 18143888187405) (lf 123158724788296) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575607) (lf 999873890375827464) (lf 12953575607) (lf 12953575607)) (lf 128108608413863) (lf 3539291))) (node (node (node (lf 872488965) (lf 100059182432267) (lf 872488965) (lf 872488965)) (node (lf 94569074278532) (lf 1103472078591655956) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933166948361) (lf 81369766690836) (lf 48933166948361) (lf 48933166948361)) (lf 1859763)) (node (node (lf 385041) (lf 9150539909450900865052) (lf 385041) (lf 385041)) (node (lf 97318390243469) (lf 1103512761730449446) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839151171) (lf 7305703376888051138596) (lf 5839151171) (lf 5839151171)) (lf 3293453)) (node (node (lf 14295408773) (lf 12885426228) (lf 14295408773) (lf 14295408773)) (node (lf 101717107957927) (lf 693629114774667272) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843421) (lf 999907981276201030) (lf 1843421) (lf 1843421)) (lf 3522869)) (node (node (lf 103914386137229) (lf 1117015867118256212) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115288670369) (lf 7305577262904345001996) (lf 106115288670369) (lf 106115288670369)) (lf 66527500754985) (lf 3162479))) (node (node (node (lf 13221601413) (lf 123158725189704) (lf 13221601413) (lf 13221601413)) (node (lf 819750800901554310) (lf 1103475377260806166) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175256455500754599946) (lf 792716003695263766) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 7986798679)) (node (node (lf 1695883) (lf 109955995041832) (lf 1695883) (lf 1695883)) (node (lf 4228243495) (lf 134702926594110) (lf 4228243495) (lf 4228243495)) (node (lf 117112149942421) (lf 90165859713060) (lf 117112149942421) (lf 117112149942421)) (lf 3277079)) (node (node (lf 12416376981) (lf 15704342580) (lf 12416376981) (lf 12416376981)) (node (lf 9076653869361651826838) (lf 6494019600652427411464) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008928926708908190) (lf 108857557385286) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3195205)) (node (node (lf 10805829787) (lf 128657491050586) (lf 10805829787) (lf 10805829787)) (node (lf 15235342531) (lf 6125057699778824273932) (lf 15235342531) (lf 15235342531)) (lf 13355938164705535279146) (lf 3539321))) (node (node (node (lf 9740061023700435124228) (lf 136347495612427) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 10920940888539839889416) (lf 1103486372645683226) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 13557596300) (lf 8560027925209495666714) (lf 13557596300) (lf 13557596300)) (lf 893021)) (node (node (lf 3288604689) (lf 123159530078248) (lf 3288604689) (lf 3288604689)) (node (lf 35737416622121) (lf 134703462678598) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526426882121) (lf 1044936279760633894) (lf 66526426882121) (lf 66526426882121)) (lf 3244321)) (node (node (lf 85232590831888008332066826) (lf 109964048269376) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104466222563482) (lf 7305766411889671651336) (lf 104466222563482) (lf 104466222563482)) (lf 61029942616135) (lf 3211601)) (node (node (lf 10805829789) (lf 1103478674856214536) (lf 10805829789) (lf 10805829789)) (node (lf 1630279) (lf 6051207677487115059220) (lf 1630279) (lf 1630279)) (lf 7449927759) (lf 100064618266635))))) (node (node (node (node (node (lf 286725) (lf 85765396856843) (lf 286725) (lf 286725)) (node (lf 15100813469) (lf 1103492968507588616) (lf 15100813469) (lf 15100813469)) (node (lf 56630687948871) (lf 828747003763834900) (lf 56630687948871) (lf 56630687948871)) (lf 16040943791)) (node (node (lf 13490004101) (lf 136354475335800) (lf 13490004101) (lf 13490004101)) (node (lf 10994736874783114616842) (lf 1103475377931894816) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 5436465227) (lf 738678305187987488) (lf 5436465227) (lf 5436465227)) (lf 16376365244)) (node (node (lf 11879456909) (lf 1835048) (lf 11879456909) (lf 11879456909)) (node (lf 11215841098488869093392) (lf 134703731114058) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1794139) (lf 891803991590617126) (lf 1794139) (lf 1794139)) (lf 3211559)) (node (node (lf 10537361555) (lf 119859653066816) (lf 10537361555) (lf 10537361555)) (node (lf 1548461) (lf 882780299124572168) (lf 1548461) (lf 1548461)) (lf 108203214782563847118798918) (lf 3391829))) (node (node (node (lf 1204359) (lf 15032713227) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 1103489670241091596) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 747678907372978196) (lf 40136939708425) (lf 40136939708425)) (lf 811059)) (node (node (lf 9731940485) (lf 9150359765465805717532) (lf 9731940485) (lf 9731940485)) (node (lf 59926672416805) (lf 1103503965503078436) (lf 59926672416805) (lf 59926672416805)) (node (lf 1071978770998051014) (lf 891800693055733792) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3383707)) (node (node (lf 12013723795) (lf 123156845740076) (lf 12013723795) (lf 12013723795)) (node (lf 1466515) (lf 666607517010395144) (lf 1466515) (lf 1466515)) (node (lf 990912328639266970) (lf 882809992917844030) (lf 990912328639266970) (lf 990912328639266970)) (lf 3522861)) (node (node (lf 10478164980977407000588) (lf 1035951073020133448) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819292319) (lf 1071931485487562760) (lf 12819292319) (lf 12819292319)) (lf 135805726941351) (lf 3342687))) (node (node (node (lf 2483134469) (lf 136348770959412) (lf 2483134469) (lf 2483134469)) (node (lf 56628003282983) (lf 1103486372243030036) (lf 56628003282983) (lf 56628003282983)) (node (lf 57730333745161) (lf 720658409657204758) (lf 57730333745161) (lf 57730333745161)) (lf 958517)) (node (node (lf 385055) (lf 15033663516) (lf 385055) (lf 385055)) (node (lf 846773498580123788) (lf 134701583564842) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14295916691) (lf 882806693040783396) (lf 14295916691) (lf 14295916691)) (lf 3260687)) (node (node (lf 10256777031044682629126) (lf 13422362676) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135802102669479) (lf 828752500516749320) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 7305793463174249873470) (lf 1826911) (lf 1826911)) (lf 3244351)) (node (node (lf 1302559) (lf 14630469718) (lf 1302559) (lf 1302559)) (node (lf 869298094524989600) (lf 8559955859918876213260) (lf 869298094524989600) (lf 869298094524989600)) (lf 16712016103) (lf 3359091))) (node (node (node (lf 1105927) (lf 116557292945492) (lf 1105927) (lf 1105927)) (node (lf 26940786663461) (lf 1103492969447112726) (lf 26940786663461) (lf 26940786663461)) (node (lf 15772278987) (lf 891795194960723990) (lf 15772278987) (lf 15772278987)) (lf 16577781943)) (node (node (lf 1695903) (lf 954863182198259752) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 16443179096) (lf 12819243183) (lf 12819243183)) (node (lf 9003002017000365523092) (lf 828759099599880230) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3244315)) (node (node (lf 12416458901) (lf 109963377180726) (lf 12416458901) (lf 12416458901)) (node (lf 16711688377) (lf 792708306576998408) (lf 16711688377) (lf 16711688377)) (node (lf 123709958095008) (lf 122052099637328) (lf 123709958095008) (lf 123709958095008)) (lf 3211591)) (node (node (lf 12819095707) (lf 1117021365481701482) (lf 12819095707) (lf 12819095707)) (node (lf 11953868501719538221060) (lf 828753600296828940) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 131407411765419) (lf 3416479)))) (node (node (node (node (lf 155659) (lf 123155771523079) (lf 155659) (lf 155659)) (node (lf 15100813457) (lf 1103509461182251016) (lf 15100813457) (lf 15100813457)) (node (lf 98531217821735768159698950) (lf 828750302298767380) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 131407411994799)) (node (node (lf 221195) (lf 15704342539) (lf 221195) (lf 221195)) (node (lf 11611234467) (lf 134700912476192) (lf 11611234467) (lf 11611234467)) (node (lf 5302214727) (lf 7305658338692754096160) (lf 5302214727) (lf 5302214727)) (lf 210014640521278)) (node (node (lf 792721505079361672) (lf 16643981352) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11879702701) (lf 134706147213392) (lf 11879702701) (lf 11879702701)) (node (lf 12765570287955625000986) (lf 828759099868315690) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3326247)) (node (node (lf 14698143899) (lf 126456722931776) (lf 14698143899) (lf 14698143899)) (node (lf 12684992669) (lf 891787498379329544) (lf 12684992669) (lf 12684992669)) (lf 128108608643271) (lf 3408215))) (node (node (node (lf 1335435) (lf 1138728) (lf 1335435) (lf 1335435)) (node (lf 15235113123) (lf 134699570364428) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745223) (lf 792714904183635988) (lf 57730333745223) (lf 57730333745223)) (lf 2007267)) (node (node (lf 10537246853) (lf 100066027552796) (lf 10537246853) (lf 10537246853)) (node (lf 97318390292645) (lf 1103478676869480486) (lf 97318390292645) (lf 97318390292645)) (node (lf 184723389923344) (lf 7305658340891777351716) (lf 184723389923344) (lf 184723389923344)) (lf 3260681)) (node (node (lf 7748434236364146507923) (lf 119858310889516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387172460461588500) (lf 6493929528659879837704) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6241869853) (lf 891820490707484740) (lf 6241869853) (lf 6241869853)) (lf 3309873)) (node (node (lf 121506840682651) (lf 128656283091016) (lf 121506840682651) (lf 121506840682651)) (node (lf 175926223028272) (lf 6051198665889813790732) (lf 175926223028272) (lf 175926223028272)) (lf 9076870068535266394278) (lf 3457383))) (node (node (node (lf 4630814725) (lf 123157516566539) (lf 4630814725) (lf 4630814725)) (node (lf 88858040197222780681601030) (lf 134700107235348) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128106595131529) (lf 7305649325995941199894) (lf 128106595131529) (lf 128106595131529)) (lf 991351)) (node (node (lf 1187979) (lf 126454307012636) (lf 1187979) (lf 1187979)) (node (lf 3288719403) (lf 134702523875376) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 1044936279626416164) (lf 1744981) (lf 1744981)) (lf 3195157)) (node (node (lf 10671546515) (lf 15033090100) (lf 10671546515) (lf 10671546515)) (node (lf 135802505322663) (lf 8560027915313891016712) (lf 135802505322663) (lf 135802505322663)) (node (lf 6376054815) (lf 891817185730150462) (lf 6376054815) (lf 6376054815)) (lf 3375425)) (node (node (lf 6375612447) (lf 15704342614) (lf 6375612447) (lf 6375612447)) (node (lf 5033746499) (lf 675616915825278988) (lf 5033746499) (lf 5033746499)) (lf 136355080093896) (lf 3252619))) (node (node (node (lf 581639) (lf 1117009265149542484) (lf 581639) (lf 581639)) (node (lf 57727649128487) (lf 1103509462121775126) (lf 57727649128487) (lf 57727649128487)) (node (lf 129207314768067) (lf 8560289131788860375062) (lf 129207314768067) (lf 129207314768067)) (lf 1693419988264583256)) (node (node (lf 1140957193) (lf 1035927976698888232) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 1103492972131467326) (lf 16040452267) (lf 16040452267)) (node (lf 48934106488855) (lf 855785095410728998) (lf 48934106488855) (lf 48934106488855)) (lf 3375389)) (node (node (lf 87970997764232) (lf 12214517814) (lf 87970997764232) (lf 87970997764232)) (node (lf 12685041835) (lf 891813890416492552) (lf 12685041835) (lf 12685041835)) (lf 7181492323) (lf 3342663)) (node (node (lf 14966841503) (lf 1103463281693196296) (lf 14966841503) (lf 14966841503)) (node (lf 117111478853827) (lf 7305703363693911605260) (lf 117111478853827) (lf 117111478853827)) (lf 129207784521898) (lf 3539325)))) (node (node (node (node (lf 548883) (lf 1116978478823964700) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 1103466580496564236) (lf 1335331) (lf 1335331)) (node (lf 927851487757353094) (lf 6125057704176870785044) (lf 927851487757353094) (lf 927851487757353094)) (lf 15973810352)) (node (node (lf 1269899) (lf 16644137080) (lf 1269899) (lf 1269899)) (node (lf 15772016811) (lf 1103478676735262756) (lf 15772016811) (lf 15772016811)) (node (lf 7449731143) (lf 792721501253402656) (lf 7449731143) (lf 7449731143)) (lf 3227907)) (node (node (lf 5570207763) (lf 105564659515436) (lf 5570207763) (lf 5570207763)) (node (lf 12953460881) (lf 1103509466953613406) (lf 12953460881) (lf 12953460881)) (node (lf 122610379350171) (lf 101166881570864) (lf 122610379350171) (lf 122610379350171)) (lf 3195179)) (node (node (lf 18143888236565) (lf 1008922878185996360) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228309039) (lf 8781541966586139164680) (lf 4228309039) (lf 4228309039)) (lf 131407277777063) (lf 3342681))) (node (node (node (lf 1597603) (lf 11543085063) (lf 1597603) (lf 1597603)) (node (lf 29140078370853) (lf 1103464382010146836) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874309) (lf 882786896731209748) (lf 57729796874309) (lf 57729796874309)) (lf 2023635)) (node (node (lf 139275) (lf 9150485866255372320796) (lf 139275) (lf 139275)) (node (lf 95119232770189) (lf 134701315129382) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 828755800930730020) (lf 5839167571) (lf 5839167571)) (lf 3195149)) (node (node (lf 14295408787) (lf 864791188308672564) (lf 14295408787) (lf 14295408787)) (node (lf 11437512784544503578662) (lf 8191029983444245594120) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1810651) (lf 1071964475802632260) (lf 1810651) (lf 1810651)) (lf 3424565)) (node (node (lf 88521223348365) (lf 1008926177526235220) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691389089) (lf 828743704692031500) (lf 106115691389089) (lf 106115691389089)) (lf 9076870067985174806694) (lf 3391851))) (node (node (node (lf 13221568645) (lf 12885426187) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 1103469879702585366) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127556839325832) (lf 828753600967917590) (lf 127556839325832) (lf 127556839325832)) (lf 974951)) (node (node (lf 1695889) (lf 954857684640038952) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 134701986218032) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726246480931749908) (lf 891802891542118436) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3162391)) (node (node (lf 819742003734659206) (lf 128657893703732) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651925158) (lf 747672310303211528) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123160269373646) (lf 107758045757508) (lf 123160269373646) (lf 123160269373646)) (lf 3522881)) (node (node (lf 4228112407) (lf 1035951074228093018) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 828750301761896460) (lf 15235326147) (lf 15235326147)) (lf 59930564976683) (lf 3449251))) (node (node (node (lf 1630343) (lf 1138774) (lf 1630343) (lf 1630343)) (node (lf 57727112224777) (lf 1103473178505953306) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832722061) (lf 828752501724708890) (lf 14832722061) (lf 14832722061)) (lf 136905708437688)) (node (node (lf 2214731785) (lf 13422362664) (lf 2214731785) (lf 2214731785)) (node (lf 1450033) (lf 134703328460868) (lf 1450033) (lf 1450033)) (node (lf 103367511405016791359471638) (lf 101166210482214) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3522845)) (node (node (lf 101165808386184) (lf 126456051843126) (lf 101165808386184) (lf 101165808386184)) (node (lf 12819194011) (lf 999900281473581064) (lf 12819194011) (lf 12819194011)) (lf 15772442819) (lf 3293515)) (node (node (lf 10625612834976808796176) (lf 1103472077786349576) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 117111478853765) (lf 882782498684698636) (lf 117111478853765) (lf 117111478853765)) (lf 7449960551) (lf 3441023)))) (node (node (node (node (lf 1138821) (lf 109960223064104) (lf 1138821) (lf 1138821)) (node (lf 11208532131) (lf 1103475376589717516) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177349128326) (lf 738671708655091732) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 974947)) (node (node (lf 80999653353768227677749252) (lf 123155771621404) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 1103490771363348516) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 855771895499833376) (lf 16040714443) (lf 16040714443)) (lf 3318163)) (node (node (lf 10403094675) (lf 954857684774584364) (lf 10403094675) (lf 10403094675)) (node (lf 1499315) (lf 630578719991365640) (lf 1499315) (lf 1499315)) (node (lf 122610245001371) (lf 882802289893998640) (lf 122610245001371) (lf 122610245001371)) (lf 3326251)) (node (node (lf 51129505521685) (lf 13422477384) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953575599) (lf 1044909887320621064) (lf 12953575599) (lf 12953575599)) (lf 131407143526599) (lf 3162463))) (node (node (node (lf 1409359877) (lf 9060401204) (lf 1409359877) (lf 1409359877)) (node (lf 11544076450) (lf 1103473178103300116) (lf 11544076450) (lf 11544076450)) (node (lf 57729259970569) (lf 999880487445594132) (lf 57729259970569) (lf 57729259970569)) (lf 1728691)) (node (node (lf 647185) (lf 123155771998236) (lf 647185) (lf 647185)) (node (lf 103915728511117) (lf 1103478677137915946) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107586627) (lf 792723699739787300) (lf 6107586627) (lf 6107586627)) (lf 3326221)) (node (node (lf 954848892909928580) (lf 1035933474257109044) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957911) (lf 693629115311538184) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101304989) (lf 12348751952) (lf 15101304989) (lf 15101304989)) (lf 3359031)) (node (node (lf 8117414157133615939732) (lf 126458065109076) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 869299194305118384) (lf 7453151215494289850380) (lf 869299194305118384) (lf 869299194305118384)) (lf 57731273269289) (lf 3285391))) (node (node (node (lf 11074183301) (lf 123158725222472) (lf 11074183301) (lf 11074183301)) (node (lf 1035923583015338118) (lf 134702523662358) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175328513094792527882) (lf 101165136740374) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 7986798647)) (node (node (lf 1302663) (lf 5771788328) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 134703329247300) (lf 7449468967) (lf 7449468967)) (node (lf 121510330671253) (lf 999889283538616356) (lf 121510330671253) (lf 121510330671253)) (lf 3293463)) (node (node (lf 10805764233) (lf 16643981364) (lf 10805764233) (lf 10805764233)) (node (lf 9076653868811560468630) (lf 828755799051681800) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160269275294) (lf 999907975236288582) (lf 123160269275294) (lf 123160269275294)) (lf 3227973)) (node (node (lf 10805829783) (lf 136354072559706) (lf 10805829783) (lf 10805829783)) (node (lf 14161633475) (lf 828752500785184780) (lf 14161633475) (lf 14161633475)) (lf 13355929156955920744490) (lf 3187075))) (node (node (node (lf 9740205138888510980100) (lf 14630469643) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10920940892388331913224) (lf 1103489671180615706) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14765605004) (lf 828753601236353050) (lf 14765605004) (lf 14765605004)) (lf 208914994790492)) (node (node (lf 5436088337) (lf 14227767336) (lf 5436088337) (lf 5436088337)) (node (lf 35737416605737) (lf 1103503967784779846) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426865737) (lf 1071957877524906022) (lf 66526426865737) (lf 66526426865737)) (lf 3277089)) (node (node (lf 10404368996933625331722) (lf 1008922877649125440) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 104466222497946) (lf 855758701360300040) (lf 104466222497946) (lf 104466222497946)) (lf 61029942616103) (lf 3244369)) (node (node (lf 123705863954589) (lf 134702523547656) (lf 123705863954589) (lf 123705863954589)) (node (lf 43435608825923) (lf 7305586274501646270484) (lf 43435608825923) (lf 43435608825923)) (lf 7449927727) (lf 15033491467))))))
set_option maxRecDepth 524288 in
private def p32608 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7da774c0911cb53b9e2ce86149dcb1d94354469f80d2024c34f8ec69dc71b943b34ee1812a026c23f4d838c86360a721ce430199386616b8e188ee71f843b94edf81320b8c07546c180d2033436087df0d5202040038eb49dbb0c540754edb80d23b6a722c0cd1c8a051a76dc07f00121022238c09b08e13b6603a82e501d53b5e21c84aa9da3074c0478ed09d8301a47604ed5866a3892769c4a50ac13b4608c83351cb53b1676284709d9f00f40514ecd86be05841ab4ecb85ca1862763c48700d20f3c7634ec980d23b1e216840a9d873b0c0664ec5805603aa761c6c51cba0202760c00900fd1b2e36580cc9d7f01a40a34ebd8662097275dce5d0efd1a6603486989d731b040664eb7885a12aa75ac24504a11f263f387c90c553ace0348269008201f2758c31307853abe72e872c9d5b38e40424eab81ee09b41688e249d531efc37f81f89d4f0eb41854e2580d239343d2870d049e00540038e249c9b01a435886df1c99390e72182548e931efc3a44ea59c8e1b9a717c01b019a38bc34a471d8f4a1c72751c2e90c211d7e3e7875e9d4308fc1218e9f84420b1a3b7c74d0edd3a763d286ea8e0b1c140664e9b80b63a6615b8e97844208f2361c6c301993a5617486149d2739e41d94e91820e0c62747c313058d1ba610f86e89d1b01a4077809f00fe3a2e72e86b89d1304640a24e1180ea3842141c091050539b63218e6c9d0f182430a4ded85fe0eca388cded0e213a16098816e9d07391c37e4e818f0a1d3435f46bd8e3a1e9435e4e7f891a12c273ec107057a0c6272bc095020e0af472b4e7b842215b273cc7d50ea539de172825c9ceb19b4739c67f0fa61f9c3f24e718e721c4e3e287129c2b033470a807e9c230b947084e6f840e15b2736c64f0cd939ae17a86188f371f9c3cd4e6985ee16e42fa86168fab1f5c3ea46c98d9203323c3c7e70f0d1fc63f987f11c05399e17b861c9ccb12942ae46a182061a82731c2f70c311c5e0668e2f0e2d1c563ef87149cc308742c282568e131f3c3844e5f8dfa39763e786ac9cb301b41368e589cb701ac0668e450299392e38b8e4b060d396601f807c8d6f1f8435b4e179c2e0c1a353c6430d4e380a72bc05b01693946048806d043a394414287071cab1f8438b4e439c861c22720c06d1ca11c1636087df0d691a8604a805101691a7e3b780cd0d421b2a349c7050e1a1a4c34f86a90eda39023b4c6c501991a6606686c10d8a1a4c34c86a90ed2390672080809ca71f3c3b44e51843a0942727c3cf09e6103a726c07d000a0512725c7e10e55392672280cc8d3b1a740664e478f9e1b6a722c6db1c871f3c362469d8d3a1b1a397c69f0e5d3906004840a9c7f1f7c36b4e3d80d6010407b8e3b80fa38e60668e159c2a1aa2374c2f100ea0d0412e46dd8f7e1ba234ec69d0dba0512710ce210e0938de0e881449c6b1f7c3824e299c521b5a372c7e10dc938ce24e85608ecb1f7c3b24e31819a37fc3604e2f8fc21b0a716c0d3063138ae06686c11c531a4c37c81f89c4f1b743df870a9c4b051403e8e238dae38863ef86a89c3f1bec367c7e10d9d36be04d8dae9c3b1a7c3864e1b8fea1ede3f387b6848b1c34066869f0d9108fe11f80230489386610e824e9c2f03343948e158fbe1b02709c07505e2384610f825c9c1f01dc1e8841a9c1b009401b823c8d4f1fc435387e38fc619fa705c4a10ac1360e3278d829c1316e430a47458c960fcc2a084e08d4b1a943a24e07845208ac3204e058c961a1a701c64f0d1d38063e987358fce1cd2351c7d50d461d4c1d74dff8d2637f63bd84ac8cbb197420284f49af719943248d7a9bf7199432483630ced378e3248de29bf3016c1204df78cb61a3a3a7c74f0e7f1fcc39f4df581d2157a6c5c3891b1537ce1c486491b1537c62e686149bdf14e434347378e6e0ec46f6c6a30ea537ae3f887f30e6537a61958db38cfe36cc39b466f8c8619ba6f3c5370d0d1f2e3e5862a8f331e643f986ee9bcb1fcc3cc4de38b8e19d26f0c10d0631377e32485cd0ce91e363f9878c9bbb0df41bf832505351bce3798ddb8fae1cda6ecc317062203aa6ebc5450156082c0e04dd585d60a6a260c4b909820f9c00d875b0fbe1a426e9c53708da11ea6e8c65b072a0cda6e7c22304420e026e6c37d0702026411082ed0535372e04d849b07b211c26e4cdc9173610ac5c84dc9972a2e7c2178b8e9b8f0c1c38287df0e5137161c383809b87034c06b85589b8312840f685589b7f0e2c3434b95888210a45ca441780ee105a6dec009000a0004244842909de10240a38dbb8ed636e63df86dc9b6f10642ccc58f0b3219026dac0dd01c600e26d9c7d70fd1089611182250c8136c603b849b082d36be24e84709b5b01dc33a8663083d36ae30a861d05d236a625280ea9b4f048c2664da58a7a11fa6d1c1e30ab1368624384ae8f3f1f7c3cf4d9f8a7a120a33dc6490cf5367607282149b3701c4085808a9b3301c4227808a8ab712ac3b287df0ef5155e2ad80e70aad365e33f83af0fca1f9c3a84d958c62364e2a28d91871e1a1a6c7c6311b1b0e346c5c5450d0d36263188d878a7a1a1a6c2c5a91ae5360e3368d818d1a35fe3e88d7d8fe61fc26bdc3650ced35e609681929aef190c32a866e9aeb131426380389ae7089c17582649ae312ec2864d6f849209ea335c6430cd5) (ReplayFast.packedGroup 6 0x12840ee8faf0a3a082c2ac4fc380d613cc3f68dbb02993f06022806b01e23ef43f08fbf9c7e1ad27dec19d013d3eee16983ad07353ee602180f904f210fc0404fb78ae217a27dac53f03893ece021842708163ec6772807e9f5f14746bc4fad8afa18027d5c10b1b33015c6cc4fa983ae0cd40a24fa781ea01240514fa58d5202027d1c2d7043a0cd47284fa180820202788c5791e21169601a81210246107c2cfc59f0b4a19027bdc03d1ef53e7e1348e1887bb0f741ed86408e2f024416c87169f3b38841284e89866a3a24713824e9f370afc0de86a09f330b9c08683b906313e5e25c850c9f2b1aec0504f9384323acc7c8ce21049d3e3e22484189f1b122c3d44f8b80e607ac0754f89876a0c627b0c19d1ec10eee1dd86869f0f110c7c2c07f1f071acc7c0c78509613dfe17483189df301cc77c4f7d9d1a01fa7bdc6b501413de615f8d869eef12343d44f75857e1a1a7b9c3a9063e0e027b8c3a101d53dbe0f78da89edb15c42f74f6b879610227b4c60501d53d9e08e81569ecb15ec20c4f63806a105a7b0c1f91ebf028435b86fa9ebb0f5c1fd4f5b84a200642054f598942107a6d4c2f51b513d5e250841c9eab1b4435c4f5387a23d4625084169e9f1e142594f4d8a82138a7a5c03704853d2619487350ea20eba7a3c449082d3d162ca841e8037051c6dc801a85830b043434f4387a2105a79ec7a90d961aa43b78f3c9e833aec2594f3f8886021279ec0810012102279dc6490d0d3ce627681f91d06051a79bc1471c7e1b3279ac4f302993cce26881349e630f4420f4f2f8e5e0c2a796c57b083d3cae2a086869e5339740404f2787a21062792c0f9088639fa791c69b0e653c861e5840a9e3f128c0754f1d8e121dfa78dc3d108920fea78cc05b020a0b0478bc1bb01693c1e17a83a89daf110c2594ed187a20fea767cf0700f93aa604f8ea90d753b2629e821487af0f5c1ea86409d7f07543d44eb980fa3ad67118e369d570cdc753c73f0e65392e167829f0436392c1424e8d8d561adc0504e618a8a06ec3434e519c321c1c727ce5505110d7670c870b1b7238da1aac3550c720d72362c0750d89152e0ed854a8db7023436d4e4380da3ad271ec06d1c85130625f84c09b6f01dc6db469f891e1a7a349c06f0d2537fe0e58e3c9b9303ec76b4dad891612c25cac2d31d4d1fce16e8ed08fdf01bc73047ed8922393a3f5c08d1d191f9e3248dac8fcb16e46e447e1839637fa363c0710d8d1c1603b87048fbf072c75f47d783963aaa3e7c4891d911f2e0468ece8f8b0b5c72847c380be08f23e0c44317290206034808080fb01a403e408380d2020a03fc06900fd0216034808482f7023c0bd424f80da093a051c08d01450a16048828482fb023c0be4181811e0602205c06f0815027e046809e88bf024c22f440980de1022207c06f081d1036037840c84a701b4129425780da095a128c06d04a109560368254829b01ac0a6414780d6051a0a4c06b0291052e035814a828b01ac0a2445d81261172230c09308c1028604680a0814b0234052432d8c8e0cb2195c64706550cbe323832e89b3191426c44d78c8a135a26ac64509a90ca632383288513024414444638126118a336c6430cd919c6321867089a71914269428781220a1a0bfc08f02fd1efe3eb87ca8f5b1f5c3d647438fae1d0a3dec7e70fc91c863f387208de31f9c37846978f9e1a5a3d8c7cf0f611b463e786d08f531f7c75c46918fbe1a423b8c7df0f791d663ef87708eaf1d643ab473d8eb21cf2393c7590e4d1bde3ac86f68f131ea43c446f58f521bd23ddc7c50f751ebe3e287ae8d371fcc34d47b58fe61ed23d5c7f30f551d363a687c28f4f1d343d347978e9a1e5a3c2c74d0f091d8e3a687628f4b1e943e047b38f4a1eca3d1c7bf0f451e563df87948dff1efc37f46958fc21a523aec7e10eb91c0e3f087028cff1fbc33f47e98fda19fa3f2c7e50cfd1f363f5867e8f8f1fa433f462b8f9a18aa34dc7c70c55006e34d801a8d2f1a5c00d46958d2a006a348c69100353c560e982d9073538660368e189c6f04640358e369e2707247894e7780ea39da6eac0991ba9361603a8d8484bb01d412e426580ea0992130c07504c1097e03a825e84c701d4131429b81320a6a33ac6490ce9138e32584e2883301dc20c415780e6055a05ac095016913a632584e889cb192c27244e18c961382273c64b09cd022e038808a8cf3192433c46778c9219da6bcc0971af1064e04b8192883701dc20d441d80ee10726f1c6631bc536c61ec8db09b3701546cd4d7380ea35ca789c08f022a065c0bd4f118aee00e2787c7390e471f1439146ad8d5a1f3c3968ea69cb303e472c4f0d85a603f41d683049e17099c1834e8983a601b419a8e889e130eb41844f078d5a1f3c37e81f89e0b1dec257454b8a92152c72d441f80ee107a781c1e30ac13a760f1855e8e971e943a5470d9d3a1c32780c685077d1de63a687789dff1ad4371c7df0dc537fe08981448daf37fc36b4efd890e12aa77dc1cd01fe38c277cc1df01d53bde10f82429deb087c1204ef381a6035c2b047178e2e0a22778c2ef0c213bbe038805501151b1e2e4808a819b1b1c0664eed82c60d7a75ec10b0052008c382c44d01151b6e38280a28da71efc36946c580d2033403486c50f9e1b6c75e81449dd70a7418341f7875a)) (q (ReplayFast.packedGroup 6 0x9a468445b58e6a0cba2d8c5b50c6a16c27d9c02b003a0fea657c19d195d3d5671f81449e93193c3454d6388da17a26afc33505ba3922686c3cf08b934060e8905499d31f4c39a8328995f02847aa813498df00640038fc498d70c6430e4c658712435a631c4b70cb921262e390e4903f19941b186788667438c19944d3896e134a199c849066601dc03a8071003a00a45d18d0d1ac610b440f82690486338240fc07700e2207a424c8491049207e5c1881e909335ec03b80711706212242ec31d1e91212642e833300ee01c442484290886438c5c94c4989de312262dc3cb1f65217603b807110ba2e0e2e6845696ef32bc1398ce890bb0ccc42e8b3780ee01d4038842908862d5243cc85d09f221c2199d0e306652196133826916d1216e757830690a3037c03b807318da357419a85851aa23c1c6b543339ace0ccc426885b00ee01d4039885118b631ac218836510f2207c424c8491bc6219243cc07300ee31ac03a8c5b109a1734637858104e2378c418485180ee0ccc2778d5e909b01dc039807117462cdc2778b928667216c07080df16ee0ccc1b3836507522e0c426433390b62ddc1998363104621341248de310f10cce039885b01c2037c428833306ca0ea4426839518c90cce428885b16ee0d94411884d107e09b4134833506663d225bbc0e101be01d41b3836510a20ea442683951a01216e03890e316ee438c039807700ea351469e8c6319f610c4277885b1bbe198c33290e590f221341248822a1c7038c06f855ea1c3095c713814c970701cc0388b37066a2e0a86fc3951bee43761d790db8eae1fe25b5c26716d543661c780b3059540761c7901ca1af14e40c481bea1ab0abc18c50d384da09a465d486584922192868c01d0052090a83bc68320ed3b6e357876b085a3b6a7ddc1cd1f75433e1688e428d271a4c12850cd8c7618fc11850cb8536432618f90c7870e0df2862c3cb084a1022861c21921830b7c12850bf89563ca6794877ea17b1d7c3ba50bb8946106285cc59d20b542de30685710b5942d606b80d50c211dde703825c8d7b117c30087a50eed05ee15090b502f6001400a86bca16b1bac36e871d0d760a0c003809ea167362c05a50b18a16060235ec2cf0d7942be03581d90d9142b608281ad016942ae1f08640a1530b5c12b50a785ca0acc113829aa14b04a40ab50a383ae053284fc10301150c0604985d9043a0c04128909f0e1d0c0618090a1850a1c7c84fc74d0c010c061809081a102180284ec2130ad1407e1c2901e983f01cc038821102dd2ff660d8c1f09de2ff283ec07504be00bc07547998f320692311c3850d0d1886310862320f9426e0f09038a1330e3c05982c6a12f0e541d84f6d813602647b6509599ca33d42ec8cfea1271f1c6ed83289f3b3e7404048478a8211fa40bc8470266205a315c2490c55424629e8ee0a11f151423f508d8bea1a32845c7bd0fa619c2607cc0f180f301c0cc8bb6a1130cac39e87dd0cdd421e04a801f013200bc83b4e8f87163a3a842c31d0655420e2998686a1031e94364507f981a06645d7488d905e16f4446507d89aa0cac3c5c73d0f1541ee00f802f047941e62c68640a0ef090c1644fc7891e3f1a83ac2c920d3007c01782429d1f025404c8e8e9823195483a4bd9a0d230440cd8bd8a0d71cf48355075867219bc35287dca0e700f403f8e8b0f9541c610283c0a0df025404b853f040e0702836c685078d41ae3ee866ca0d3065c0cc8bb8a0cf0bac113825ea0cb388c0a2506385ca416a830c6470e6a1ef4154832ea0bf08b41178640a0bb024416786c8a0b7087c12f469180da08643484f8f87a23e3a82cc10d077a0c6282bc5850819415608c8e44a0a709e467e505185ba076c3b4504f81f203ec65f504d8cae1a32825c10d209307840755047821a41160f180eaa087128c20e47f18fe21f42739c6431ce635da7d8cfb1081141060828bc09dcb12242168ee50819392e2ec8e4aa07f142c22e46bd8542027c35e8282a07b074408c817aa0770b9c18c4f33809a3cca81cc09905da03aa81bc5eb1b9540d6178825ca067044c08c8baa9c8b01ac72250318226066c752c1d102f63a940a3502f80c6090a816c063007140ae2b986670c8140a605682c6a04f125c2be840aa04b03a406b825f0046022a811c1e5024a055a807c49b201d39260e58e49029540866ed8752a03f0e7418f837aa03b151405981c4a037084480cc53b0ad9405e29f8566a02b130c3a2501385da0ea2808c4c309c1403e1ec84189b2319246c8500d8a6a130c271500b870e3812804c6430f79144e2a48512a00f02cc24150058be61f8c3da85dca00704342b281e31b55400618e839506713ffe3e687bb0bbd3ff61498dc48fb713ec3ed84d49ff70e441be4ff98a6e11b42904ff78a7206242914ff58bea18523edc7890fb619ba7f9c64f0cdd3fc63e9866e9fdf130c2904edd861e3b727f6c3870d0d3f662968fd89cf339e41d84feb8266069a7f4c4fb1fb93f9e14985ea9fcb0e243434fe385260dea7f0c3130c313f7e110829a9fbb39cc3374fdb83e60f0a7ecc4b90a213f5e036876d1ca638743b4801104a13f5604a810501d53f4e010823c9fa31a1423d4fcf8a6e149a315c5890f5e18aa7e6c47107a6367a7e5c05f04853f2635b87669f8f0f3c2198fc588163b9677280808a3b) (ReplayFast.packedGroup 6 0xef41db8b6917020b44080833503ae1a741b087fc90f701c443d4af383b221e62798146813f137c039809f00e204c40b9409f90f2027c26f807715e62c7469184431a412c762108b3109be027c01f802b003a03e45be811316ba2cdc13682d11cb21aac35886cf0e5e0fec068801d099e04d40ca8b1c96bb03e401f8077166e396435486ab1c7e1adc8688b5d17f2110c5fd4b5d80ee0284051819b1eea0a845ae8c7906ee32e25bec07700e631a42218c6696bb01dc0398c4f19a6044c7d44b31813e01dc5ae4af3884201dc5798b3096bb43b4221843d1aa52cc659883bd00ee04c407180e100562cec5ae86870c26416423f838f05620aec59b8d6104d22064400813310424034271847116c318ec2f54b5d80ee2ca25a0c1d721ad2cc61de8b311677037c06885451d912cc603b84211aca2bce8728af2963b3bac05a487990f2137a443c53708fd1ffe1348cbc837701dc00e802904862a7a04fc07100ee137c5b781bb013d11e60ce80f10141027e03b8071172201c403b80df01a2027c26884ff170a11e443c87ff0a7a08541b3888690f301c40398e848fff01c403b8a050d0e01c403b80731662044c03a8b5501c6038487a81470db21b7c72a8e1d0ffe2cec1b6837316fa2d8416e8335043a0a2412b85f70ba215ec3088b968fff01c403b80731662007403a8b5501a2023c8188b1d08ea02d45c68b8f05720afc2438b6516ba040482a44798842027c03b807109a22e140398b310226151423c87ff00e201dc58e8131168207140788fca8fff081c43c4479803a151403a807700e22d540398b31140a11d40598b8d171e024c2438d6516ca0b440808e45039607445a090ad1675027e038807702620ccc04f8b1d140a034400e87ff016a3fb403b807108f22e3c21a8b848fff01c403b8073013e2c74098816f00e201dc5028e60813f01c403b80731662044c04f8b3b03a23cdc88a409f808a01c403b80731662044c03a8b5501c2037c0138193032a04d436686d11c7e1ae47d4814716fa02ec0e58377013e2d045b0829d054241645b24333a01a219a0ddc4df00e201dc0398b31140a034400e8333172213b427c8b930a7a15b4871910916fa06ec59d87ff0a3e0e1c8598da4837701c403b80731662044c03a8b551f521b6436781bb1caa0b74068801d222a2c7478c80b505722d2414e8b6104320a0a88ac045033604d20ddc07100ee01cc5988113032a06ec09a804516394426038807706da2cec038807700e62cc40898a0501a200741c390b3163a01140cd903d220304d436886e6a1eb01c403b80731662075c0e88b7d06da2cea871c07100ee28146c34fcb80e201dc0398b310396044c03a8b551f9607e437e86fb1c8e1b947d48b7d06da3c4c59d4fcb80ee01c40ce8b1d01a200740ca8387016932be02280f1195d0cce038807700e62cc45c884ed09fa0ccc4434b5d85a20b5c5ae47d7866a1f5a7bac2a501451e9e2a887a70dc1359607080d107763dd418c4b258f0a12ba412c219049d1ffe06f80270712064a3e1c6530cdd137e3e188250a8e01dc01490f9164a1ffc26f910121c62cda26fc5470ffe10840388d6510f210c421484eb084a219c26f8b869acb01d40398029221210b46848c6d1f9613cc66e826910451ffe0b3856a8f8720942a387c3164a1ffc87a8d650aca44226b2d0f50a8e13ac6b250f580ee01c42a3807317222cc42768d658aca21c23ffd0f900ee01cc87a8b370ffe110c6338d2109da35923ffc077166e151c03980291aba348c634848b04da0b447e58d610aca059c65387ff1bfd43d603a8073086210b46848c6d21ea3492889c66d1c033804195511181f209b416887a91c8a1aa4002807ca21b1aa403e50f589e63596136882290f7282c343484990f60d9442447c3964a20942a3802921ea15943e18d652202442427588709acb01d40398d65086210b46368fc509e6208a6b2c0771aca2cda87cc07721f24434218910f885a34fa886cd3b2217110c69c50fd80ee01c487d87e521fa10a45cf50f5884201dc34390e521ea2bcc21684270862355a579cafb08722bca87dc43121f544260398071166a13cc438510180ee01cc0388b91166213b443850fd80ee01c43f28ba4a1f710b42198d68904b209429e910121fa10c42168b25104a43ec69f5107843a390a882d0e515ed43f65928825220201dc882844321fa34e2882c07721fa34ea720c2d71c811f0e15d87c2a20709a47c95101904a2c9487e90f8a1ff1fc473650fd8a7a43ee0b3856ca1f301dc0388b6f16ea10a45b950f7854a385a87ac07700e2282c5028425140543ce13390cea1cf072c0fd506ba0d64212872c02b003a192c1fd4f058f523c125d1c189063e0df2412d0e5164a2e8c216843110492e8e07180df00e2439c2af8ba2a1e310b46ab50ef972243b66aa84391ab94396592807700e200a459b90e721c9209603a80291f963f1441250e78666439c44350eb8fa643a639a9084a1cf13f443850e59722438e7e58d65a1c6358259bc07700ea341c59b8d049ac333642218cd696532ca422184451ac92ca66ae84471ac12c96594807700e22c9461c84431875438e134882496532ca4218842d18792ca60388b2908522c9a5b5c76b1ca636e43b4800f028d09f639c871304f92d6e5b58b5aa1af0b7476a485184a20cc44284fc599ba))) (q (q (ReplayFast.packedGroup 6 0x2624463897502660e545ec8c088c5711c41ef83e1062a00d4012813f00560a2c6e5809b129a255c315816d86ea3e2c32086631de218542e686730116426c0b6462b851e0a2c86390cb063618e412e862b0c2a16cc778462b8b72171c32288e312a6256c49c84b90ade195c2fb862aa20b11c41e982b309051b1e14790c108e2009412190c108e200ac0128379070e0a3c36382cb08ee02b43ed83870ad21a1c84d9128986326ec4c488c712ea04cc1ca8c308d8f3cec23b824305950de68608471006a0de40c980d303ca077436382b31f9a44143edc9551376275446389e5097204cc3ed89c8a20b11c401a8025027e0f841ef86490c82198c77886150b9a4412363d0c1051e0e1c36391270595448625b9120a24f11c46dfc02504851b1e8608471006a064c0ee81e501a60ddc1bc8025027e0e841c384770d8d1bbe3778feb118d1bbe3778de51fb22752363c6190c3a1a1c77886490c5a1b1c2cb835f06d205b21d0c38705160c4c8928471005600d40129127074236fc165512b8b263bc26dfc28f04850e861899125013602b423b80eb1b7e0e84894c633218d449e1bb819303ba0f0a892c49f0c31334e66981749b2b14dc0c48d950a45448e3f8866ea23f173430e50c1a182447a890c1330fb5447e29b85230c623fb23edc6530fb544760318482a2370fd4241511989f63802875d0eb1aed380618e81331c0235da88ace791aed430688a90c0a22f189c19551158a6e1592884c2110ad1438e0ee80eaa1a31ef43e98e6ca1830a3c0c8838721a214dc23284690136120c44190c121c600e2724c06b1c911bce379832ea20b022c0b750fd85de185a87dc11f027d43e61b48170a1eb077410a50f38c3243b62e48ef0a1c7018c18a82caa1a31194056809b11064306145818f01d542c626a86298c520caa856c2ef0c3142a61b48ae69d9f03dc767509f81f642fa35ec4930d7905ee169817a9d5303c47544f39839e3ce238bc1d30e2d2e5e07d8b96967703dc59d4edb81f63b6a82bc1010615414603690509f8703dc0fc4ee581f63b927d6c1d91f853dd624b8fac9d130b7474445a58946169234fc0fb0d3d35860868d60973302545cc4047808e3dd282ac1d52161412e24b9056a06303d4050500785ce412a752c1191d493ef60228fbc8a2712ec2894fcb85b20a0a6d6c0ff1b592e5607e8b948fdf0b6c3f747ed80de1fb23f5c03d0fd53c3629c8f0c970314d45c04d65845235925c6c06317192da62438b689f6707a440c4b1f820e2c7a23cc04508f13ebe2a290069f270e546fb4f0783de3c1a3f0c06b0fc13d8608587048f9703bc3e54b258b222c9279bc051213d3c660f48fae9e2f16143494f0d83121492765c5230c7e0e02764c4a51d0b0bbc075420d841a405a5c0c1891701398610f825c9cb30c7c1ab4e278cb21a2a6eac2e504c537360198021048536a613182f31d9536260828f169acb0cf41304d61877a0852637c21f04c1094e63782529a4718f42d94d2181f21a4a669cf6702ed32e614f8f0c8d2731bc3494c79843a42a2633c05f027d307e29d84e2965304342b547e596521f925fcc381055e37323e0cb29173e1f045d24ba7928e266409988b4965343ec5944b9980e2040c6d44b97888612aa5c9ce2702952e4610c82dd049d2e361578e969703130c29146db81ea123436d4b7d8c820f5c5bbc57500712da61e6845c96bb0ea41c28380967f165485d4b3d844e37523ffcb7704da1ffa59dc1d11c5238da59bc04f086e0fa259ac57708d617a2599c8a1114a08dc455498d813601cc1a9834b1c0e19041f0803892ff25fc27d898c96630a4c1614b258c6a18bc31d8e0716430b9412f4b1f85662c7602e80b4813f1614860406780e6027c0338b1d086210b46364b1d80e601c459a8429166521ee2a281c490e31a2c6bf866e90a3086487948498d4619c2410c1f9164a1c0240cc51f0325200602280f11ec115660e580fd1c89137e1da83a88667208440081331031019e26f90f9013e04c4210807500e601c40338431084e10b488283331a1214f40b78c1f0ab2349407c8e5904da0b443548e3521a233747c9821910a115660708687070e4162199c09f00ce10b421884271aae137c098842101c6037c43884f31ace15648068fb280cf027c03384ef10e2027c033842900e201d45ab90fd09de43e4424809f00ce10a429e84df09de04c427f83330262037c068807300e2009c00e886702de081c2718193167a40c458f80b5070e3622426c7530ffb1f54736406789be04c4039807100ce05ba1dbc53d0ad9019e87c809f09be01c487e8b9b084612245c48b310ffa14f41db887b00ce075c4268b8080cf044c03880670d3a02340498b2108ea2e6243dc071141603d40808b211aca2da2426c0710ffa14f40e88b3f06da21ea1dbc071013e2e6c87c84df022612241db807516b2038406f8331066a0ea45c047fda1f2027c87e8b3109be044c0388b9b09120edc07180df01a2019c10a81950ffa2c7459b80cd1c8a1b74279884d207a368c0c48b3e966f2cdc0a18870966f43e404f90fd00e22e6c26f811309120edc58e80df01a208543fe83891662282c033869d03a22cfc0d78686966301d40388b5905a20b7c5b48613174d2c760388a0b01ea04045908b69167635923fec08d011e2c840d68b3e876f01d40388b5900ce) (ReplayFast.packedGroup 6 0x17cc6cbc2ff1b2d386e2fb91351c3641321b1c54906c542764db852f11711a8e351866c9d9717d4731416da2a605b2735c31f070521761ca885c82db05b44dd437985ee452a1b1d1351c363a520d1c531213905b68a989e306f20d8c0d1816d222e39ac76551178c92362c463509d8a5a230a0b6c3790c923fb4295854502d939ae1068e6aa00b14f43114ff18a7a3fb21bcd15306f13a562fb86570d15302618e87c91fe125ee28687b58a9227221bcc379034625544ea89e50a5a24c42f9909b1d290de64f281a306f20f8629689d486f30e1c0d1845b02da02cc3278c0913a90d8e1b1915313c50d8e8a68531032a068c0b683791cd60f8422d89310be614c432287e30f6a1f1c6ed813313ca0d8c4bd43e1832a0f84735c385013614f484e86230ad203a407391250c660ee46ee837b032600cc14d43e1826614c4322845b126217cc3e38ddb210a0f842fa90050502407c4ba43e19c1245621bcce6b0a6206540b6914d0346454c09985310c8a372c22d89e5220a11c41f089310be61f1c3f18ddb0f6a44d41bc85f5222e176a1bcc37913c13b2e324910522a939ae298819502da45340d1845b22b617d424f8471004a0f7c735853d1f9a15a408280b49cd700d429881950c8a453c49885f3200a1f8c14087b51d9644d43418e6b13c1456e298819502da456a765c31f07023b2c0c9515b8a6218542dc915322b3191449885f32136422a84ec471004a14f47e6909d0169455629e84711f9a1a1c8aa8568a2af18b431785aca2ab00946c451538a7a15927b9c1931ee5453629881950c8a068c22d816d12221f8c6f2853112a612e4286854912a13dce7b9837ea29313cc5e25137846e23fa899c5cd0cf50d8e18f901f073a19941b18b3d06ad3f6e3d78586922317cc48847278eae1c9c39e83b31fb60ab20d1c5370aca068a814c5b90c393f6e0ce832e8347068c4dd4ea38bea44f274ac64f218136ce74a861c99d33a8c30e47cd89f613fc4ce4223a05235da0d1c5370aca068c29b82228f7733a43374223a266231a0d1c1a3044519fe099832f0a6219146d942238a6e15944f141a3844645248a681a3026614c4322853708b619fc2f987c70f9a376c3dd897ba10a25ec89a8de312ed19fe48a91370bc207cc2b48930834704cc29886450a6e119404d9153226e17cc3e3867f1bb61bdc8aa8385225e0e7479d8179031e224c0d18dd91fb545564798237065d454e18f845b22a6191429885f30cfe1bdc3e38ddb02660cbc19586271ffe0a04151829f1fd6365c0bc83910705454e29b91518aca24c28a6d1490a6e15948a6514f826614c43228975126242142f98db2a29b04cc298909b0f81452e0f983b2a29314dc8a2514786ca19e28a2c56512a9450e27d896ea283191c3de87d31cda16e4228513f8bea186289ec2f70c3544ee2e48614a2730c7419450ab87be42aa89bc917126a0e1479d510581d2035c88251358ade17dc2ed51338712062429191318c621a1a897c385063e0e741be5105863244926cac1330f81088e6ca82230a5644126cac2230a6214ac6ca912d8aca231a4bfc97f13051f0631087c08bc30e542f0506b8ca216f483551298996064429146298c52135a1bcc5c706f143063238fdc9cd70c7c8154dcf8c7e431a377c45100ae115a0b6c16d044639ac1c386ef08ee0b1c164830f1b9a43047b980e703ce11c46e78dbe9ee7064c7b950c186f60dfc19290c104851bbe2b286eea24f13ec45f4ecb863e0e9c1bd46ef8dde0e1c0b68ecb03ce449a765c3871d960dea377c38702da1bbc893c3811d9718cc7f646ef870e088c0bc90c1032626ec019816d08b6255412182c9013a1bba735c38706260b0c163912508ee0b042388633006a37141bd81e70325088e29b85651106026c0b684650a6e0e1c765818f032211a476e91270586088c735837aa0530c746744e6b9dba39ac81451279dba00e405882c6a0533b7481480eaa22b17042dd890a8273026c6ba84e109c60f4c09c8038a213039c1d450c1804200940c980e708e142c61e984e0a0170e2c79d4f238a82402a603c3952229038e1fc8482805700ac071416da18205b42a28f23180e42c4882c56513753a4e749866ea163193c059838f08b630262a28c090aca426a604c4b91811426e27d89c8980f0e3c2a28f3b180e2792791c545180e27526b6c65b072a1a32618c1fd01d5302633787d30f0e1e6c26a8fd9026205e40e140e381c611c2603c2070ad12f6629e91088ffb1ff43fb4957863a3c8c84247e586b21f6e0f2812503251f0633786c78fa61cd43c390b08bc31cdc84243a182660cba1bcc6630b5905b6860828108b60e840b6849f0d8e14f430c861505ee16e41bc895513c626244dd89d5118e279425c81331cda1f4c3ee87350f361edc3ab832b0a1a0ebc31386890bc116d62da87d286f3127c2e385cd13c626ec4d289c913aa0de44f046c78aca0e1c79d87da8c571f943e0437989f215242fb8d6c82db43041d0809b08e200ac01a8025027e0de436382f705663b747e691050d0205b44aa862b074e0da44c489bb118e25d40998c0717b118ae2388035004a04fc147828b21960da4618416d88e20f84015809b062a0acc17b8035004a04fc1ef828b0c5605b42388035004a04fc147828b219626ec4ab81f31312231c4ba813317b3421481083b292af)) (q (ReplayFast.packedGroup 6 0xa845fa4d279a4e34d43448d36a3a7026c8e951db83de0df28eac0e923a9476617182e90bd5475e1c88d829c5b039471650b5a16a3dfa8eac0d7063140c602490309fa700cc7e951d387a600e28e8c147001e1ea28e7c113028d47361938156a14b07ac85251cb9cc60eba39bc7370651274e32c89d2a3930bc412f51c7835a06c40bb51c585ea18428e1c35f06d1060e0c181bf03be04ba800c65b200147062798d00a37f041c8d951bd88d211ea753d1391d4e40028ddc58518b507f60c283a703fa054c0f851b98cce46c432050d3807e01fa5b1cb63168e434c656427b846e09ea8dbc1290c8146d68d88356a36742d430c51b1864246c28d6c1ed02e92d8e8d68b62a3630c8c01c51af85e6097a6c0c64f1b010c0616f830090e3193c438511180da44428d6c27304ce2d4a8d5cb791a3609b467e51a98976152432e51a78a8e1ff2847c0b3211d26de4d98549136d2d8e67390d316c530c63a187f68243048409186408407080c6184f719ee2339c1388b629bd737ac6b651a5849237428d1c21d0e2d02a605481c09ee309bc13c8b528ffb1ff47a4439f873e3dc28d0c9bd1f9b14fc737491f8942115a48dcfcd1b49246648c84ff09f6246a48cc91f09fa24628cdc2812335467e0c48526a33b059422949d38cae274a8cdc45b0bbd320e06a80d307511f5e5a38c4d195a32ec66287d7190546664de91978a7e3f9280bc1f30a8e405a8cac2e70751464e1ca83aea3233a04257518f888a27da8c6c6651bbd3f3624e8fcc9e1b1dcc3be4dd78cc6172c33a49cb8712272c4de81890b76375c01480eb08ca154c7864e1b871214fc79d49bd92f6386c4dd852d137a275270dd18d1c3637cc4f2916d939213f48b689a4a31b386c6f9918b93ca426e84d89ba9c37278c49885f31be627944aa8e1b1391462624682db01992dde2b98b76a30f0fcc23d48fd91fa13ec48051858a92249a8c0c5490a1d3fee3c28700897312e4287c7d30fa21e6c6be8ffb0a1d448e3279122937b46044de518388b614328c0c6311b1545fe74084aaa2fb04042564c098caa30228bdc6630b8e19e23c5c78b09ad45e625d85490a1d45de06687a30aa1379618f8de51cb145d6057887a9d8b026c762517386ce41c28b8c6c30ee62da27fbcf931bd737ac89c49bd83120e247e78ff708ca26f42af516f849216228b6c3f3216142ae24f90ab08e13c7e03b8f1ea2d744e411b88f6a2d30f7420f4d819b0219ba8afd15f0a4d404e1c0901306f90bee18182fb0199459e17f90dea2cb035c2af51638f7a1fd43454fe98ca63fa2849c2372125458618e8655066d377617f83ae937b03646ee49aba2b20dea4cbc02904620a5407547cd932e1f344d54997936626f427e89969397025c01785ba935726ac27c89caa2bf12742af508b8c86422a8aec37d06fe02648ac515b812e02641bf5159864a0c9c01c41c3812e02540e1515599120eb46604de98c8e37a28a8c2e3053542c62a190b0a1bb4374346514f846e0ca2713c5491c4d45362a48f48a28b16cc2d7912d8946105a6eec0e503de3772894cd6d072a4372882c2372271430632a90c09c37194c860416d80b202d2015c16d0056386a858c13b09d100ae0b685350aca278c0b6911702da00ac70dc64b0a82386c23883df2161386e3118fed220900ae0b685350c963fb48a2802a99d333a430a402b82da00ac26185352252069c291864b0d0e0dc480883f90986192c04d88831c36198c5be4e1b88b635ec4c489e112ea0e5470d50118a6a4042015c16d222e00aa7eec6670aea1902751c059020e02d2015c02b13c9379659e837a92f7192c6c547e38c7618dc8a845bb87020df4176829a805705b4015911712a900ae0b681a700550d8e18e9088834f192c2a086228273190c7ee402b82da445c0b68f23034e3a8c015816d0c9e04e41f989310be644b209cc54108b6190c4ea89310be61f8c2708de512f500ae0b68f23118e0e2433e85410056372c04d845b229a0fe41e983f313aa11c407480e7093e04e42dd822f167a04ec2718637139216dc1b145bb864a192c2dd8575229e0dec31b83a922a309642db514f80660c945be837b0cce0ea28a6c67d0a82372c22d914d167a138431b863b098a11c424f85b713aa27241b1c36313c145361c485410906138431f8381036213a2751c1a702da192c2a08fed1d4525ee25a897a8b7727842dd87d11afa452c74a51418c7a0dea2ddc9e1134a19442dd866c9d4705b488b8ea31b9645048a2c5f3126145068a283f32281452e3da89d4a28b193c896c9a50f76430288bc5410ac93a8e0b685410a5e15944ea41a782da192c29a8623034d2e0604e8d9e8fd336c42d841a782da14d40d3856513c9069e0b68b8102da069c3f445db89fa249a0d3c16d0a6a15940b6914b034e45142618745126226942ed87bb89fa27222edc5db0e4f08dc48345db8bb6187c31387ba8bb719f422d91170b72193c33787d30fba1edc3938ea30bb5445e33e86710fba1c9c17f8906834f452c0b69145034e05b45c0cb810a6a44b27ffc5f311491fa629a85651311069e22d914d0a6a159432184c30a6a148c0bc91170fd21bd43e38ddb034e0cbc19589310c4e0a8c7ff514d8a6a17cc8a8514582da14d48a2514b9e4605b289ac0fd10a1445e09884e289cf018c02f84e69ff7380c0bc8ffaa09b) (q (ReplayFast.packedGroup 6 0x3034408831b2125036e04c888d18e6224433c882f0b82218c321809710b2036c964906f1cd620ec40883912099036e33c882f003e00bc121866901b6033c04a80990b7209741b48d1b063249de1c382c8a0df0e2483789bca4bf026c04c809706fe0e0c342863f0a4d21a609992769023026c84e88110a6242444344811a1222042446c88d0cf141fe92f8f929dc70b6434e4c71812a00b400f8097027e059c0e04c0d870a34d2602c6390c7a16b233cc679112d207e83f8c048fdb2f54638819b181919e633c86651dc519e633c80db01b216e41d48099012e0e0c31c86748cf3036406d85b9103e026404b87ed16ba18e433c4cab84e209e413b8caaa59703bc83952c98132025c18f8dc49a4718e469152c78abe14cc293467986ce19e2962cb5d07054b0e04d80990bdd4b060cc81f8a28f394c2054ee38b72451a3f6c099012e0e141bf432d8fda3b8c82a427d84fa0cb22dac5b51cd94afe807847ea57b0e1c15982e70702079c07552bb870e276414789aa93b300e40c8915c9197232c29789d8a573419c59285ea95a3192c5688f1b15a54abe50792af16194ade15986a09d173a2c3e55293887e11142198af525262bea95ac42d153d4ace23385e8a56318cc3418d34a55f10b458052ad885a2bf2955c51f1b454aa634084829337266c4e452a781f603e456b51c38c5a18cc3249007077a3b648e152a39db216ba93ec4890959266e9518207133649f2254c6e10f0a12a2952c0fb1f093d2e0318f4b07f51c9e3938930a5471a042b689c8a5430af411f5137a26e192c49151378c9644da94fc3c306d1366e02a8243044208fc3418f371b360b1a94ec4890a0243143b28790a5371a0c2268f611e6e0b1a94cc6810ad94a5e32589baa52b44fc345529380c621ba948c43d08862bd2947c219251b0b44128528b8d6e11e2944c0ad05954a1e3b2875aa503075c8e751dd81f63b6a4cdd28112a1252631791dc916f1924325899b129204cc45b4e798caa39e2942c4ff13754a0e02b8ed090df192c768481782621a0434186490c96070c40b886ea50304cc460527f8d02400a43bcced0c2921ce2dc8681139221dc43990038c3a400c2b648dd91ba04cc44e527d8c9626d2905c681041e15b2433c04d241520fe32588bf129e04cc4d9480d8c96219c4068133107d49ee27784ed15fd49e6333835ea2df197c8b74617a462375430b4e719ce209ea3d5c31d0cbe09248a785890f561cca93bc5311bd149d61ef851b08e104860908038a3d70a3c6e251db969610c466b4ced894a47aa661c4a5093a3eda65ac1e923b52d6e29b8520969f32d45ad8b4e996b32d41368269198532d665a827319d949ce01b802f0052008c1c489aa860b49241398304a4d714cc29f8192a17b0f3422f90bd07d134de03084e098e715c469b4bd3a4d631cc5e94dc7854a03cc6e35271823e048c291526f8c063eda936c6830d0206fa935c19d17a549a616e8254a4cf160491d4f17892e3c5a932c0ef0101498e0e680ff0d95346e9318ccf1a36099c67e5263a4c609d41358ce6a4c732ec1378caca4c31504274525fa1b6425a92ec6450a621ef292dd25b14e6067450b525b8336065c50c4bd7804a022a5e9cbd7032e2f4a639c19b18e5496611b895ea4af24e411b8914a4930104924525584f20212929c04100fd494608c81469c0b14ec7024f819f021c02927c2270b2e097a926c50703250c167578304a4971644320524984e601f2923c4ef0a01491601e807ea4871cbc5ca4fa397722ea45d88fa3176549063b186be915b03fc0fc489f915a227c12488c8a47f089c175825ca47b126c1ec841ea4773f5c2059239802600647215237885212aa19dc06b00da0cea91ace470d2e12f48e7523388da3f3a918c2f304c5154e2a985648f8304cc29887c090b703e442d80809813191c604522f8ca217dc345522d8a82120a915c5710b5d3ac61c58eb0a453018c8e944d389f6134c7f94ea78cb63a9a913c50b18fd34861688d209d8701a476152259c0e0982911c59d1f1d48860808307095a1e14398521f807e04540cb80f702fa478c03f4d659aca107c8b48037068e098290ec1d909da473a90dc4952189486624484ef2189485e1ec8dcb206e15c420f5215891e0f3c2045213822a07240be5211839e3f0a907c1251f6548360e881469e6b076479a520b87961094904c4d107cd3efe23c8fbf0fc1481e07c80808d2309a434852058ae23f9a901c07700e20fcc22950e9a1d21fd2900c18923ff0e241be51fd8a6e148a8fdc61308a947e60999084a3ef14c426c4fa59ada30c46e8469180821a447d251f586261872269c7d30f0e134a8f9c66723be18f41af4fe3870e3f8a8f8cfe7052645028f7c6231e0d467e177905f2195461e2d491aea0af0b5482b45398a72467a84ec541230d068e0d1909c973307bc5cc4b31870e2cc2023c0f3008d3ef60788fbc9abf01b46af469d80d61a725b5c06b16d53ec60e591ce9db710e4021807e8fbf3b6c2168db90fbe005c0028fb09a03023c68051ed8a7a15a273cce790cd947ae17490468fe31fc433851e9812e026c29351e78c16186a8f2c6370c7204ba0bdc0f302f5478e37286aa93a7193c4e951e18b4e19028efc6670b6523e62c088f8830f00e40c3915ca3bb181c2f54d378c0617aa69ac09701320e02688cd111a32) (ReplayFast.packedGroup 6 0x1acc71f87850ada23d40a48a7114de09dc4834a718c2629a4538848d172d42a6189864914f60da41988691023e04740a78a81215229ac75a925294f7053c53d80fb15c929ee0a78dcd153229ec013802d1dba121401a80210c962b9493683fb15be4a5c21c8f829d1320fc5724a7b81ce1a4408e811f14f6373454c814f00f2009c0168033061e3a248038174a52f3b6c5724e8994be18b4319835915ba0974558826904323a22773d1871dcd49b60a78041090a10847c246918d22053c03c8dcd02220c4c5528041113e0cc40a8817314d63e1c0a28db90d5e42a403f80fb161142a60a780350042192c21083fb15ee10e45844f878662031c05d81d722062bc41a08ab8913f19248544691829e0c3c6e68027005a1a04837856d0aca411c250849d090a1a440b0889f147a2934020883e913f00fc4cd883f15f613bc534483f81f63e1a348c0791b9a0444019817302a2049412e8a7b15ca2a645708ae31562023c07d8443079e1a42254ca45030723d44cd414f8042009c01680330d020c5418783130952022c0c186131ec2172412f814f1dba121494b889f02b6057c092856d24da2b9c52288f5107d4a5e08886810c920da40b58163066215b48378b0915fa29ac58a8ab91522161416f80ff0396222c34e506f939223d6324929709f627920a7c62d0c661924318814f113e0da40b492d506bd227e5768ae714be2b8455884ef0b0a27320c1c315004212a404583131b9a009c01686490c960c3c30a889f0c1203ac0a792d1030641bc1b48a9915ce2ac413588ff121e13ec48141838042022c30a814f25a2009c01680330d0218b431986830c6216a473b927f25ae0d640b488f5030649ec5368a6b149e2c44279883e94db21cc27784eb14d94b5e0198e77004e00b47b7834110e6297c57084f315d14b560f3812ea5a3071c2bd842102222c349668a6f06620514370876f20de16a45808489081a13bc589506f8c5a18cc318927906b6079c0b4812e913f0c4c187831509521854013802d006618b4319825f113e4b340a8835f06b629bc7b78169162e294c589895989da266a44fc30f0066097c30a8dcd006a41bc44f8a930b024a4c54f489f86260c3c019825f20de0c5425492d125a61854013802d0c5a18cc93f889f06be0d6c7b7816924f6160452d8a3f12b2266a93dca6515fa292c93d899aa5a719241b48ae10b022ac2968c615006a4a4e251841ea0df009c016927f13c1227e0ad815102c6057c092901d14f62a245588a45032e227a4acc615004e00b427984ef16222ae46d58f6f03d208641358af11d122a0234ac6950afe16045814695957a15f455944a9895228222b4c4fb133d12a6189802121ca05444f88035006618b4319864b061e15a434a83fb09523c6c2e48a0504be282c1ad84ef02ce266c4f744a992b215a418990e502a227c41988111004e00b430a8ced141a122c0ec84a902891a564ac8569062643940a889f100d60cc46e689f70222009c0168033061e0a74501804f20de283c30a8ced141a07640a286d90d6e1c0c7d389ed056627ec048821b0d2a08ec1e5826b140a461c4fc506f940643940a889f1004e00b4019862d0c66184c508848d20de172412f835f06b6401c0b38453141627bc250899b09da2832837d0e502a227c419881110c92173c2bd906f140a0f2c205876b1b7205242778a0aa0df0544013802d0d0218b431986490c9616741af90070942282c2b287cc92b3008401a864b08420fec5018435141515a6189802121ca05444f883311b9a27dc08880350c92192c4fa8569084241bc1fd85cf0c26072c0a28a030af6284436f84231c3a28142ce89f905be086412b456993ea0c4c8728331022215a408e811f13e227cc0e881450dc21e144ac50e58c920da44ff495981fe12ca2b4c9f501fe37344fb8313062a0c3c2b488f50c26284424689590efa12b24acca1113de00d4013802d0c5e18cc318829d1caa1adc7de89ed056617ac4fd82db04360a142ec8a07093a36bc075851f029e04ba2b4c9ef13ea03fc3408569141a36b43bf87811c8e1bfc0e781f9032e256453d812502e125663248369066205443f092970266266c53584fb12b123d6013802d0c6618c46d581ed03d204ba46ec8dd11e9424e18a842120de424c8728b0d15ea2bec219883b141146ae83390630591439696880db21ca424c83784210d021a0c18a830f0c2a282457a929310de0b248d5847ea5a341bc58652cf893237fa966c64906d22baa83bc037004a41da915c6b70f9543968378421062a022c02b8af5212741bc586843b161141be8378437086a2c4a837c42120de3cdc849886f15f21114501486f80ba21ba849d2af08561114502506f8c2a108434086330d060c54837904d08fe0b242f390e5093e424c76f51ab8bce18cc3418077094603ac849ccb5005541be57c844115ed4136340864b00c611fc747c3d307f5346e301922a999f39145b58cab802e10225bcccab199e33f41348b78995732ac138826b168d32ae656827716a52d466e281e706f52d3e100856a968b3dc48d548918c7a17945ae488d969e2244655888d169e22446558b4491232d3c13a827704d62d42446c26f1685210e085883b80ae022a408c023006e0fea33cc53d1e75036e4218679013220bc44685c118e6218c06d88911d1e20ec2f9864320de))))) (q (q (q (ReplayFast.packedGroup 6 0x6c41b48331053a1c7c5358a8111eb286471b471f8376086c020829d11ea3f2c38c871f1cba1e1403f8a71212523d60e687eb00f219241898285066605bc3258149215206541b483310d023f0c37e8e470296208e2b688f4901b0cc40ae8345147629045238a3f01ee0b6488146df86660c4c324828506d20cc43f582b3037601e4340813102de0d1436f856d03051b7e5488ac9157203dc16b910286670c4c324828506d21fac1598095037605243198315053a059c0b08a170402081c36f83331b89154e0488ee286671a0431986830c96064c1bd85530682470c03b8333101a09a452d8ab309de2ae236fc6810c661a0c5278a41146e1b7c51c819306f6154c1a091c3147e01dc1348a4b09de208a36fc21b066238dc36c86df1caa38747e58a62942f0a14324831302c2059c1b483310fd60acc0dd829d142e293c5208a3711ea086c5128195035a3a9451c4a63948e0d047cf8a3e944b35840e381e10296291c50cc6d91caa3f2a50bc2850c920c4c0b0836906621fac15981bb053a060c5648a6b0436044c7c381450db239540598d6103c23f2c578430fa55a2c22142c2850fd602540dd8041062a0c3c50b8ef915ce12147444a178c9605243f58285036e01e40b941b7836e42a2142ca8901ee06ec3f582b31582086c0348a1904ee09a45758ab10c2601d45728aed091a0a1435492531db610842168a1715bd0a1616d8091053a1c543d48285038e073c2ec814f15d212745714a19951203dc0dd87eb05662b0410d8041053a01f435587030475285e4378ae08fd706ec020823302921a0c18a831305921fac53180fb00fe1aa471f8a7f144628645098681145e266c47a856d040e19241b4833102c2289450a8e37142d2866324836906621a040ae8167145e28542b68a75143129fe53180fb0fd641d253ac8f50396052a512c09906ee077487a8a250325298e3f58a8c946b13bc4cd4a258d0218b4319864906d205841af85531db11fae0dd8649053a108484986130b9e15ec3f58a2d161e289455b859d15f6289e2188b08944b09a4861922b0e0d1fae32484212126173c30981bb01f6110c21687eb144a19242e78eb31572167457e4a25853a3a2a3f5c57b146a28a42ce8a1d04d23acc71090c28377298c53f8a751f7a03ec5318a7f20d21fac187904d144a289c76d86b30f0a12b4242848b091228c40dd9046944b298c53f8fbd209a03ec32580630486087c50e8a25146a18542468f1b095a28a43bf85851ca63974760cec10f9d28965318a7f00c6090c10f8a1d1f7a1a0423f802901f641a43f58315061e184c24f8a331df2053c8038271142a071c86b8a24a09b3ef414e80fb20e53ef68268fbca0eb0a74839504d94fe298c53a4fbd94c62a36516829d259529fe531829d143603bc8398a63143603bc0468683059201a43408649062a0a7421090930b9e184c5518aab085a123454f81bb0b3a11fc54987cb09360b7c35a8edf038e1ea2531c2bd14fe2a345318421087221bc54e4a6381622a3403b8a7f14c60af41598a9501221fac03486810c960c3c7de8aa90c263c6c555847b091a0b6c24d8e31038e3f527deca8d00ee29fc53182bd012a1fac0a485b91f7a18542458ced154d2a3653f8a63057a01e40a4864b153e10b45468613209a115483a9077147a42a602c813ea0ef192c5d350758fd60acc31981ad1b8941362168489057a01747dec64b016612b409f877f147a39748694a8d94fe0af454f842d0912298c1598a9515562a3423a8aa10bb20f3c76bce1509592a3615e82b3152a2aac16d862f0bd629fc54f842d0912298c04880950fd60c3c54e8043079639f45508a8d00ea46ec5494a8d951a12748234e7d9dfa176470ac77d0ee6117a546caa7151a2a6c803802b094d2a3603481db1c2929fe15e8aa294c70af407d8aa28fd70c3c18987eb01ee03bc5418e7d14311fae53187eb084229fc15e8a9d154621bc95a4a7f88421a0453a8aa3085a11fc6d88a9e94eb1084340904d09051fae1878313053a1fac5518e7d20e628b23f5ca630292192c14e8a7514fe3b5c5468a270fd606540ce8c6714913b5e340829d08fe3b5c8398a189daf018c121821f042e00a432582af20ee052414e8fbd18ce41cc50f8a1d14260b5c01f807f0d521acc38a8785050a36b42568ed70ba228c40648a171b5e141c90f4fbd8c961a04341864906260a740ca81c10fd6287c50e8ed70efe3974384808504e228cc51186131e360da451a8a2906621fba76bcdad095a28c424281e9029d29fe3258a83153a286c3f58195033a28f453dc061027d29d653182bd153a11d453182bd153a01740a4864b154229d403f803f147a02cc09f4a75890e3e0a531c04314c60af4551843900fe1acc15e8f4f1545298e1f192a88d2328dc7de8a14829f1a0c18a8edd1dbe025483a41498c920c4c6e6814f0d22047408f8a7b06d2059c1988149154a296453a8a831c6e1b843c28aa301ee3b5a0a4c69114f6059c0a792970c96298c010803507f61a043488649062629ec0b3856d08420da4198811d029e0444854925311ea1aa43598e3f0f0a05242598a6894c7053c189864914f60da4198869102ce047c08e9297215249b453f8a631c6e36e4357929124a54a5e07d80f7151d49b6189864914f60da4198869102ce04740a781110d0242a421e92530d52) (ReplayFast.packedGroup 6 0x1df250bc80d176d285600982d5020212240378e3093e7419c5d9430985aa0404244806f085627cc50a905704f209bc13a8b19176e2ec45d7816b0dd22eb45dc81cd0612409c0098e30861327cc50a905704ea2ebc13c8b19176e05ac5d6826f17621ba45dc81cd02020b54184829d091201bc3b68e530f4a1da47ba80910ba22cf45d94a15942a09e4137827516322edc5d88baf02d61ba45d683ad177128562be842b091228542058e53142d28562158489142a285e3bf917c942b0f2c5dd801900120b5408089f3060e0a742be842b09123974384808104a22c645d880571dea2ebc14f8bb3167a17447ba87710ef645f24f9c42b09121cc43c2917c93e32edc47ac1631632227e2188bc290e712245e0480d82c22eb40e4902317551fbe0b18bb68fd7164c83c47e188922cfa381cddd2042453a36fc6df21e22e2236fc423084e2e6a36dc0b509050d665e98c0e84770e1c5a841bb93fa0eb4500414f81f63ca477e41498376052411d89f506b2059c0b089ef141627c44cd84ef09da28145068077029d0d660dd89ff04770c4c1ac889f062619241ac836902922a240af8a5f04762914038899b09de13b45708ae9029f078c0a7435982920d640b586db15210d66573823b148a052454480711336057c0a48a890c5a18cc52f835909de13b40f08ae115d2053e250814e89532a9452c8a9f146a28f211dc14902d20594544414983760524324864b062a0c4c11d833106d24394254805302b6022c09f8a5f084206540e58ae501fe22b4348cf4f0e0112a6189864904760cc41b48a4503e61a042b68183113d0cce02b8482857b015477b423b83e61a042b682bd066608ec0ad84a915cd08ee0f982bd066608ec0a4864b02e2014c09f80b31dee1a0431686330d060b240e0923f06ee0d62199c1f3066605d215ec1f303761a0415e869114150af60b482bd149e07cc36d42bd82d21924189823b06d20d041a281f3053a1b6c53586df15e21f8415982bd0db22b245528e5504363f2a36dc6810d2315b48374245848a0d7625191870b5200dc20f423b837618b4319864906260a7411d89f915722ac41b4816902c60d7c51f8a5b13363f0427784ed143a2acc55d8f37173209162268614847708ec1228333837607cc505929913fe05740c189ee848b08ec0ad8163148a07cc11d929902c6060c573423b8666091411d814906260a7436d870306ba1a445148a651f82292a348c0ff04d61dfc3be8e470d6e1a4438fc1cb09de052a381c64b02d2014c09f81951446297c5708ae5039636f475446db8c5a18cc44f86df02d20d6a199c245047606ec4f88a0513da072c0788a0b09de052c3708785141209ae2449236848b08ec03681bb0d0218b431986830c92192c18a8313053a01dc122836906be0ccc4f889ed039602340788fc113de31c4504826b0c26284416f848d1e0909ae5058615141e3dbc1358a0c866718cc31683130c9208ec122836906be05a414e86df03e61a0434181c50c92192c2b6835d0666285451b819d133622e427d88cc866703fc0f986810ada01b414e81cb0306284c19986131ec2295401d82df0db50cce03b8315053a185452984a301b6053c7b781e706651b7e5178a6b1f82293a1aeca2d149a3f04534433383e60ccc0898fc124b63ce4518433394a62944135c4ed10e509160dd86810c5a18cc18a8313053a0d6c8728a2314be3f0452280530116112c241423b83e61a04316863306260af411d824506660d6c9668a9904d615b447543338c6618bc15e82b3046218b4324831306d20d7c30a831503760af4199807705660524251814f03ce1b7c4f889fb141e27cc135835c8dbf01dc04a868100a23cdc225803907b211ea199c077012a27dc52c8169154a28f430a899b09da3dbc55342458476424c319862f057a0acc11881bb029218b432483130c2a09141b4835f06661b7c13589f7153e2e645368aa48dbf1b7c4f889fb141228140e582d701fe122493346df812a01c40288f3700720fb42284333941e2b2c5378b0d160205a404882d7039603fc244828514a50916316862f0b6618cc1ad92cd25a62a6413588ee847707cc11d82b30c261c7c0dd86df0666091236fc1f30d0227c44fd8a09012203fc2468e491046282a199c0512535091638f81f30d0215b48378244850b044c34e424580da2b2457e8b0914d602443f7848901fe072c122423b8c261a042b6906f162906ee0a48649062606ec3f582b3050a0da419886df06820d0c19980f70476184c38191030e3f0b5c16f8acc8e0703dc0348aad14b61c7c55b8abd0122072c6dc918884770ccc07b8285062619241b486df06860d0419887eb037601040a4829d2126494c35486ab1c7e1c0c38f8269043208ea38fc64b14b61f8471b8a3f14ee06c48544333850a0c4c32483690dbe0d0419983310fd60acc0dd8a87150a0b5c88180fb151d1b7e19983130c920a141b483310fd60acc0dd80790292192c36f880d02de42a40ca81b10e3e29e452e8b3b150d1c7e3f580790c920c4c142833303760acc1b486df101a05bc3258149215206c4198829d043623d407b871e91eb2a2c52b88f514e51c7e3f580790c920c4c142833303760acc1b486df101a05bc3258149215206c40ca83310e3e298459d8a7c8e3f06ec10d87eb00f219241898285066605bc32581492152)) (q (ReplayFast.packedGroup 6 0x493c5d94253886609c42c0825291f301e492d86a90eca49a421985b907fa0d145d8845704e223e292dc42d01f649540429253176a09c45d78bb1043e38441a2925b175149a62448b1901f615ec21687cf00123e12933d23f1765496e07d82e50856036c03a848906620d041a3833d04be2ee42bd81d718b62eec92d8baf24a61aa43b28e3f0f9e005c0a2525b83ae284c7528063047a044415785531765493e0eb8ed49dcf2ea4172825f06622f0c52b8bad178248dc7738bbca46f03fc38f922b84d61e14370521f85ca418c1318eb7175d3be60868ef8a3a3121c1e6845ea18b013c1e580ff091201bc3bf87851ca64864862840b175213ac2bd8bc520ce07b45d9809104360b6c34b86cb02223b940ab51c3884210fc20c83d117753e1e7c38bb4a36f15ec3a6cbc105d62ecc04882e5176a0bcc5e4806b059a03a40728101091a1b2c361874d0dca18042ec8689177e2f142b085070a3e2eac8198180a1c3075c035833521c21da472d8709002a095a870c00f002243828c4c2f110f62ec2180c4930601235613988d49dcb072c0e68bd397520d345dc47318b522ef42cb8bc701da035c06980d5019e3b9458c8f7517822ed4167829f04ea0c1c398878517a53b962d48bbd0b2e2f1c0768041086609dc04086a90d623b943978bb5229f0b3c14f83069dcb2f047728489091a2ef42d48bc89dcb04345d68bc101da034c71f8765008215ec0488a13229e2ef42168ee50f9e2a1400b86af0dfe462406382d905b62ee45e485a10b4e46d45d484f3028a2f141988f07075607ea8dac34d02ae049c8db518980d237fc3d48ba9039207345d58bb9069a408a8a7cbc1008216745e39149888a2a143598785172e2f0a883c21b05ae09a41285093978243c4076810b16322f040868bad21262ec406a9149177a441c12f514982162c645e080ed085a3e0c9295107806e035c20f50f1890e1224850cbbf247a2ef2849c09103960b5c13491031bfe435c198848b091a2edc5dc8bc5179241e61da8f06a0ef0b3c14f8282a0eb13cc5714b0f83b2073c5d48bad02be2c3c58c50738eca29b46c28d73177a15ec2cb840d08662f1a82bc48b1c6141360f7902d8bce409696385609f872edc3748bae9f83042c226861c9f7b1dfc3bd8e4723a13e7e226859d204a10627cec01f0136033c06d8bbf178e022c5e0844d0bf22ef27c3c613178d3dd6038810b01d53ce65d68ebd00d201e40768bc302ee0d141a18bb117720b740e687a9000620fa794cbc51c9e2f144f887651d7a03b4204801300122edc03f8345068639745d8905117713c2e0e682d30f513b5604882d90ed13af675e8ed51def05845db4ebd9782058c0398489090e12345de8bbf1792026c1ec923d1b623af433385a9010e46d276ac48514262c640bb834506920cfc5d88ed504e22f045e38489091a2ef45e4859522d13bd68208ee38912121c245848d177a2efc5e28bc9145e48f276acb19066202fc2428bc3142605dc1a4833f06862ee45e0848908862ef404291690d5215ec71a92689c43093c71080849d7b121404d8489091612345de8bc517920f6420b80891edd3ade1348ea9976e0d145d84ea587ae40b2744cbb7068a2ea2638c10108463a922fcca810bf231c45da45f981fe0f3c243807102163a245e285f9039a072c0e48bb917522eac04b8bc31ede48dc5e4877f1ca6102c2c29023069a2ec22fcc0ff079e121c2fc840b1ca63a963bf8efc8bf32f0c07f83cf00de121c04992370efa1dec3b987a908be17e4745c61317913a2607f848709561dfc72992151c9f13ac5e14d618ef636b2638cc7103961fbc5d44c71981e01bc049848701fe1ea43bd80ff17a5303e16682cf05a20b545d98bb1249e2f225e9ca8124f92d462058581178d2c3e5408bb5020209cc02080810d661e145874b3b976a09cc08082d520ce0c1c14f8bb2961f12148be4aed8212410458c8a8104e601045424ae9876a2eda571c15717512b36113821f24ed2b2e25186149583089c10f82c51d7a2b2a122c21f00462ebc560824501152b2e1ae861495932ecc5d78bb5058a0a7c5644ac1844e2ecc11980d702162ed4162829f158211345e38ac984ea2362560c037082d2af620b80d701152a367b79148951713bc5e14a8581f60202540c429178529fe14f8f0a8ee304043b8877b092e3ada53ec345176d2996210842b14c929e616d90a094eb0b8c53a831894ef1a245dc4a75852600ac539c49d24e929c691f8a6d86822eda532cdb11779298e71b8baa94c3112c41d4a5d80da1b2c72187790032118a52dc091220d295e0b58bb6942b2f0443dc585092e04045288b19176e05ac5e18bad04d610a43bf8e53081610341e78a1509d62efc43d8bc494ab161424b8e530e12102c00c809e94a3040416f826d149710b478b47c584ce0a7c3e24a478a3e372a520c48d178128fe2bf826f06ea28ee048808f176628e61bb8baa946f1744300437585a201b472186c91c2e085c10e87a5053a2ecc300836b06ee17441ba85ba946b000c0088f9c945f078c25080770b2a2f1c06d860b145e03aa518c093090e1b02517c1e30942083c2af4a259b622efa511c0851631287676a8ba890f707cc0e581c917522eac907838910f528665098a191772074c0eb8bab1752362c9074a19893a02ec06391c50ba2179c2568bb31c9e) (q (ReplayFast.packedGroup 6 0x2ee40f18bc503e23e24182c689179107c65d681e103ba08a41138382817b2c6403d80f703e22f247c4821f044e2ebc5d9804100fa1aa43588e3f0e5e0c145dc80bd19723e1a182c1c703ce1cc4819814683e32c6407b807b038e2904564830500060014020869d175e0b540f892ad17690c1603d8ac901ee071c182807d001e4192182c06900f6071c07b8ac91d7238ec5d582e103ce2ee2122c8f914ae284c0b8833d068e0c1412283dd1f123e7c773861a860b295c0b88bc3175201ec5de84ef060a2d3c4804305977a23e41a3833d068203940f48d65044e419c8658f890af615c45e483050b5923e6072825d247e08a447c81ef1acb07a41c148f980f648fc072825d045209145de88f917522f0c2778a570ad6240247cc1eb03ca0e0a03dc8f917521fbc03d48f99aca23e403d4d65a47e2ecc04880e504ba008c131806b01a601ec52b808b175a10846b285a91f162f245e08bb905b6123477d4d6581ca097401180d300f6022c2108a57175a48fc5d9809104c615ec0e38bbd178613bc5e080ff09121034667876b05b236e45dc814703ce40ca47cc8f90af635942cb859d17922ef4182c0d31b322eec1988a57175a2f0424b83cb01fe108c182840b17721dac0f381ef1b7240cc79a8bc49acb09640a08bc71dce2ed413a8baf1583015412148f994ae2eb406980e520b6097c1318baf006e0cc447c8bc704ea2edc5da836106322f0c5608bbd246e2f0247cca57175a36647cf8bc317762ef45e0871f1b76486203dc1c701ca2c6403d905b20ce098c5d78e4d17660cc475b8bc901220b6c5d48bb7068235945e08bad21e203ec0ee90330d3901ee71b8bc70b2e2f2403d8ba903d607b49678bb880f738dc5e38597179216745de8497163240bc03d8bc503de078c47c502f9c6e2f1c072825d043e2ebc5db902f0b8e0da2817cb19176e09cc5da83bd076a23e66b28bac80f72ef42798bc90af6071c198814b0dc21dbc6ff840f00f6004c00b869d05c20b6c47c8bb89c6f2c640e380e5142640bc13b8279178a2ebc5db8bb51cc2416c1a28341067a0cc41a38ba9177202f45d681dd20b22eac81982af1c6e31cc36c86e520aa06043448bbf0a0e42ac5e4502f83da07bc0f18ba9017a2eb27c4c0e504be165c5e39187177a0974198857b038e2f0c2178153175213bc0a586e10ede21cc2064e4d975e09dc1398f869bff13cc2064ac98bea0cc406980e504ba48fc131821f17662ebc04882db1bfe3e245648b189bff0cc491f8bb305b60244072825d043e2ebc0118263038e034c6ff808b048a10845de8bc3092e13bc9488cce9bff2c6405e8dff178e125c2ce8bbc9acb02f45e38b1901ee2ee40e380e500d235941988e61247e098c5d78bb30b3a165c5de8bc9092e3b5472e889f24a5359605e8bc7163203dc5dc80e7142607c45d78273176a2edc3098bc9060a2ef42ce8d64860b071c1708497060a13cc5e281e9175640cc2bec08f0d390c165b58e490122004c5d9840f0af6419a0f8c0bd178e2c6407b80e5043e42e482d8bbd0af6165c5e4849718b640bc5dd40bd963203dc07280bd17920c147268277175e3984831857d066215ec5de843303e22f140f48bab1c6e1b846dc876f0d5e01fc00487cf1781393618280bd17922c6407b8bb9038e039c0728069142639341988e11175e0104918825d247e01f42bd85a70b52085c5d986a91cba381c5de82d91daa1c547e38495177e2f1493a92d18ba20a22726cb1901ee071c7268baf00823ae403e8bab0d5207a471f8bc502963cbe2768bc29c9b02f45e48b1901ee15f45de843303e202145e286a903d238fc5314305817a2f2458c80f71772071c0728bb505a60eb413c830506623cbc7264305963209e45dc83ad05a603dc7308baf00820c1414e829f1766089c6c28d7305362ef42bd85e71f8e2efa05ecb1901ee2ee405e8bab03d24b3e3448bc4a59b37fc963d23f01222eca2bec0e50b52416a0f8c0f709e612543ef8bc0817b02f40e38b19011e07c45de857d092e10cc34c92c704ee087c5d741f183e605040bc81f1011e02f407385f51632284c96680370456087c1138baf083e09dc2d58dff1c0e124c9368bbea59b02f458c8a41258f046404781c701ca1b1205ec0e5163202f416d82e105aa2ecc5dc8bb5044e07ac0f38ba917564ab45d7804104ee3ae495ac33104b94ab61d38e10a21b390c3d4800722194a6e03b80db01d60b9c7348bb4a52f12145e0844524fb03ec25850a580660d345384f8b84b2284c2d4859d0b562f245648bc71c0e2c647c590a517513e2e10f8baf008209dc1138bb305b60244178802f00523e24075848509422f145e081d9088a03ec7614f8983c207bc5d692cf17892b26113821f05e200bc0118a57011649f45de859d08262f1c7c5817115823e24564527d8046022c210822717662f2416d8259006615ec24b927d081a4a5c5388ba8a52f295c5d681cb16d64a4607f8bc0a4fb00cc5388a8ca4db17ac93a4a8d95162ea2398c2271766087c5d7802f005249b42d48731151a2ef2936c03725262a2c5de5269844e2ecc10f8baf006e00bc01482db1792493c7b78bc509e62ef492dc5a92525493e16d8bc9059e2ed4398909294e307ac0ab48f994e22eca129c33100f201bc24480fb24b61aa472e87651c6a49a447c8ba904a62ec41a090671772) (ReplayFast.packedGroup 6 0x394c3bc846316d217445dd8bf9175e086434b804116323eac5408b509ec3076c4068343177138560ec81cf17523bdc5d64b3780d2122c06c87a90ef63722532c48d177e2cdc2ec83cd1c291cc601b841f247a4a4c20d848509422efc5e4809314ca2ec4113822b176617c42ec8731089a112458c8bbb079a38546e44731844e2ecc16d821f175e2f1406c8bc71ec22c6413b80410e6207640ed8ba9214a2ee27b0ca570ad6278a532c09309422f14210848501b2085c03682df14ca2f1c3878b1914ae2eb4759c1cf20ad1c3e2bf82df04e209443878785252d2996210844d08922c645dd83cd0086372484f877d04d21dcc5d7845f044216be2ec8bb289b717d410b80370046284c2bd857514ca0cc41908fdd0cce09642d78bb11ec20b7c12b8b191c6a1aa45e080d91db62eec22483fb1b62136c23f4a65806601ec0ab4029806601ec571848d01b215ec03580291d662ec4113859d17662f1c04882db0d921ea43d2877b0c0217645df8a6509593ace01480d9042e00bc03d82df1f1602440498bb3177e0b8c110849b175e3dd458c826904a238d43548eb29f170b7c035848d01b2085c03d87690e12095c19a8bb717720b9c26f4029805e00a40ec81cb03ae2f145d68bb90942401a7c4c2d917653e1e0eb8e5d00d6036476a8bb30d521d940a0800f002e1ea416e82d317622ed47c38b1920ce15ec2d487cf17793e1e1138ee7247d27ce0eb806b01b23d1c1eb86a91cba1d9471f8145001e005c77d8bc906ba2ef424487cf1daa15ec4f943d781b2284c76d8bbb07ae01fc210842d088a2ef45e3859d08353d1e0eb806b01b2000c0048005008205145d786e11c8e418c3b7857b0f9e2ef42d48bc91df7123417087689d832ee40eb8ba9039a3ade0b08bac9c6f09b49034cb9977a108465c857b0b0a2ec48318bc3175e43146d64cb9977a0f2c2448421131b102c729877f1b5901965dd8bbd07961224037809b0842036403d849d19722f2471b8bad00ca01c40858f751db23b7c1738bb117662ee42c281cd228e3b52032c09b093a32e45e48bbd177601ec5098b1908aa3adc2bd85851762418c1728ed9164a2ebc03290671baa097c5d98033212649b44c68ba89d6f122406c8c5a9c6f2ef42448bbb01b201ec52b810d16323b648dd8bb09973127403d82e91eea47ea5b5c42101b212ca59bc0d91dfa2efa531c4a300f60ba47ba801f01b63d845e34a258126289243cc0f700fd020e3878e350ede1aa4205800901051c7e216849710f2076c0ec8bb91752298c2bd871e94c710b424b8a630e3f03645e184eb0e3d298e2c28bb1069a375243cc42d01b2125c03782db012203343d486cb1b721aa43b7887914c616145d890631baa2ebc19880410102487c5d484f319563cd2531c09105b6125c03780d90d961dbc3d486a9085a3b0243cc06f01b21b2c3b787a90d5210b42bd8ec08afb024414f8e1683d72dac20441e59ea207861ec83d108f9071e03d82cd05aa3dd45da407b838e2c6403d84211782034c5e1883b086a2eea0e3c07b178202f62218bc280f701ec5d88bc1017a122c5e281ef177207b45d481e9206603647d48f4f0dc102f65e081c703c22eb405e8bb903d6079c0f78ba920662f145e184ed028e15f437040bd9782036405e81e500f62ec403681c705ba21e45d481ed20ae2f1243cc07b176201b45e080d903ca071c16e87690e120cd412b80150d3907965e080d900f62ec404780c1175607940f381e917522ee45e28f2f21c115f63c28dac849b0f447a341e19782036403d8bb1038e077c0ee81e10afa2ea2123cbb501bf3a2c5e340d981f603fc06f40bd8af603645de80bd1632091c226844b178e2eec43c80d9177a48f45e0807b176201b40e380e5177e0f34255877f0efa1dec3af87730f522cdc22f82d705a22ebc2e88bb3176a0884157829a848f03645de80e7083902f6531807b17620b741268247177238dc05e4a638af603645de807b1762039c5e18eb717763e3c5e382711972000c5314eb7978201ec5d8806d038e010c76d8a630d52092471f87a9011e003c5d5814503ca2ea243cc09310f11fce03f8009081503663f980d891f3108c7b540d9978203645d481df03da2f145e1856b085213ac4ce47f3978203645d481e51756023c0e3807b176201b40ef8bad01fe07ac5dc82dd03da2f1421090568afb2ee45d5903305ba0cd42be471f8ab6103206ccbc31782122403d8bb109de03645d68a5703ba078458c8bab177203ec3f940d9978203fc915807b17621c7c06c88f89c9b1fbc58c4b91866a2e4271bce23010932e603d8bb104e232e45e28447010a1aa472e8e3f20a22ee40f581e717522eac27690332419298e03d8bb100da071c71d808f175607940f38a629acb15c42f385ae997301ec5d881c703da07bc5d490d71771298e50e8bb891f30cd45dc4879a47a2efa398c4450e61091607e80f901bf2eb452b8b1881b3071c0f581e703de2ea48198879178902f60f581e714c62ea203dc0bd00f62c6453e88f880f7036405e81df175a03dc03481ed178a07ac5dc807b038e01f472e80df247e2ecc76a815589162f0206fca7d0179036605e80e501be0364509804100862ebc5dd821f04be0974333834b02aa3a9205ec24501792b265368bb883e3167412f40bd975202f40f8473189163b0a0f8cbad03c2)))) (q (q (ReplayFast.packedGroup 6 0xdac03681251756023c060876906a203a401a8353177a27c452a4353883e105c2bd84210d81027e07480d505da2ecc10e809f06a62ef21b5c35101d203540928bab0252049c0608035004e00b405d81d50392074c5e28bad17723dbc52b900705e22f2458c8bb5176209b41a98bbd113e3c5a1a9c07b14264a6c5e38599083d0d460948127006a00b4509835306a22f242f18bbd06d62eb477c8bb5083e39a42cc8bc686d70d445e48a4106d516ae2f28bbe86d704945d581c90bc62ef41b58bbf0b5617962bd923c8b5716ac5d8806d024a2eac04780c1005a009c03d835301d603b436487a5019a1b741b58bbf06a22f2408880350302141c51b84708bc70d445e48ac9005a009c03d835301d603b42d58bb1024a2eac0608585092e178c5d681c916b9178e0768a57208214565408f1716310dae1a88bc90926116c016802700f60d4c07580ed0b562ec40928bab025203040888b51204a2f121a8cac900f61c6c5dc85ab1762049409481270182284c28a85d106a219042f2889117660cc410e8e5086a30d4c509807b024a049c094871b177214542f18bbf159200b401380eb01da2eac060811106a220341d483ab1bb22ed4185872b0dca41541b545e38bc6179c40686408a2b2b24016802700f60d4c07580ed0e362ee42d58bb10252049c09280c1006a284c8e2857b0b3e1fac5de8bc71f122efc7d684710a2a47bc5e08331091210ac78ec4ad1e3a09527c4cac9005a009c03d835301d603b42d58bb1024a2eac060848f16ba07245d68a5720822a043498b1896bb27c491d4b5180da023c0ea80cd0dba4152564c02d004e01ec1a980eb0e362ee42d58bb10252049c01a8a131f162f1c5648bbd1b6e113458c826d16a12b26016802700f60d4c075871b177216ac5d88ac9179228545a8cbb5176e0d0c1da8c82959300b42d58bb106a63e2c5e38129024e284c3f58ac91766184430985e7176a2f045df826d1632295c2fc8bac95930494093871b17720a0403d8b5d14bb0d0c5db480d86a22d721a9c7f306a51de624e8bbe86a71c6c5dc8353176e0d0c4064353890a16ac5d8806d024a2eac04780c1019a1b2436e87a506a62f243bc849b093a2ef42c28a3700551de60928bab011e030424285ab176201b406686dd06a62f243b48e5302222efc82a8bc509422ef42c283cf13e2102a1a9c11106a51c6e0928bab02221c6c7c486dd0ef20d4e252849f06a62f123bccf890dba1c6c3f981251756074c1c885ab1762023c0948127018200b4019807b14261de42bd859f0fd62ef45e38f8b1f522ecc5648b510ba2179c5e28bbf092a142c52e4fa983a603040888035043a296c7208181091e1c1c2838bbf1caa4b442384f8b80f609bc1388bb51eea2c625a8d02d15911de67c486dd0e361fcc0928bab03a616ac5d88111006a3e2c7ee8779177e3ea45a88dae8ef300d438d8fdd25262ef43f981251756023c06081d30b562ec40368f8b0d961de41e7861100f6174423185070ac13f7638d87f3024a2eac2d58bb1006a04a47c58f890dba04445e2835317563ea47d6d1fd08e13ea603685d10bce468c5d94f9fa5262ef27c5d29310e62ef27c4c71b0fe604945d581d30b562ec4036808f0252049c0608a13019a2f042448487177a2efc2cf923c8e371c6c3f9c0d917811c6e5e4871b259e330c01a8f59177a2edc2d58bb10b0a01b40928bab011e03040e987691cba394c0b188f50fe62c62661c4970926428238dcbc90b562ec403681250af61c6c5208bc91756074c04780c1019a1b743448bc51986074c088807b0ac22d4628381808e3704945d581d3072216ac5d8806d024e03040198ac91766087438d8fcb176e0a740b18b191482296c1348fd3175d1c6e04780c102221c6c72a86dd0d86060424b84930a0e2ef46e58bbe9593431c14d45ab94fa2d42196c5a30b561902060c2cd0066030412e8f8917922b245de832d0182032c088807b14260cc41918f8b0af6165c3068697178e04a42658ba90ac22f1479a86e10ede37fc2158bc09f170304166803304bd3e2606082cd006609741708f8917712fe601a925a959303045fc8ac9018200d4170925b17913e2653680c097f303041668b5180660972196c0c1059a00cc196825c86a741545df432d81820cb45e482e1159105365fc814c865b0304166811100660cb425184a5093e2f045de8bc5177e2d44132833115020d4c5d484f31e6a2fe66dd921486a700cc06082cd16a20994509812502520d4c1a68bb9233e3e225a8c32d09462ef424f8bbf079e12945e28bc10182032c08880350042009c0168a130af6165c5e3842b08161d9c372915920aa1a5c0968baa8ddb3eb45d4432d805a0b3401380c1006a00840198a1322b20cb412f86978b424782196c03501820b34088807b0252132c0968ba908e22eac5df86110af616a45de832d08c315845e240c5a18e2cf41c140c1859a009c016803300f62ec416882d7176a2ecc06080c51dba0a6a062cbb105ae2ecc16e8bb906ee030416f8bc900f603141b5cbc5209a132c2b040c597620b5c5d982df1792179c5df85d105ba2ee41bb8bab0196044428590550dda1de423040c197620b7c5e4849f177e128c5de83cf094a2f140138bc105ae2ecc1688bb505ba2ee406580c50182044401a8021005a45641bb836b1756142c82a86e70dda) (ReplayFast.packedGroup 6 0x2fc5e385910b2e04a405d8bbd17920bb624b8283813e2ea404781d10222030434e412981762ef45e48497013e2ea40e8808f00d603040888035006601ec198839b176a091412e923f0d8603a437281810a0e17ac2388bbf20aa118205fc0bb177a21cc04f80bb02f216e405f82f30fe616845d481d1011e2ef403580c1022200d40108027005a00cc03d8a13019a36e41b58f35178a12942b084cb2372097205fd1e5180a16b431d812e817704a458c85a30af60c0404f8ba9018200d4013802d05062ec419a8bb9017e02ec0ec81cb03a22f145d68bab09420ddc8038bb3176a087413682511c6a1aa41a940bf813e2ea4180828317622edc19a8bb902522c6405f85a30af60cc4060807b05da0dd426f8bb486eb04a458c80bf0b4615ec0608035048a09b41ba84a3082e108451a86c086eb030412280bf0b4615ec0948b1904da296c5d9809f17520c0419a8bb917920dd40478a3885db0b9c1768bb5176609141368a5a85070c0419880331cee48fc12e8bb517660bc41228283177104a62d1857b06020cc404f8ba90066295c5d681cb0bca04a45dc45e58bca027c5d48a57175a072c05f85a3004e00b403d8413089a3f045e08bc701d6036417a82e705e22f245da8a3f1761179601a802115790d4606b8416817f0d4405f8bb886a303242d1857b06020cc404f8ba9006604a619a8bb10e9a097205fc0bf16321214013802d00f60d4407582f502510d467e081e51782122c5e240bf817e12142d18301066200b4019807b0bca03541a88bc704f209c45da8ed91761179612e8bb104e22f1c1a8c595025102fe1a880bf090a00d41a9435180f212142d183010662027c5d486a91c6a2f04246848b1dc62f245e283510b2a2ec45e3833504e217945dc8bb720f2043a2f2c5a30af60c0404f8ba9004e01ec19a8e41177240e45d945a3806a168c20f44ad81b212b22f1c3771765168e04f8ba90182044424284a109362f145df8bc103b2024c06c8e45013e2ea42508f2f17890c0618084a1178a027c5d4848503b22f0406c81110182126c5df80930d390c0601a8301082d16669118bc686a312345fc8bc886030c04370878516d62f02180c421013e2ea42cc8bb90b4602ec06481cb06a22eb45da8a5716320c045d8826d1782030401a841f0af63c72180c2f10601168e04f8ba9022205122ccc09f175204440eb81448a9716a430d451d84e228d471e4351813e2ea403580c1006a147417282e705c62ec45dc8bb303ae02441a887f30ed1147604f8ba90182044401a8027005a01ec50980eb1eea03b40868bc116322eb40e581450d3a36e404780030d5e2eac03f812b025a10842228db7178d0c06016802700f603ac04f8ba90066284c0ec81cb03a22f145d68bab0a3a04ac196825e8507024404f8ba90182044401981d705062ed41808bb105ca0e6c34e8a41179216a412f439b85ca0dae01992b486030dac04f8ba9066a08741418bb503ae024403580c1006a00b41a887190ed20a242e885fb17920ba45318611163216545e38f8b1c490a0e04f8ba903ae024403580c1006a0a0c5df830117620cd41b583510ed2121c5e0430186020dae25084a3060a2f12180ca1306022eac095812d065a1a62141c301175604b409580351426126c14185e517610a0e24d83011756027c5d481d7012201ac0608111006a087419a83510e321d1c3b4828905060e6c2e882ff148e38645e2870b0a9a36e485143518e123cb463c4301813e2ea40eb8391050201ac088803506a2060428385a30b322ec410e8301177e372c2e88fa30e2e09b4137836b16322f1c2268b3e8603044404f8ba903ae0d440c080c10122141c2d1859917620cd42a58bc500d600d420f857b060231e45e4870b145e1d247dd8bac8b47128424d8bc50a162efa2ccc0c1013e2ea40eb806b0502178c82e87a5006a16645e486990af6168c81b8bbf0bb21802375ce5b0d5b0cc413045e3806a12141b585998b52107a1b5c4851792124c90b8bbe86a3027c5d481d7012201ac06086dd019a049c5d88485006a107c2d4812994822f22093c6eb0e961c743738709043a0cd47e5824f05fe3c5204fc035013e2f240938f9f06a2027c5e482e9176a0bcc5d8812905ea2ee412280c1176e058c58c88f502c202143568bac825309b4726412786a2027c5e482f317620bbc5d9821d05d22ed412282f5177203a40928bab0252049c0608a130af6167c3f58bbd178e09bc7d4870d04a1027e1b58351024a2eac0478129024e0304509809f176a0b8c1728bb31762178c38387050af639043f78b1904e22f1c38d859917791c6e5d8806d092e1fcc36147058bc60d4404f8bb505ca2ec4036812517560dac04780c119861b0c3f78bb7163203dc75b4699806a107a2f1c12517560d4404f8bb505c62ecc1728bb1043a0dac07480c1022200d472a86e5051206042e885d90a0e11c45df409f86a203a40948127006a284c04f8bb10bc62ef42f2c32d083d178e04f8bb1048a1fbc58c84970066049c09485e3176e04945d5836b011e0304019834504c215ec47a86988bc7284c13c8bc7176e0d14130859b2495027e1a880d50042027c1368a1504de2c645de8705178d0d4e0428421082d027e520806d048a0dac1a881251756023c0948127018200d4364872f1c3a027c5dc83531632295c5ca8bac86a7)) (q (ReplayFast.packedGroup 6 0x2ed40328bc70b522ec41378bc10fde2ea40618bc28afb07845e48a63176a128c0328bc701b6295c5d6807100f603ac16682f305de0bd45d88bb3177209bc10e857d0af609442d1c7090e5a2e522beca57175a07845e482f5177207341778bb30122298c5da8065178e0bcc5d8826f00da0b341228bc1172a1ca43d48487177e0f6494941e585aa1da20f0c5f500ca18520e3c2d1091210ac2c0917d0efe394c3848f5a8187030c52b8bad03960b440368065178e091406d80710882415c5e281e51f82071c2468bc91ede2dac5dc92430f05071e168806d1c61030e1688065178e024c0618011177e0f6424d8bc3088245f43bf87091e5a0942032c1c7179201945de844d03c22cfa032c065176a303c3f78ba91782295c5d680d91786137e24481cb085213bc26f8013199d071e0328bb5181e2f0406c8a57175a1fbc5d481cb00d612340e38bbd178609ac2778fbc89bf10a426f41c7889a28945e080d9091a1fbc5d4806b00ca2ed46078a57175a072c782406594ae2eb47ce81c700ca2f220e3cbc114ae2eb403d8a630a2a2ef42fc8bbe80cb295c5d68f9d038e3eac5dd8bc114ae2eb42268bbd197217e45e28065177d071e7d58bbb0fde2ea45e181c709de13b45de81e51789071e5e08bc3086a295c5d6848d01b21fbc5d481cb133a15ac0f28bbd0bf20f2c0f58bbf093a071a28ac49f05d23dd226fc1cb09de07aa230c48908463c82207c489150245f205fcbbd17620b4403780d9090a21ec5e4849f094a2efc5e28093079e2a0405f87691ca6393c20440bf839e2eb452b8e4f163202fc90a43b985ee2f242528bc500de0364242821f044e2ebc5d982cf161e15f21cdcbb5048a128c24d8bc9177e097c10f8227175e2ecc13a8e4a86eb07640ed8bd283e31cc40f8434d8942107c5e1844301b200dc1e483d9177e121c83391af176639f45e443059baa2f04180cbb705d70cc41a28341068e0cf45d489f317710a0e04f807b09de2ea41a68156825b09b41228e5d010904a65d481d71439049e1e887e081830b9409440bb867a2eda04fc0bb177a21cc5e0809f05d62eb204fc3050fe602ec5de8a5715022c6404f80bf8ede1acc042409f81762ef405f8bb1150200b4013812717920a0c5e28ced176a0c1452b8b191a4215ec04f8ba9018201ac09687f306023cf490a8409177e006450c4305824e2f2405f8bb105062f14013802d05d62eb452b8ced163209b45da42eb824e2f2418087f3025a027c5d480c10222072c722412785062f1417587f3025a02ec5de809f17520304088802d00f60c145da8bc1024e2eb40e587df16323dd424e8bbf01263912093c12705d60a0c5e28027060a2ed45e0812d013e2ea405f8bb10fe6030405d8bbd0b0a43845dc802d14ae411c1dc8a81163212748ea904b04d22efc3b68baf0f4a0abc2d78600824f2f0405d8bbd017e2ec42c287f3025a027c5d480c1024e072c5d68a570a290c1605d8bbd017e28545d842eb825a02fc5d880bb177a027c5d480c10fe60bac5e4858521c22ee41738bb523122f02175c12d017e2ec404f8ba90182044417a82ef17722ecc0eb83351dd104b605d8bbd013e2a3205fc0bf025a027c5d482f11772075c8db412d813e2ea405d8bbd151602fc1728bb5048a027c5d482f11772075c1758bb30122030408880330dd502fe5e087f3017e2eac096812b013e2ea406081110066284c1828b1914ae2eb40e5837517921a5c180826506621a721bac0bf175604b405d8bbd013e00d40108027005a00cc509825d04be46e42c88bc71dce0c245da4305813e2ea45e087f30182044401983050d8a075c5dc803302510dae24e92aa860b02ec5de842d00063e12141c03305062ec418282f1256a0c1404f8ba903b202ec5de84f3017e2eac06081110fe6396c04885e2860b1fcc5dc80bb177a044404f8ba906d6076427980c11cb60c04182436b85062ec4198809f175207640198261236e0972141c0bb177a0dac5e48585013e2ea427980bf175603041418091016e2ecc870837717710a0e3f9828286d7027c5d481d901762ef427980c102221fcc7228301817e2eac01a809101262ecc5df849f0bce06442384283813e2ea406081d901762ef427981111c89049e7eb9239081d02fe05d8bbd013e2ea4060808f017e2ed41228127178a12548e0412781762ef4439802d017e2ed4093802700f6091414180eb013e2ea40e8808f00d6030408886c30dca0604176c5071de502fe1768bc9017e2ec404f8ba903a2023c05d8bbd018204443f98bc109122edc8e0869d178a0cc419a907917710a0e1768bc9013e2ea40e8808f01762ef403580c1090a127c25286cb177e2f145e0876f079e13cc5408408824f09141768bc9017e2ec404f8ba903a202ec5de80c1022201ec07482f505de2ee45d98335024e0a0c0c084950a0e1182176c0bf176202ec5de836b060202fc5d8809f17520b9c5dc83350fe60bb2180c7f301762ef405f8bb106020dae50a8bb48603027c5d480bf17620bb45db833517720c041a9c07b09bd0bb605d82ed17790c0605d8bbd092e027c5d481d1011e030408883310fe61a7205fc033017e0c041228b2117690c060bc80bf060200cc3568282860302ec5de809f004e00b4019807b090a125c24a8bc9178a0bcc13280eb064604bc2658ef2825329b412e40bf8fe6) (q (ReplayFast.packedGroup 6 0x30c0148bc700ca2c64034807b1766024416b8e410e1238741ad835301d6121425086c9178a102e7b090af17510d4e5d9809b10660d4c5df435b9766024406c8065163201a417482e717922ee47608efa86a7163c2ca85f11792176441a434b97822ed405d807700ca2c6403d8edf171a126c5dd8bbf0593010c07040bb977a030c0328b1917820364216848901760d6c5df42bb8662285c5d44253866a2b8a0f0ced50e1231e205dc0bb00f6026c76c8bb1177a019458c8029178e184c5e48bc105be0d4c1348baf1426078434382bb047d07860328b1909120364061847318b62eea0e3c2e321a902ee5de80c300522f1c0328b19142612140e3868504a60d2c3098bc9178207845d88b2523560b242cd840b177e12745e2871f176629d405d86408817019458c842d01b20d6e2ad8ec683c30a74242806516320b7c1a98269175e0abc5d9871f043a07821a9c06516320364525434b8626094a164d23f1c220b22129c02901862f1c3098bc900ca2c645e0842d01b24754242806904a62ec411f8baf176e0ef41da8bad17720bac0e6923f1766494c72e8ed484a7019458c82df176e0ef41da8bad1772073434f8bbf093a4b3a0e3cbbd1426094c0e391d484a70a7401480c3090a2f1c0328b191426184c5e48bc10d0e0ac415d8bb3175e086c38f81e194f22f142ec8778838f0eec5db414f885a2a12070c439029d030e5e08029178e03843098bc901862ec42c28bbd0af6071c8078bbf0926019458c80d903c20b8c18c82af175e09a40208bc3088642fa0f0c0d900522f1c3098bc901862ec42c28bbd0af6071c8078bbf00ca2c645d981e11c1e2eea0f0c49303c1071e0618bb100522f1c3098bc905be11245e08bbb038e01ec03b8edf176615ec91e8bc1091a03640328b19177e07861e685d908be1dd472e8eda81c3030c5d8857b00522f1c03d861306222f245e082df0b0a2ef403b80e1084211245dd81c71dbe03ac5d9809b14c9071e250849b178a2efc04981c681c301ec07084a1178a2ba453b41c788922eec0328b191c2a2cda070c07701d600c420c40c38af60382014c065163200a42bd80c30815038603283051631030e01480db00f615fc2c08bc9177a0ba478f402980ca2c640148075176209c441880290186199c03b80750b72348c039835b177a019458c82531781030e5db8029018603841a940c380ca2c6403a8bb104e201cc3f98bb905ba04a2014c0db00ca2c6404f807b142600a4138827717622ebc5db8ed91c22087c1a38485067a1fcc7528bbb0186316c5de40c3893611f2014c0c31792019458c807b00522ec40f08edf17661fcc7208e350d5202140328b19088e2f0a014c1c701862f2406d85b900f63b640148bbd180a2f040328b190866036c04f8a1301b20d2c5d78e11043e199c7528bbb08c2010c3b786b3150900a6242809f082a2f04206803b1b6a0964014440d80ca2c648a48bc0838f019458c81c708170c145d843df9c0e097a1a5c065163210cc0208485013e01ec7e38081177e1aa424e8765178a10346ff8e8920e9071e0618bc900ca2c6403d82df03c23b7c5d987f31c8238d4354834b177a125c0e3434b80ca2c648e180651445078616f8065163212143f981c7177a128424d8bc1178a2efc2228a310e1e07540ed821d1756178c5dc41c788661a4a061c0db00ca2c6403d82e9178203ac06c84450946127c5de8bbf1d8e1dbc35981c703c23f1c0208baf20c6030c5d841e180ca2c6413882771762418c5d741c781b62f040328b19093e2efc2518bbd1d8e1dbc35984a5178a111406c80c31762169c03f80651632027c5098005008601045dd8baf1c22087c752833106961bb2061c065163209c4042406580f601c40328bc701b607845e48515038e030c5da82e90c1203aa061cbc1038e14542bd80c3177a07845e48065178e036c038807b091210ac2d182f301d6127c2078bbf0efe0f3c8a341c78a2a15ec0618bbd03c22f240328bc701b601c404f8a1301aa042c5da8bc1091210ac0e38bb10b4e15f413a8baf176e0154730821f067a00e434b8ea507920f7c5dd840b177e394c638457d8a2a07845e481c71762169c2d08065178e042c5da8bc101862ef4215848914ae2eb403d8a130afa2ea48be87830e5e2e548da8bb88afb071c5d88065178e042c5da8bc101862ef4215848901da14542bd806f14ae2eb4038809f039645f43bf87830ef6394c397840b08c210345ca8013079e2eec5dc87a9177e015c93491d2838f030c5de8065178e2f040858bb501ae035406d8f8b038d14560618bbd00ca2f1c06d857d1762145406a80d702163e2c5da81c7178114560618bbd00ca2f1c2be8bb10b0207845e480db14ae2eb4038807b0b462ed41748515178203ac5df8489085612941e7898d1789168e5d880c300ca2f1c06d807100f609bc2d180eb017e2f022d1c065178e09bc0618bbd0b0207845e48a57175a0bbc17a8bb31772168c720457d83c22f240328bc701b6295c5d6807100f60bcc9189067235e416c7728bb300462ebc2be80eb011610845668a57175a07845e48bc1094a2f1406c84850122030c5de806f0962415c3c082cf0dfe2ed40fd83ab23a915f604880c3177a01bc0328bc701da042c5da8bc1059e0a7c13a84891c2d030e06181e1179215f42518fc10839030e0f08bc914c6) (ReplayFast.packedGroup 6 0x93a05fc02901aa019458c826d04ba2ec205dc02901da019403e8b18813f003c03a8ba91772019458c8273013e2ec419a881a813f4b1c007cbb901762ec406180df17762f0404f80911766089c0498bbf005203449148baf001e0cc403a8ba903ae03b40328b19017e2ed40a28e232491037e061800f00060cc403a8ba903ae00a4076806516322f0421c906500fd030e03a8ba903ae00a407680d500ca2c6403487a90ed21aa47298bc1017e030c5da8bbb01b23ee41398bc7175e42e482d8bbd0af61182061c0751752075c0328b1900d200a407687a90d52035c06880cf013e284c05f8bb5021e2edc19e834701862ebc020827315da3b0c5de84450b31030e10f8ea4817f01941808b1881770cc403a8ba91772075c01480ed01ae019458c806921ae440c138826d175e2f1c5da8bc1002b02ec3d487690d3a1aa43848005002a3b6c03f8257177610b42bd8f8f177902ee0148bc100ea2ea40768065163202440078bb3028a2e346dc8bbb0d5e3b6a03ac09f00f6055c75480bb176a01d45de809f00f6055c01480ed01ae019458c826d1782043c216820f010a1aa42af8f288177027c03d8157017629745dc40bb80ea2ef404f807b02ae3af419880bb176202fc2c2858101bd02fe01480ed00ca2c6416e9103175e04345d681cd00d2316c5dd8b8d03c22eca05dc09f00f629f40ab407597822f0c04f807b02ae3af4198802901da035c0328b191426110c05d8bc900ea2ed40868bad02ee0bac1a18349067e2ec45dc916905ba07342bd85950a3a2f1a05dc0bb00ea2ed205dc06516322f0c221809f00f6055c01480ed01ae03440678a13021a05dc1a4833f1e7245a41ee86a909b600e401d807e80eb019401482f71dee043a014c0bb177a02fc01484a11c2a2f12014c0bb177a019458c802900ea2ec413680bf01c22ea40eb8bb900f601dc81c8bb305a2091406186a90d6238d43978e41060e29fc2bd829d175e383420f40e1978202ec5de802900ea2ec41688065163209b404f807b02ae0cc406186a91c6a093c12a80070af648f47988bbf01c22eea061cbc101762ef40328b19005201d45d8826d048a03640428bbb08423d0a05fcbc1017e02ec5de802900ea2ec41688065163209b412280c31776010c21c8ec3146a024c2d540c3825a2ecc04c80bf01762ef403b802900ea2ec41688065163209b4122806900f60f44061876901262efc24d80eb05de2f24094857b146a05362108db0825302ec5de8093177e126c03a8bb11f1e222c2bf8bc6818702ec5de8129082e04a405d8bbd09362efc049841b0af6030a096cbc1017e02ec5de802900ea2ec41688065163209b412280690122087452d905d0ed215ec38e8e5d01b22eec1e88129201e42ec5df8bc90bb20a22094c065163200a403a8bb1084204b206cc04308722a12061c0bf005201d45d882d100ca2c64136824500d2443205fcbc102aa2f14014807517620b441228065163209b405f8129177202ec5de8077091a121c5e48bbf01363dba05fc09f00f63af40ab40bb97820ff4014807517620b440328b1904da091403d8a51017e10b42448bc901762ecc04c82ef01d601cc5d480d90ff6030a06cc1d701b22ee205dc0751762019458c802904da0b442448245085a1a4c2bd8a5117920ff405f821d01762ee48e2812d0ba21c6414440d9813e01ec50981d103b2072c5d58bc5175a0db434381af0a2e064a061c0691d5902ee03a8bb1043a02442448065163210b401482d104da09140348ead00ca2c64216802900ea2ec4168826d048a38840eb82ba80eb00a403a82f31cc501d65e0807500520bdc0328b1900f602ec5e380db04f2111407580c307362ef41848bc90772129424f8265178a2efc19883751d1213cc0a69215000a1dbc359814e81872f1c01482f70186152c5de40c38af6019458c8445005209141848bc9093e2efc763876f0d66495205dc02900ca2c6403d8a1301762ef424480c30af6165c2cd859117920b5406c81c704e62ebc5db87710dd239841a2860117720cf45d485d10d1219040eb8bc50d3e2efc24e851b1d89071e12280651632053c01d800900821f3c5d7876d043e1cbc775824081b312240328b19085a09147c140c381762ef401482f700ca2c6403d905b175e0104139814f0d621cbc59d825f077241f205dc59d03e100a60328b19176a00a45e380bb01862ec42ce830481872f045da80bb00ee01ec1a980c3091a121c5e48bbf05d2026c07540c3976a00a45e38e8b176a030c0e38bb305ae2f0406c8065163201a41ad80910ed21c2463c833106a602ec03b809f00f60d2c5df809b01d60b9c1298bb886972ed406181c717660b5c5e080d900ca2c64034834b06b70d4c0e38bb3043a2edc5da80bb00ee030c0148bc700f6032476082e7076a03ac309831901362f2414e8bbf0bb229e21a9c1c717660b5c0328b19176e2f0406c8bb50176030c03484850942126c2518bc5177e2f241a58f6103b22ea21a5c5d9012242020e3c06516320d2c5db8269175e2f0406c8bb5017601dc034807b1dbe071c5c684a10936128c1de83b517762f145df8bc9175a2ee421c809305be073482b434b978203645da80bb00ee030c03d8bb706a63b7c1a584850942126c2518baf178a2efc5e482190126430c16f8e1d0816390a1a9cbb7178203645da80bb00ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x136e1f684da8d9736ec20a46c5807e03dc03e46c188fe2c7423d46ad926a17cc4f546998d0a400a349c46d1f6d0c1e18383b08bf722cc29789a08bf319442de866c8be3333468c826719f1178e34285650ada151c2f145e5a1d23e4a2f1c1f320fd16be04a82c48b4721341d84027806a009409f401d803a009c03885a28b5b23cc2e0897c8b57193c889459d8b3a1bf22d4c0631e35168e09f81728b3b391c20a42d985ba0b6467244f58976152427a4599826e04f401c442b839210aa061c2dd0185137e07f84de84d703fc135458f81f249520e9c5311fd505ee0e9817a8b0309b4829457f891e3432114c62f045115f624488f88ab703bc922454b807a499228ec4eb2435146e0cb92128a2f14d47f741dd8356077228ac6451fd113961928996830f0e240c344db8a6e46f2256c0a72235125e3d391ce88e736c423f44618bd217bc2518e8488670e148ae442b81e24b0220ac1d124a1103e03581d70d91103607990f68817147c6d743f785de179c7ef43dd87ba1b7c2188429084a2e1a1eed0ef07ba10f421a8b8e87bb354c2218b84845318d431e822885e30bc413143d78e860cda1dcc4591e62115a126c38d04990e6e09e83f709c90dd612c823086b7436c34743538c8643421a6c1f305ee3a4a094c38b02510d2e09991f68693099c6e34347839e07343f843438c8a266219fc8770c390cf62a084e0861314fc2b643078e9e0cda182c6431ce90c063d6916e85d701241f3924101410b5e05d863b24650aee2a1838903890a0e78885ee84ef32b466283351899099601b914484bb072c0fc42578b2e48c212ac3dd082d094e0e58ece849f01747ae424d86c241c2123d2111cbe21e2122c8ad1c3e3cca120c491207d08f608f819283bb047c0ee819284530f7420d42278af202ea10fcdcb1aca31ca10ec29324ed07c6301920483cb181c7b441e187f213920e3c603227506be107856a82ab026c24e9044828b0e141e0412d8d0a0f02094c313077d03861558f0f0651037e1f9926081a312ec8c040cb8da204d2063c33909da37da060c3951bb902fe0f7855e817b0a4c2f740bb88da17ba03dc63d0c6a0d5a03ac48b03b61ea2032c2f5209100a607e81e4802b0e341e1401181fe3e32007c4671f6d001e00a833100f62ec403a8ba9000e00a40078e11175e493c933400f80ca003c008401580ca003c014810f00f62ec40038075175200a405d8bb9002a2ecc9278baf043e030200ac0bb177201ec5d8801500ea2ea40328b19005203b4113837717563ae401d8041175e0abc11e40bb80522f0403d8bb1002a01d45d480651632001c06580c701da0b847a38bc900fa1aa47c38f5480f72edc00382dd17720b445da83b505ae2ecc16f8bc900522f0400a80751752019458c80ed01aa01ec1bb8bab0c262f1c1d4844506623ad40424015800e00a406b80d5019e00545d882d105be3e2c1234015800e032c0328b19002a2ee41698bb517820c0405f4015800e032c00a400f800e00a40868bb505a62ee41678bb305aa2f241688bb10196019458c800f177a02ec354907305062f0a05dc029021a2ed40078bbd000e0b4c5dc82d117622bb47e1400f800e0b4c5dc82cf17660b545e482d1176229b46c240078052001c77a8065001e00460878028801f00440038873177a032403a8ba9005203b406b80d5019e019458c8a4117822f242458487001e2f145df8bb107b22edc83c8bb90176435a008c00710e62ef40648075175200a407680d701aa033c0328b19066200445d88bc1091a121c5e48bbf07b2389405dcf8b1e8a2f1a008cbc1001f21cc5de80651632122c2468bc5179216a41a64007801e001c5d88011002b29b403a8ba9005203b406a80651632098c7098baf04e609dc5da8bc7021a16745e08bad177a2a343ef401180220054354871500ea2ea40e88bab001e001c5d88a3b01a22ed41bb8bb31f86086c83b4011801e001c5d88a3b00ea2ea401480ed00ca2c640348e3b000a010434e8baf066202ea003c011001e28ec00380150d661e1401480751752072c5d69041095a00a403a8ba903962eb48208065017a2c6200ac02900ea2ea40e58bad208203b403280151631001e06f8bb5002201d45d4802901da035c0328b1900d21ea43b48e3b22221aa43848007010a094421084050af610745de40df8022003c51d80d180ea2ea4014810d175a072c5e080ed00ca2c6403487a90d52005679f8bc28023003c03a8ba9005203b406b80d5019e019458c806904da3e2c5da8bc7021a2f045d681cb14761ea43b486a91ca63b6c0088bbb0012001434e82490f9e09345de4011805203b40328b19017a01fa007c075175200a407680d700ca2c640348bb903ae00445da8bc1001e2ec419a90d704e2440c5e38015175d003e03a8ba900ca2c640148011176a04345d6800f177238445d792cd017f019458c8e11175e0104014830500ea2ea45e081d701da01a413b8e77247e2f1c1148bb30b363b5472e83d68023003c0328b19002209cc13680bf175e087c5d84011805203b40328b1900ea2ea45dc81d70022435c5d84011801e019458c801100822ebc05dc21f0052027e06a825c802301d45d48bb903ae019458c8069005203b471d800f177201d45d4802901aa024400180111766027c5d78221017e02ec3548e35018639845d840c3866a) (ReplayFast.packedGroup 6 0x35c43941fd810e096c062866701b638243048603135a076a043c0c5069a036c2dc85b1010e07bc0fe83238c16076a0fec0c5010e07bc2dc834d0b62036c30d82e703b5021e2dc834d0b6203142a380db0c2a17d430581db03da078c93c83231a46104447a808703fa426c43841fd9f9a116453d816e83b7157c2b080eb041e295a062c6ed0b3e03120d7c5710c06358a0d1c6091c1103160ed825904b60d3406d831f018a068c01581fd1509068e2dc818a818b0c7c0ed825904b60d342dc81a3018a062e3018614818b193c37681af0cde036c2dc802b018a22340fe845507da0fd401c818b065a104a22ac47d1fa20dec853861c865b1f446be80db0b7203ac6bc8089065a0f8c2698ff5136d0cb623d84550d020cb2209c8bf13661f044a741fd8c12104c25341a3835e199c06d85b90a56068c0fe888d143a180c59a80eb095a061a446c02b211e26f20d7c5b9035d1bb62dc909b035f3a1c0d7459f872216e47fa8d8086973bb41ab41db869a16e42d881af03b60e4430a85f5069513de3ab8a6c8697426c6c041db8b72199c68d802b063e0d342d881af2136193c2bd80db1cb20d7c0b1816102ba05440a9866f08ae116470487d30fa210441f185f50c161e1c3c680eb01da076c2cf84cd09ee31944c28d810a6e0fd423f89d9020e08fc8aa888d166623ec1a588de83b72bc45888ab9160e282c58481db05ba1bb24dbc9b71e9106be06d85b9035e18545a78a5a874f0e941d380ea869b0c7c1a6457387a244b21a6ce090c120d343338a8b069a036c2dc857323be0964540c5411502138c27083f10b312a062a084c5150221822b9c0db0a8215ca545c64b04a92a062cc83f909d115ce2ba857294f3157c0f485268ae718ec2b9859909c50d3618f8e090bea2994438834d1502180c6c083910a8e182c30480db14f20964542c02b018a063c53e80ea9503267453fc5c1120d29f629b88870a42029c3954a79869a382453285f51b020e4443885470c06182433385b906ae0d7c0b1802b0a8e199c53c91df0c5618ec5ad899c94f344b412a83d10d0211ea1a6ce090bea299443885470c9e16b42dc861d069a47b238cc2c30e320b1a127c47b049e11fa532ca650ad129de0a48e2c922324444ae4a759a6e138a536ce67075d29962e084ff11fd298e06d85b922a6297619f83b694b7182c07545b18c12104c2d847e5863e0e743f2912e86b70d6c1d84065841e01920a2c39d0289295e299856c94ab14c489044f78cce12d431d863f23be0d7c1fe814109ed2946298852d1189292e12c91de948314c44634a3f870e47c251dcd6d1d96464a51cd0d9211e3ebc0318e8e873f0e7c4cb4a37a2d6247251ac5f523ad15a62b48998945f28bc518c1f3076d28be83f854722a526764d08549133928960f991ec838302cc2a281c09447151c8f647e9a47e1fa2307c60d0c1e03aa50ec60d216e126c7db4a19858e089438c49ad863e07b40f480c506bd20d641a8d868f3316f44d645118f32144250bc86109c5285606a8d9c942708dc4a34379a27242141198131203a0de486c45438a8639ba386c6530609007600e870c8edb00743b64731803a1cc2395c01d0e55166600e8598886700742194699803a1a62230c01d08c10cfe00e833e850700741414155803a05524f9c01d16ed079600e81e493e300749144065803a01924f5c01d2579276600e92ba93a700748dc49ab803a27624cbc01d1355263600e927e923700746764187803a061a101c01d040523e600e91d2873f00741cf48f5803a46c2461c01d22b1227e00e8b7c913300748234893803a40e2448c01d1db9220e00e8fd490f700747b74877803a3762439c01d1b5503ae00e80ea8073007401c4861803a35d242ac1f30351213622d926e906b14f48a9856d123604146c486c1004a36ba419c1f30ad920c600e923303223fe42368377050617b47b780a7110d20ae14991410179207e1c48dee901b19043fdc01d1e211fce00e8095215200e46ba833d87e20cf2387c4f30e1d0f2e1e583e68fe3099c4fc47ef96ae2d2c1338b66803b007444147ed8a8e35c200ec01d0fc308441db407784d23152039c389174501c671a86a91c6d019e2448408803b20ac3f08067003a01cc1b2885500ee01c44e9888308ae0edc0f991530a8e1fb42dc87ef0cda22623f7c5f911251fb63e887dd1afa1d5c1d982f725291f86033807700e2172422b407380ce007403b807117060da200ec88300e201cc0ba8207003a480c033c06710c108261398b588153082405447df921e27a42df89b08f9f16e48fa47ad821220ec27447a780a6022a3bccf3708f91c9e39389548e9f1d3c40f47759186152445f47718bb234523b6c09721c51d3e3f6819d032e2f42079c0f317e604045f640f381e603d468b47478d060f1a257c6891aa10d461e8844b06a107ae3a384ae8027333c00981ea8e9b072c0eb8c9e8e970e1c1bd4749890e12ac3a3ce8101451cc6320872b8996132401c455383ae154a38fc56d03c6159238ec4dd1b4d1c6e8ce856c8e33016c12146c58a36478c36247178af20a442f5412f8322132c097470f8afa3f247d340c383ae0cd45c980c28e1b0264764470b811e3afa383c4ed08291c162168d208ddb09c42228a308dd7192c79546e99aee35fc6b6409f813e022a090c07100a6048236fc4a50c31)) (q (ReplayFast.packedGroup 6 0xf02387cd1118c235145fa8d3b1a7e1c3c69941fb81ee07ea38dc71b16e610a45b7471b8862442a2c3d153076e172419f45618ade17dc74a84eb0b0d0ece29d84e9222e1c6c38f8e0a86f329444dc852f11750cb6464852f13ad0c6e81589f313a5076e1bc81db11f625940558e6d0fba1d5c1db915303e6151c1d98ecb0ff9096e27f87c083b70de449c81db0a5619f447d80ab12de194c33687d30f6e096c2b0832d040e0e2463281890262444c313831b20260e048cd852884b7076c055837912de194c33687d30e6a24e412d83ef201a04c4197839306c623ea12dc54311f5076e1bc825b121a24e4457896b03b63652486cfcd11f5096e1bc80ab11f6096c1b185a091f70de44ba4393a4ae23b21bcc655015619b43e9873506f20e4c4ae831d222604c447d91a111a247e44e0864b201a20d247dc39313c50de61c9895d063a0de432a80ab22263c8c4688133138123d679b82ca86f30e4c32a80ab11ea19b43e987dd0e6a1d5c1bc895c91eb3f341c9898a91c33cdc5a948df8ade17dc8b743e187c226ea2ecc9d50a5e231a2ccc59909fe13f44a54599928613ec4a0456996e22dec2ec8b5e873703ec03f41bf837e15a21c9c655073602ac33687dd0eae1f446be8a3a867304ec1c38d3511c216620a1c39302860ce2446c53d076e11ec8a987ed893a3c0a2ead23d08a50e6e1cd88df0156195433687d30e6a24f445891f913010e6e4c488df015623d432a866d0fa61e6c4468131201a307c25a8985127a25f44c3839b09fa430460485d50fda454a446c6550cda1f4c39a888c91eb1954055866d0fa61cd406f813111192386192828f070208ec11e48df9f9a262245fc02102ad226e45f852f13892236842893c90d3239c92e889a905736bc01547df849224fa0d1c26d03450f6e20d83db09c102a61c580a884b309643ef4813820239fa27ac65909e91f3e1c3882a8e3b0f5438e40c78cb2031a3ccc11b24690d2616883488ddf01a471d46ed890e39f2321c06b1f79182604a89ea89cb00bc27245c181fa3c2a008c1cf002116c692f89aa8b5b456c4cb449f939e03444ee440d811a10321f7c8af0a5e25ca1cdc8b10a5e261a196c96b24ba22ba12dc3050ca619544b7413982ea04e453841dba28625aa09cc177023a05d2055c139015616e420841a385a2216a09cc1390346034c06b825a8347076c07381390b7247d40d1839b20520cb430a849f07dd068e0d181da8a53063c29485250c7e32d2294c18f0a4d0abe44882af0475076e2dc8ce914c604e406d85b90a5222440ed45299c1204e4327909b0cde1f446be85f513921a347a485490722151c4ea802b031e373c29445618ac225aa097c327025d04e609c8fcd137a04e22d0c9150be625e22cfc05f0071153e7ff88d0873f0e141cf453f924617cc4e04139827202ac2dc841114c6145652089ba827304e428a8a63126114562f98a6313c504e628a853f0caa02ac2dc813914c6104484d453f810e245228ac0ab0c8616e43e38ddb14c6104428a853f220a255229fc8e1063a37a4450813311fd145629f851488230fcc84e9015082114fe04388ed24ae24e433f88ae8a2b021c4b540ab84b2298c05589a4846b24742f989ae815702ac11a8a7f06c7192c29d8fec846b02ac11a8543137a08d6531851512621eec04389750af614fc4aa86550b82088c1538139044619541b1866f0fba1d5c3e8873f1afa08d40cf8c07131114fe04389750caa19bc3ee87572326262228ac1a701550e8e399873f1ba102ae53280aa837f13f427f89b48157021c32785b9015606fc4b387cf12fa19bc3ee87570c1106fe05587cf0af616842e085ac8157021c0558967123a23dc4a38a13044502ae28a857b010e193c2dc83a30cde1f446be85c10a9e26f410380ab127a288c7c940ab937a14fc1c4836302623ed40df818501b616e48f680ab10e5153e33787d30a9e2534488859e8a9f19bc3ee87570fa21cfc6be87d30e6a088c1b1823523f2270449189810be639cc0cf8c06846b0c7446088a5102622c411a86e9180e3e4c8c98dd1093203f42a790ce8b5b16c42d643a392de24e44b589630f861f043e888af1afa0e8c4ba45158b82193c46c85a111fe238c48689030be60c7484488690a2a04c4450852d040a319448246098dd217d489e91928b633fcc3e88d7d1f261ba424c83950fba1d5c39f87d30e6a238c41691392002458460383af039644d22d0c08711da17044b3459fa4ba22aa2b0c52d12e51156490852d12591146056847e8407080c0e244138e561482208cdcb08a10fbe7bc8da487db449c45c43a38c9e185430e85f505ee1a2c80b8e928737036c2dc86150c3a07940a490b4810f298c043434da0ce416c1614087810e0cb648385bd13c1096688a879911ed021e04385b9065a0e8c12c432d8cce021c1b085b923ea062c1c28de484b33a1c06d85b910ee18720edd1e701d5054e0699164818b192c2618640810f0d3406d8153010e07bc062913a810f0d34043913b0c0600ac84e4153869a021c06d85b91c120e6c0a9832d0dde11448f983ef04b216840ed439b869a021c70486090c16036c2dc80eb01120fcc22c432d88220d7493c863f073623d2191c3f308a1096e06d85b9112218720feca750071076e325886113a503163048322810f021c12d80c503fa036c0f785b903b6) (ReplayFast.packedGroup 6 0x1c2c03a8c7f19de2d4c01e8ce714a603b42ad86ab0d6e028a006cb53007a01a4673808d19ee122c52980ed0d8e12ac150877b19ca1c2c03a8c7f06ee33ba000c08d19ee33ec2458a5301aa2d443ac801100d200040068b530216339c5aa8cf50d8e117c14e82a5054217446568fdf19c92d560348b53011236c25a8ca5319ee03b46fe4a5399ee035c2108cf9086a10a46788f4319e5206661187218a4633d22aec19d1c523ec2291c195033231fc08f88188a2b3ecc63f4455a596011c14e82a1195a0f861fb8ce4861b156c5a940a381460a841bb8ce4855b1dec5cb41c194a61a1a054c2ff046e19f43e987dd0e421cd45a882ac80e714541f08073053a2d5a039c3e10a2a0624295851508aa01cc1c681c10152148c2ae830d051642622aec155211d148e03985150a56363c291407396aa11545ad898913ca157428a83e1071e062403981c1072207cc2d1455d8a2a27941f0855d03b52d6e4f283e10156157428a44558a2a2d5c22a4b59810e43fa5abc55d13792d5632485150a562d546c885151bde11525aac3890a292d4619787571bba37b45a7c1cd10012a3627c8c628e573f3c866872a9473052451c446f832211ba489c2cf14a1229e6848d2504da2e6a179c59705e6416a03bc0770411140e27585028a3b00fc41f4503884a14743b587950a0521de37d86e5023205f41cec5070aad0c5e453891280f744bc80f829700f6179c1ce8619062e1db40a2439d88ce01ee1ce824d070a407c14c831f24de2a341ce887706c201ea43bc385203e0c7c14b8c0d225e0e742f4860506aa063c43b83c31106221a1aac39d06c20d52554c23f15522d36487925912692d2e4438da51b852cfe2a4899e866f196c19b8c311bed2cee17f823710b92cde1248e7122092cbe4b3907f12f9232646491db088610a45a448cd821236621f6c3ed11992cb646183828b3737542cd8440904b0b441338824869308641a4826725192cae479893d046e245a594c0ab06a52c9643d861896432c3c7868b68963316548214b0f890e3722574ce3f0eca13cc24a8cab15e526de021807f23ba03dc648407780ee2ba45878267136e13bc5964b0f969213bc5954ae98ffe09cc1368c4880ef2ba42778c4b00ee2cba576c2570c3123ee01088fa95d326dc65e4ae38cca19da566c41b1a751c7638e84529593021c6c14abd8bce18422d9c5c90b652a3683391c906f5255e7798956951724a42f989ce88c3126c2304a858c8a191c4a64a7f83ca18523f2c6a10ba90d561aa86670fc9229e4928133114d29f606b84670d8129d618f8fe294db43342704a65814e120a4d9c9ad03ca0a5c4d985e892af38cc36049498a7a1752307c60f0bd50cce79b8333011520c614792728b5f02642d740af906202cc1c790d9015e3a82418c1491b251dd602b83fa8a8b0fec3e09174815f1514057911c8abb15141c491310ab91826430880c8b5b2cd42f5829900711576236853888a3157473292b2875300dc6df41879062061a10ec38705262cc410e84c5012a02c446185ad0d1a182215fc1330ee90a0e0ed853d05050ae63018c730c3205241588d8685070e1c1498fed129218cc1d4418da12214f423684511ba611fc02e80ad057e0ae430c82d7050606340f24831853216b2228c53708da379c318862f0a423f3c6b181e908a207923e7c7591bf90ece1f983b2817b11b405e87cf0c7620c2451c92d0a5e228a4a5c5f5234d031e6be873f018d1c16124895a8b0f42442c3457784da1c12190c575064113162bb894a867b131419e44b98a5a12e23ccc64712ad080e03587988387070c1014a5b819e29f2288c52f0a211fce02c87f294a303fc75946ed879a1bb2382c4890e091eb60b287ac8c13041c3044a4189fe188251dca0b15b209cc5524a2386c20e74094414586c2051250eccb50abd284e0b484e8876740441d94015840a005247ccffb1b591d2611585ea8a4b025c04d85248dbf3bcc594441391f2104a363c0f50e910dd63ff89b716910d5680f912f20ce1f6c1aa432186420dd2335c6df0abd188609986210d8e19aa3c5c1330f1647e24f9c53b021620ec045813d09d127ae6668b7504e634620f5c0f503d5277634282ca8403080410781e482ef05dc0b981df02ad0e7e14a839e93b337848d949d7a3b23a4224bc1d9092d274e0b5856c938b403c85d85ec936f1ffc5aa826716c926ce23380ea8c37172430d48fd91fa242248fc91f0771053e020814e935f46fc05a49ad83ca17aa4d5c09b019e1b024cbc997258511be01c846f0505194632986511399265e31d91e88bab175423d498b87e648b21d4c37b075225961bd81e7070122f627c88bc929f46b4669468d81d244221ebc65b0d1a0f5c3fb494b88d617ba4a1c49d0bd924868af85228ad315a484a444798be34ac19a8cf688830b943bb443f924210fc223843b08822e1a490c43f124210f421a8b9e92432e2c2218d5891f700d41fd443f91f610fc21b8439174910fe5cd843f1ad11fa6301926f0fd231ca38dc71b12412506012841a924731cc2e749219a76443c5ba490d8bd617b404d87fa91f7356c6ab84451711219673b9035078508261048865169a09b4660420999d6082465948c9969a33742168cd88f8301841fd4771999210b466545698ee209b42b447719a1e1dc468e43c186163abc03e41398272))) (q (q (ReplayFast.packedGroup 6 0x152c5a98e53243233cc25080bf19de0eb467392b71f360dfa2c0ccf7043e03fc21086908aff072c67b8195115a1bec35b903117ce06c443b8c7e8a9733dc07f821f08423d048ee4517a3ba1acc3c2848b1b91140e365857c87ef03fc57486f904b90fa69508b78874700f47be42f9863a0e8c842421f99f206843e6821f19e2000417c8cf70f4e0c8e2ab850716a64774354875916d233d424e8e9d235a157a17cc2f919f50c6e3d38b5285f319a467c821f19e2000417c85031bc633cc20d841d0cee009407386650116334a17cc16502b22d4c62b843d09da267a10fc00100c2087c6798cf9063633ec27582f88637068467c87cd043e33cc67b8429133e03642778c5702b22b8c4a742f9933e10c417c421f80c23b440d0c131099e33dc67c821f063633cc1918c5707c20fa45a980fb07ee0f4409d8175128a22cc0f9850b0a021e443ca8e3f0d5e10542ad92530de60682285c4ed1ea233ea1fbc3e916a633dc10f831b19e633c4186d1dd0d661e14587830c87d3087c00087a687c3000421a844319e22d4c030808a864733e467b832308860f2e0ad8b528647087c18d8cf3079604ec6d8832287973d4c8088dc0864733d467d851713421f6c913431b99f233dc214821f00022ac44cf84eb09de33ec62b813d026e04ec0f68f6710be155c29a84c3063e0c6c4d3855f093a129467f85f7135202f4360421f99f233dc10f83f319e20f2c679845301b20c8a1e5c44d16a647743598785161e33d491e859519fe12346e4432387e633c410f842119f233dc26783cb19e611345a991dd06461aba1e5c3f319e2108467c8cf7099e4a72191c7950a01087e19183f320220f2c2a087450c6e087c23d43cba47a42721a8c48b107d0c366d88cf485f3022c5a9414f829e1aaa176c165191901d624480f500e90ab6246848b19fe246c67d414f8eba0f2a03ad17f0141018e3d187810961011e8bf9030800709ac679400199ee011c679848900c62f9c67c807516a60414646810719ce000452980d7029e21e4001824119de3bcc52b80be848301a42e082ac829f33dc0238cf3091233e403a8b530d661e145cb4047808e33c403a8b5300c62f9c0838ce70002294c06b83d11eb2105c2bd844919fa2d142c786b10f661712023c07516a6018c5f3810519ee041c673800114a60f8c02389b70d661e144098b0f19fe33d41ec8db11eb2165422c406380c633c406780d7000203540a78c8d1132339c03a8b5319f2294c67b855b25961aa4359829d054a0a843ac8785195a33947928fdf19fe17442f391d119e9018e06780d7000203540a78c8d1132339c03a8b5314a64b2c14e82a5054232b467280631d2d053e03a8b53007a000452988790d561acc35b878514a633dc07680d308f202842558c23090e1c8203ac00114a633dc07680d3020604245f38c8d00ea33c40a78195033a06646118c7f0a4608f4110ccf50a0e121c3e78b68829f040c5f38cf700ea33c452980ed20623d3c35f407580ea0d44679407599ee12240848c8d02062f9c67c800114a609ac3bf877d1ca61dcc35b8479184601d4004840901b313bc051c15b18ad01d60818be70212323417680ed01a611e4050857f1031011e0818b5319e6294c076804300fe1acc3c28cf70912294c051400d9dfa33d2000ccf719f6122c529800119e601d45f38047191a04240868b5319ce00f406c8cf5001a1b1c17c909e81b304245a9803d021a339c06c8cf70916294c07684ab213e1df45b186b70f960a7415083e0814b056462b4047811a01bc67b8a5314a2036467b848b0a962d4c0858ce705a60b3c6778ce50e161df43b986b7008e33d41e782410b01011e07680d50bce011c6568fdf053a0ddc5a880a481b333fc06c8ce702162d4c0868c8d14a633dc6d6877f1cba156a06cc08d00de33dc52982d5102629443bf8c8d1cba04241864075800233cc67d807519ea0f3c0818b5319ee33ec529814f01b233c20a7c043161e1dfc3af83e881b333d40498105191a041c673806f19ee294c06c891319c9036602e8107020633dc06c8e9916a62d8c0a78cac80eb01d406cc6b30f0a036203accf70916294c0768075096103665298cf70916028a03ac105191a040c5a98cf714a603b4008810719ce0b3c67282d519fe040c5a980d919ed000667b8cfb091600042858cf504422f9c081810716a6339c16a82cf00ea33fc672877f1cba0366056847507ee33c45b180d8844333ec67b848b14a6088435c86bf1cba1e1403a8ce702160c32110ccfb0002142c67a83d9019e152c5a9810b0212339c64682d5059e33fc67285e71b96011c23c8537195a308c93882210b3d152e67b848b14a603b47c1854a96a3066463f454b94a6156a285ccf70916294c385877f0efa39743af87730a16339c083810b061a2f9a285ca5319ee0b4c16a82cf19de33fc6728b5117ce142c67881270a960d445a9450b96d2142c2c0c37718fd152e2c0854a96a3294c0818b5316a2163c67e4b5199fe294c0938cf100860f341f4470b94a633dc051c0ed0955000667b8cfb091600045f38103020e0414673807516a6323467b8a5301da0046034877f0ef63974008800300fd01d6529917d19ed000667b8cfb0916294c076808d0002315c03581d91c6100060468cf719f6122c07680d701aa033c0008c8d02123be45a9806916a2) (ReplayFast.packedGroup 6 0x504024800301b2048c5a98053203204fa091c07902e903660028cf10092000c0008ab101b233ec0f1856319ee05945a9808500c62f9c246816d19fe0b0400e81b714da1fca06cc0d918fe33e427687070dc236e43cb86af0a02133c19180490ab604468548be681b3001467880d919f604440b28b530a2e33da088c0d90ad6000a06cc09700d60044679800519e2012400084a103d23ecc11e80eb19ea141c166809301b232340e58cf7090e03fc8b840d9800a33c40b28cf716422d4a051c04310f100460028cf119f2012400184250022133c29d84e10246028c62b84ef248e1e443b28e3f15d2485420a8cfb0a2a33d2051c011000a133c6788cf9084a0564646815b16a6010c07b814f00fd004602480a317ce03640088c5681b30124001853d19f20014678842507fa13bc4cf8cf708f6114c2818c7f02ca047c7d9856a8147000c0028b8080131674215400599ee00246798cf9091210a406c877f0ef639740518cf508ea2f9c2ad8b5302b6059462b8c8d09de072c00240d9801233cc67c84290912036493e8b5281b300246798cf902ca09ac64640a399f210a40248e531cba485427584ef01b233ec62b8b5302b2156c646814b17cd002667c83d100122d4c225815b18ae142c67b83e1133d002667b800917ce028c042ccf90886156c35987850d5e1bfc35586b701de0124255848b091a121c67d8cff19ea3ecc04d845518fe339c21582ad1919002667c8049000205b423a8cf719ea121c0888b5301f6110c0d5877f0efa39743b9925300fe021465680091cae0adc22f8b45024e15a2088c0610002112c04540a387a233e40008111023a047c62b8c7f03a2028c5f38cf70332142c0a386e10f0a06ac41d8b52835733dc67c80fb088602920ccc421089611245a98cfd01f602943bf8e5d010a0fa47b840a3823a315c08f8c7f03a2023c035802d07a233e40008ab103561084225844916a633f467b80ef0ab6028c35481991c7e32343838cfb03c612842d280eb19fe0b347bb41ab823a315c08f8c7f03a2044467c850b028e391c6dc86fd0d5e10ac646816516a6156c2218cf6809301245f38003037a2ac46c3417d94c22d4a052c475001901260018309009206540d58c7f014a05f45a980ef1ef505f6371903c814700f4222804680930bb467b8003009233c40be8cf9032a07cc2b581a119e610a424480a30396097427780050df106862258f5282fb03c41038c8c8093012407780f105da2d4a024ccf902fa315c02483cb18fe10f42ad86af0dfe10ac0ac8c8c809305f462b8195034233cc2128049008e0f2a0d0c1ab191a025c0be8c570092065400080a10d761bfc0fc81cf039a33ec67784a1074e408a0bec049032a06c427784ed19e633ec0be81ab034105f62508049032a31fc0e8811901421ad435d86e30dfe05f412e85071e0632320d8c049032a3e540ca8db90dfe105412e8c7f035632320d0cc8d1ebe0972023c55b01de3a32008c11d2151000e0088cfb008e33c467b821f0002000c0ac8c5703421234244848719fe33cc67a84490896026c0aa8cfd055a2d1433d8607015624220d0c01119f6000c67c81a109de33cc2508e9c8343000c0238cf100c206840e48cf30362074463f81ab21f507260088cfb03c6011c678806119ee087c00083d10892112c2508cfd16a6036c07d80eb059a340463f811f035643d41cf8038836333e467b821f084236f400286a903620e6c5a941b182ca000e0238cf119f233dc10f8421191a000c225815b19e6315c2778489039600143bd826a800b1d9471f8409002e051a001ccf7191a03fc0088cfb008e33c467c821f08422d4c001814b17ce156c00281750d6607b43c285230019052e07f8001012a05b423a8cf50126121c255877f0efa39743b9887924a60024656845f1cae0adc84a8ce710f60904677400396a633dc646821f084206540028be7000605d2002c0ff0745000e0ca8b53002233ec67c8cf7043e10840d88c7f039222b437e86fb0e023974372878510f200140be85071b82000a008ccf7043e00440ca814b18ae056c5a981e703ba32320f3c14b0149077621088f92421052e008819519ee122c67c821f0842076427681e716a6052c71f81dd028e3234002824683cf00440ca8cf7008e33c410f8421089633cc1fb82ec802333dc2458cf9043e0044646815918ae0774191814b8842052a0eec4ed03b238fc3cf87070aa231fc28381dc829703ec2458dfc802333dc0238cf1043e004462b81f3084205d42258cf315d23582008ccf7043e10840ad8b531b5a073c07f877f0f02004472e86ff0ab6021492981fb17ce0bf46568e5719cd011e67c8cf7043e10841108cfb09160dfc646804718ae056c5a98063a3ba1acc3c28dc8808f073c07f848b09da018c2a88507008e31fc36b8706808f047c02381930956079c3bf864319de391c1cb814a808f06540d8804717cd018e07f806286ff33dc1108cfb091633e40ac8c5709da0dfc0ec8c7f03ba141c2a881650f422d4c72e91dc86ff088467d8cf919ee056462b87071b721abc8ee832382ca2d4a110c221191a05941918cf684430f8c10f822118ae07b40ad84530942157a110ccf701fe087c210857f06fe31fc08f81e91f6608840c9437f99ee03fc10f842106fe1dfc259437f8afe160467b8cf908562f9c0bc80ff21ce)) (q (ReplayFast.packedGroup 6 0x11e0888be719f233dc07f8cfb0006308c05c80b719e6011c678807510cd011e67c8cf7000233ec0888be7012a21ec67f80b901fe02dc679800519ea0f3c0238cfd089e016a023c047204d016e088805a808f394c02340b78002025443d8cff03de001467a84a1016e03ac44982cd05ce339467388130f061bb43d28cf10c020f442258f64817333e42108435085233c47a98cf2816f00140008b9903de224c84a4085972a1704394405b9e6e2f9a00cca790aad005e28384708027108c2448af309e61b843b78f6a800b004c5f380b7000a065405c801718fe006467d81d50006308c08a8cf91e661b3471f921d18ae33dc122805a800b03240098be70172006467d801718fe33e40018c2308ea498467b8cf1086a134404285010a0a13b4334800518ae0fb40af8197191902160018c23022a1e4c3c886cf1c7e3ccc90e8197010903260098be7003233ec67c8003184633cc275847519ee33c42be928710cd02e600c80cb19f5021662b805b82be323200cc01317ce33e40018c2300b6006426880b680b7004c5f380031846013405b40198006308c00b8c7f00262f9c02d8c8d010a1b9c72e86d1003202de23a8cf0803300040aa80190006308c00b8c7f022a004c5f38cf91e66065405b8b5323ba33da05bc09b00a21a84145846911863712042c0190a0e000c611801718fe045467c81810192074462b815f19ee20fc5a94019802e31fc0098be719f2000c611800108ea33c402684d100b632340aa80191b9633cc67b88670eb61d8c3b286b32432477462b815f16a5016e08a819722023c4a00cc5d10006308c67c801317ce11d467884d1009a005c63f8115059a0a5c6728019026a1b3438a80b7050e085c10d829d1bf232b200cc0031846005c0098be7032a0a5c6728cf908ea33c4268809b08ee498423580190c7a230c8ec80510162016c6738cad16c60a7c46b401981ca3ff44ab401780262f9c04d8001002e33ec24e81e901d600640ca8fb30066008401a812b016a102c7f1828b070e0b9c38c401999ee33e40098be7002e33ec24e847519e210d40018c2309a201340f48001013603ac0428c5702263ccc36686d50e2a1d943b1921919e6291c1f38019016f1744166829705123392042c01719f6004c5f3920f238e004c5f3801719f6483c0d68c8d036a049424e847519e207a4000809b01d633dc67c8051010a102c14b818710f62432042c4350006308c268804d07920f641f38cf300eb1d7c023c77f04d5005e67b801317ce33e400b8047035a32340e780ff03f21c043c280751b59011e00b801317ce33e42a38003184611d4678926109a2454c45c401780262f9c67b8cf90916000c611847519e201342688435002e12ac3bf875f07d5005e67b8cf900262f9c0ca845b019611d467884350006308c02686a1091605e405c80b701fe04046468ce702be0acc72b8c5719ca32b4276821b092e130428840138006308c00980d91919004e0018c23002631fc0cd8016802702140658cfb0a3e2d4c67c804719e610c424e80ef19ee005c0ca920f1b46004c62b4047810a032c67d8b530006011c63f8017032a483c0b940478006308c0cd814d008d021608e811f0936027467c8003184633dc00b819b18fe057c62b808519f6147c6cf8da2810b03d424584ed0109047e0008a60823b33e46798cf7085233cc67c8003184633dc00b80f5033631fc0af8c5700260dac08e8cfa802713bc24480011562047467d81550ac60b3400981d70d0e0db4677411d89122ba46fe41118006308c06cc19d002d032e67c800318462d4c01f835119ed01d6214814d19e5005e67b80f50006308c0228cf900ea33c421a84d120620bac35c8017019501d667b80f50006308c02280d900ea0534000817d008f000c6118045008d01d667c8cf70006308c0228cf3085201d206cccf5090e46440504085811a000c61180010226076472291cf059a1b643b686b708f2323203ec0fd03ed018e2758cf8800b00040028a61000a0f4467b800318462d4c01f80fb00c6105c242807d19fa11147c2407d99ee00141e880631b6233d420b84a119f644b467f848516a603ec0018c23007e16a43448da119de1dfc3be8e5d0d6e01f45b1808517ce01741fd40858006308c0f58479053a3e64646406399ee2d4c07d8003184600fc0008421089201fc67e86a90d5e1acc06d8e3f0dfe1e1403184b1090a123479880eb0c1633fa031ccf90006308c0248cfb0ad648740ef8c568093000c61181ed03c607a462b8c8d18fe065c12e4011a3ba3aec5874005876e33c467b80110092001462b8cf119ee33e421a8003184613446d8899509da33ec2b1847a809311345318cfc800b00140af8cf119ee00465a991dd061a1acc22c8785161e33d42e4923c800b0c242b58c8d19e233e40018c2309a222ec0018c23032e31fc29e920f08f5000e0018049000a315c08e8cf70022056c5a980850221004629d81590ad9001667b811f16a603640088cf3000a33c45588063091a169467f411f81b2048c08f8c7f0006001401a8033002233cc6788cf9156205946468cf70ad603fc0a3844d19fa16947ac8cff0af62b0473f8cad0efe013c723875f0f620fac20a84fb0b85051e0088cf3000605942b584a11ec5048e0028cf119f210d467b40d9800a33c467c800101b2108421e831a81b3) (q (ReplayFast.packedGroup 6 0x20e29b89aa80ff2d3454c405d8a6e11fc02380490132019c36081070c32187403f859700ba14848668a5a80bb14dc23f847b00ba0124023809900ce1b0408386190c3a01fc2cb872b0322171c2c985c90af6049c08280ed07c61a842a38f1901461a1c04d8391014a2ccc5a680830dd604fa041c083160a2b5c5638a8f149a2adc3e2819f0bae1a9a041c0ad15a22b5455f8aaf13fa123c134842d0106441a056c0ad155a2acc4fc829f085a2352056c26704320b4412887090e5a0c2c8a78a8713f62b0c56281f50d3d029655189f7152e2a7c2bb8a9281471a0c1b8889e81371a1c319837a813314dc236899705ae089c2f785ed08de063c31d81e50a42029c5a5407f88fe46fc36040678312016c8cc4063867a07f202dc6830c660e02024c067070a0dbc341804908da018c015805b008e119404c807f01360b8c44c8e2d2032157a04dc46d08ca29cc30c87eb1de101fe033838507120124236806300b6011c234846500fe03940698e2d0536008c05a90f3004614dc1fd848280ff019c341804908da018c0158a7300b6011c232807f05c642b203fc0990536417c89585370c3222642b6855e80cf1bac29b804908da011c03186870c6616ec14a802b196a272c232837d11263cec2a3805b08d2019c03f8213076d0256298862080ff18cc2dd8023006604fc1be8391202601d424186a1135e17245ac8b4d147a2a7455189f7087222da03ac3fb0b9227642b640678c662872031c51f0055016e024846d013200ac52e8047009211b429b8469005629cc2a3805b045a008c59e846508b6185467485f500c6248405f8cb503da10cc341927920be076c32686630d5a1d140398a8522c5018e117822d008e2cf4140855f008e151c65a81ef03da0e1493c914503b6193433186ad0d161fd44f387b70bb9016e14d915121f901264438537008e012440f86c1009214dc34383731f9e130c26584c90c6e0dbc04c80d7020e029c30e86190072093c14c90ec80930124443405393de060c50540498c6214e47e78191008e14dc32480990d8211ec06a80d7020e029c30e804924de0a6402980388093187430c864b053600dc87683fa808f14dc1c38049008e14a4343814900b60b2c16180ad003a186202dc0470a6e0e1c343804900b60adc443405b829218cc1c39087058e1d2c0568b2480a7136c2e7404d869e0f7a023c049070e14dc28f8465009a1a1c1c38633029232d48638381112602b4023404d809211a4232851f01360e1c0198021064e16c465a8381112622440568dcd0595012629b8525017a00ac29b838722621482023c387058e0b2c241828f13e100fe0e387e8802315244c3400d8cf61734045802100a629c40b8400b81561c32002c4491c1d000e06a82e9254500060058b53000210840018c23007e33dc07d807f0d661e14002800c800333dc0028cf5000233c4005801116a500060018c2300162d4c01f800107a2105c67b8485107e33e2005c001023e33e467b8001000a33d40018c2319e201341e6843509a20f9c3ad87610eb21e548e885d10016113467e80ab0a09002e00287788003000c6798cf900022d4c2188c23007e00140238cf48003002c646815f19e6315c00084ef19f1000662b800519ea33cc00080492429014625291c48093018c67b40018006308c089800519ea0f3c24780010ece1dac3b98db908be2bcc20a928119f631fc677809710f60ddc84a4047891e4a9467b400b82222f9c024800b00d22382005c00b19ee03fc0028cf50922073c0498f0502222f9c0288cf10092002c67b80ff000a33d424881cf00b6011c2b98cff05aa0b6c6738ce5163e0654410404799ee33cc0238063885233e2023c00519ea0f3c7298cf7008e019a02dccf701fe001467a877f1b410146024811117ce33dc0028cf500222382024c00b19ee03fc0028cf50922000c6118421009233c402683cd09561dfc3af920919f101260248cf302222f9c0cc8cf6809310840028cf5079e002c67b80ff092212ac3bf80471ca6019a023c0630017001467a800b090e33da005ccfb014a016c67f804719de073467d800519ea024c0018c230002002c5a9803f01ee21e403a86af05b21bfc024801c8017016c67f804719de33ec0f980030002028c005805105b200740f68170801733e467d8003184601ac005806f18ae33cc0d08cf109a20322028ccfb00b633fc252804719de07340028cf50126000c61180010d921cbc0888be7012a014405b8195032e02d463f829d03d203ac1748f0919cd02de0e6800519ea024c3d486f9115a33da02dc05b02222f9a03ac06900e9016e67d805b014b02e467b405b808e33bc17081cd000a33d404980031846016c5a98069007e03dc03ace3910f1016e02d8cf1008e33bc1708cfb034233cc0378cf7000a33d404980ff24c61e14052405b808e33bc17081cd19f2001467a80930006308c268805b16a601d4035800b18ae32bc5f380b70193001467a83cd0006308c02683e70eb61d843ac86d308ba04d42838195032e1f6c63f4075800a33d40498cf9008e33bc0e682e100b62d4c0018c2300ea02dc5f380f125161b0a05bc4211e6d01d667c804719de01d4051c0ff19ed01d60028cf50126073417083cd0006308c268804d0ed21d7c1f3405b80d210f407b8e390145011e67c8003184633dc023851d16a5) (ReplayFast.packedGroup 6 0x2c4e7811101ea002c29d864b0be63fb44944115841e4062005c0a5001613f408880f50a76192c1d98fed046903d608c81db0222045427d80ab037e27042c389bf0ade17dc07a41198fc2044208ac1110fc2076c08889cf00b61f440df91531afa161c2a3922f1399044684d80ef022240541f9833d0a8242743758411131611c42e485d51f364492088c0df01dd02960528fcd00760444460852f138d044601d80a509fa0de41d9809881eb194c02d87fd0fb213ac7ed40a5814a1764077901500e5029603980a502764032077c7bb0131029607780a5113613f42fd80ab0ffa232c03985f701e9029603980ab01de232c44d864f09fa19b44ce87d90fa21ebc6be80a501eb10442e4832c81df45b403940d98822262c2e487e48197461449640c98e2235ba05ec31d1fee0e5486f8267066d00b6019802d150223ea05cc31d1d56421205bc0870cd901f60e6807c816b14f453e40ada58626b2053c5751495003e306800e814b195c2b040a38a4a104a050c5310f15026e330814280e3010403888248133026404d897d070a029204cc0a11362193c04c873d0fba39b43378a630f9902664a380a312ce026451b40a3813625f4051809900f608d4056409b814602844cc8099123a029c4b3831f0076026c4d180b51362193c043805b060a1ff43e984b90be61cd43c3879b07123e5c4a38ba709260cbc3148239217902d60538d7b12cd026e01d809a814f028c04c8863134a029c2a380b7016a08d405c91ed0c5e07fc10589b2814702844cc852d014502de1ca8099123a02841a18d9711ed02d64d280a123da251c5d381f30bc1029e04c891d22ce23da050c0a112ce029c4be864b134a178c6c340a1814235ec4d840a1934a021c01d89a30a8239b43e88d7d0fa61e6c327864b1c0a465c45a852f014205e44cf914d0a9217d43478d710c320e4422d8e6b1fa22c7c23f40ad80f637ec59489b08133026405689b0813302d44be8387016e02ac736809912f626646c58633017a151c10689a4817b1f446be8e0309720e4490089a2813302d44be80b7015639b43e98735128e02644b39085034e2e9a05cd197134902de0f886690b9e47d205ac099015a26c44d283ab0505026604c80ad870e029633c89a4813326c404c8391219205e4056867d014902b6043838706a614ac01d86eb0d0e28e41bc40a7a0362692052c0870c9e19b43e9879b0141028e01d89a2814300ec4d19179133d026e59f89a28133021c5ac8547144625f44d28a250b45020e0398a41137501de124812905e2000203ac3a714e9019e1c88a7480bb1dc45a3405b810e39b202cc03b105501361ee90111c1501267698618808f158c8a9403b808e08fc024809900ba11a4015840b14e6016c01d8059063e39ac1a783a5009a190434b85910c29016602d802b14e6016430b861d0882169c30a40598b362bb201dc0470092026401d853700ba00ac234840b00b6188c02c81db169a2cac033809b14e6151c232808300ea17342e3855f146201dc60f856d014204348d940a18ada2a040b386770c6a139203bd07f0b42495c43488e511d2239c477878f151901d601588730816016c3118c8319d20e0c5968d23095a36c202cc0490132017401584690816011c2a38e6b07222d646bd8b4c8077026c024809900ba00ac232804700ce020c01d833f00ed00ee04d853700b2011c024809900ce020c01d805d005611a42058e6b074a120c23283a700b6188c050898b095a01d42af40a180920264023805d08ca11a4015840b14e6016c04d803b1cd635ec18f85cf0fd618647cc8077876e157a01dc059013614dc024809900ba00ac234840b00b6188c3438465008e019c0418507090602947838383165a0c9c01d83f500c2015c03b833f10e61d3c07680a3015a028460e8c17014e2c8a056cc7b18ea2ce4053c44504e22272050c11502fe1b7435d80a117ba2f5458d82710d89028e6108c8b18fa2f9428d8eff08f101de0ed80a700ee0da44698c7717be066c60c4077824e184c2e38611142a055c464899f00ee028a053c15702dd029630c85370092026402e802b08d2102c02d8623008e0294641903a814b14dc02c84830136012404c805d005611a4205805b0c46011c033808307062cb419383f500c2185429b84830c323eac2a38157014a0da40b785c703e64afc4648b2e814b09dc63b8ccb198a32dc6688c4d168e046407d848d0aa5016604d80490132017401584690816016c02380a500b2029c30c8107117e42ca053c53700b6188c78391cd0705029602e8049013200ac234840b00b61194023806701060c7c73583a7237e029c08383210cce1cc430e858d0c31016602380490132019c350805d013614dc01584690816016c311808300b2041c75188730c2604bc0b786a108ea151c0f9817706d237c46d883dd165d028e47285e311e1016602380490132019c350805d08ea026c29b802b08d2102c02d862314e6119404186191e0e2cb4053805901d60784305816f042a252420d88c9133e01dc46e8bfc813714dc024809900ba00ac234840b00b6188c5398465008e019c04180e50aaa07bc0f681e31c5a39ac1c181db0c7218f419287770c3a186430885c706d22d3404d86a10fad026e04d8b3318ee331465b8cbb02f62f7a04dc3590e4e04843eb405d808e012404c806700ba))))) (q (q (q (ReplayFast.packedGroup 6 0x166204ec0030c5e18b432485b904b2062c8a88b3d04c9014e3408003013a03ec23980530132210c0a2842d158e0a8c551414593f60a8c4fb40fb813a4aa2029ca9f05462b0a001d2b10006014c0b281448007000c07d81510b92098a07dc00300a6060c3408e7b0292184c324864b0326462c07d418380a61a0473d8149037e014c0018149047e1a0473d844d02ca16e4324816302d2060c254906f169a0d1c54841bf8c9601fc84d8ae683270d840e8418380a60ed40b2816302d241bc0bfca6b15222c2455c8af115fa293c19a80ff05ba12240c841518622014e0b286810ada000c02982e50292172430981d32572097c8338033037d014e0a4800300a6192453b81650b72108417b823f03a60c648ea8e910216482c0a9861302a20e440bf906f165621245a6417f93ee01a45418a93154e2a8c55582df02fd0546340862d0c661a0c1ab835f06fa05440ae81c30076064a029c16508421a04317862d0c66192417391d9029208fc0e9833106ae0d2c1af856d02ba014c07b800b13c905960ef818305ce0b940ea815f8c5a18cc766409382be11340b28a5f15c22b9c277809283bf08441de81d1a0de2b9a0c1c1491bc1000e00181e70306074434081e083a3060c001864914ee07440a491d51efe3b648ab869513d107460a481d0830707bc0fa808703be060c53b8a7e83eb2634325864f213619bc3e9873512aa25d44839105029224c20f7c00303cf042c22b41df86c22baa001c00303be1a040c5923d1e6211ea001c1830d02000c0f0ce7b0c922792001c003020e07841ec805883c31a0423f4003959629dc317862d01d6000c67441df81ce035c53f4183801602ac58940f795222ae45788aa501ee0b740c1407f8c9208fc03f41dd8d020cca0eac14903a729dc3248369047e2a645958393232a0e5456e41d18c922aa20c1c21904d23e447d040fb847e2c245738aa51572282c58a80fb091a0ed41c9826900820b7c0c1839915e1072621c8af8837f18cc341901f137a25940df40c7872a0c7425b832b0e661cec39a80c70f121d4426a83b10a62026e1ca87410ea21fd46e8809b075e3e4c6b682df01fa15340c741bf80763dca0decf0322a506de09d81c2836b04cc4ba890720d62782041c9550106231a0d8c8af14aa25ba0bac4ff01290326089817481830bfc06480c0835b220c241419b8336236a0d5c315251106961779125157905de6b68f9309320e5418e87570e7a1a941d783b12272374407e81cf02ed068688290211bd9061e1c4818683371f7c49b40cd839a0b4c03e86ff019906662188098810b016c80487d2807f00fc042401b807e006a0c8c03f0509063e01f8e2a831300fc2074029807e00a20c1c03f0ddd060601f917682ff00fc528417d807e080a0bdc03f1c5d05e601f82fa82ef00fc4284175807e15620b9c03f1abd05be01f8f0482db00fc34e4159807e39220aac03f1c89053e01f8e30819b00fc066414d807e1da20a5c03f1c2d02fe25280be819f033c41d414798e609620a1c3f910c104d62a4896c825f04cc2d540e1826616d205bc0b705460a9455f40b7952a0a8454b409393362912048c9e1120e09244ba408fa0ce1d24130408d8806101c4cf403f811a023c3e9805b0122206c04787f50ea200fc7c98547212e07cc2b588270123023404787d30bf2222c04881c7028d0246447808d015602443dc87d501c10246046803f0756076c048861f016e1f4c047c79b011e024c01d887f0a2621d2048c08d007e0eac0ed80930122177c2f98839025e1f4c02d412f811e024c3cd8387007604ba01fc143011a04d473685b9015600fc44585bd1059051e046864f00b6023433685f90b7202ac3f4888a828704d402d808c826b215c01d87d30f360e140478093025f21fc7ec86eb10d503860058670811b02340978856811b02340a38838811b20b404682371081023617f81350286023c046809105561c9437a814d03e6052c0e980e1109e4064425414d8e461d546f6414b85fe023404882ab0e461d5409a80c1107904d66bd8134828704d40a1814b1af620220a5c143100e04bc4058147100a200c070c31d011a024417f823701c1051e4428135070e19e209cc2931ffa3f8c28c8391211a17b209ac889026a00ec440413582862054047808d0a5e04e43ce86f7034a07cc80c813510d9050e6f988948273023c049851310f904be3f0812e826b074c422412f801a2222096c4010d7904ae50c82c282533a7c16541258072230c8f5412389ce090a090cd131a520eb464c411f84d2335208ec831137904665228686822313a402b8a1681d303a47a8400d86ce0032074c4a11eb2172c3f340778c56383c21f400d823a047c8bd8dfb001a25d44838077047e0034393867b0b9a02640068119023e04442dc8dfb12ea0c7412480e904fa10f466341198cf604642e6809922f6383c38d4119870a046208fc00d22f6278208ec955001b37ec1088bd9129e15b46fd800c82333eac46683c6822319dc09886371e9a046408840e9a2f619ec6fd8249000235cc1788c6f04c609846ea80d501ca03a40118033006e0f1478083bf13d636642af841f02ae402c6c4870e801b14cc096906d0dbe003208cc7e112aa04cc6fd88c7071a08148b98139078e042c00641118fc226ea07ac939026622ba052c87b0785002e05280ab06a6) (ReplayFast.packedGroup 6 0x4c40e28f37084200f40988195006a000c020805115b22a445888b090202073c2458f8103f100f600e804f007a00d432585f500060104024805115b22a445888b090202122c4dd89550266203c0668d8080a3192c26889ba8093013c32586492316293a020c64b009226ec020807f1491013e0b48014808300540018040809300540018af70083113c30e403d806a192c00a868101324a14588803d15ee26ec4aa805711f60fec53d8037149e028c15f403d8c964a145848437010500d63408566803b000c00e80350c3a00542278adf15ce11345708ae500062b3c34086830c92192c0498a890e8e26ec268811902b6297c47e84df09de0bf44c14035806a2bac01e8b1915c100f65728099007a108c56f403d802a1a04325805707f60f4c79b847e806b026401a8ae1085e2b9a01ac099006a2b7c21d8ae6806b00543259282803b2b94001861d0d0215b45738035003a2b8201ac015024e113456f8031886a026200ec01500062b9430e84290126026200ac01d0d0218c4018801500061864252856d003100763408631003a00c42938015000618642528f028063000c30c809d006218bc31680650b660694341845308ea0fd41638ea100a6013c46c401d802a007428f81e90006012200ec05100861a04038806500a20274018862f0c5a16cc00a80030c3212947788003013a18642fa80970b7201940298031084200542a3801d15a62acc54f82d10082216c14e8034803b000c2e8801503d2014430c801d05de129404b92a70d0218bc01e88830ada00ec228403d80ca014c04e8421002a02dc01e83cf010100f601e80411435020624780810d521d64779850708c502de0328053013a10840018ad5156a2a8451582d100820a9442d409780a200540f4809700620274210862f140a281c24783cf016e17442f481e501da3b5c50440b780ca00c404e862f0c5a16cc00a80030c32129477840719d3611fa028c015013a00c4317862d00ca16cc31986830bde01a4028837a80d3000c30c40658062027421080150a8e000c341861d0c3216e42e482f30bea36a483382c3006a27dc5518a97153e413c54a8a9900d2122416783450682296454d81d7029d00d632480648063027400a854700061a0c3248031008616e42e486190bea00d4179906713ee0b0c032c7fd169900d60188a0b00061a0434186490c9600d44fa856d00ca0f0c0dd897e80cb00d4340856d0006186405f8014806b000c30c8035002a128434081e300ca0bd40d6406582be00540f1803100061a048728e7b0cd5010e001861c806b027400184490c3900c604e80030c3a11242e492a70c3200d400a84a108421924325814506ba48f401883a90086014c04086b30f0a03dc47e8003254e0274210804300a6020435987850c321a042b681f300ca01c477e8af480e302742108003254e014c04086b30f0a1aa471a861d0b72192405b8efd156e2a8c53482d103462e4403880f9053a39e45a6406594ce2ad45a0806515dd03de04e842116123bf45834035802a128404e84210006192432581ed0c3a18640a2835d075200c401a805302ae0cc407d80bf11fa057c07b40fba53201940af409d813a03fc04c80fb0862110c57d40fb81fe0264001861d0c3228242148435140a049c50140f981f20f0200ac01501f629ac0018147254e050421080fb16122b9c588848b02ba293c2588ebb21a5051e07d8a0a828303ec07fc0030c32187458c8a0b061e026205bc00315ae27f41648ad4802b03ec00186190c3a16e407f823f05e602dc00a864913a100560a085f5000618b4319864b12a226d404a8d8111820e447f1835f002a076a05bc0030c3a186407f83a9028a08fc14e82f3016e2c2c5068adb15fe2aec168842d091209b491040b780d6076427980b6828b128c7a240b780062bec5698a05156602dc24582d104da052a07fc0fb000618642fa861d0d06192407f814500a6165c833835d0586051c5a6887109e62b4c1398a04828f2a9c2798a9e828b000c30e85b90c92192c48788ff11c602544508fcd120d03fe48180fb000628ea07dc64b0d021594324918a816f000c953810113f901fe27d899a80a7014c03f89f704da2a4a03fc2730fe1014e00189fd152e09a4557404f800602dc5108a1b053e287a021c0431406013c4fb400381f6014c00186490c96052411f807f13ee2d3448c8a0a80ff000c03f40fb800603ec04ecdb10d02027423940fb80a6000c04c80ff15f6111458081490c2608fc5818a9f01f6123402081ea81ff000c04c842d144d014e14e823f00a5010e02180411539014e001805300ff042c0ee4053853a014c07d807f0006192430985cf0b720264317862d13da28244fb8a11169a12344ff81450b6e2814172806f08523a4482c83b513ea280407f834705c205ba07dc07f0006026434080fb145a10b42398a2881f7000c32486130b9e1a040a38ae501f6041c00180990c5e18b4341864b15f616dc21382e515ea3a4482c8b1d076a09342a2803710c9051e0018099085a110c57e814580061a0407dcdb1013b21bc23d407f8006026403f8b0d14663cdc9578a0f10de072203fc0030132192404e814701562d3450d8aa31e6e463a029c29d00a6027417180030d021924325807f20b215b403987cd154a0aa48458b4c80ff01fc00180990c962a6457384ff226e)) (q (ReplayFast.packedGroup 6 0x15c4333809d096a016c3e9879b0cd2003c027805d098e024c062854101b200f404a85d9014e000c0a1914b0162460c24040a78522248c05340958a820e3c05981b680bb15c4333809d096a016c0d78073007a452c1c3850e809f15c496180d501ca0a3430740478126012a005c0ab00ca011c02780950a9e0d4c00588c1007639b43e8878d1afa14ac4528015007a17648a684f5012617d41fe80990c3208fc4558b3313e6017405480b71161025602380950132012c07b805b0a5e002c055835315161f446be87d30f36034409540958126013e02380650156002c027854f0a7e0254488404f801602ac845803b06f1011e02789e300ca013c46880ab1cda03e44e08531070e011c18f80e1093d03e6032804f01f22344055895d02ea0d8c4e040d18a9235c42e9914c809f01040274047809202ac0ed80471fc228d4758404f815639b43ec87af00ca0054068804b03b625d418988df009e2782068c0ab063e0e1c73689c9007600f42ec80d0809f172430e4015920e14f403288a1105e238c00a805b0fa61bc4024803b11b200f4297804f11fe04cc83088330351005600a87e1120d0056479801511d901d631d8c1e80e34b240f8829300ea01c426289c501fd038e2a080e2825b148401e412b8fa21e346be87d30f3645342a4812b05c2380a065c8a3007a032c70187fd05c2176c493812b897613d432e812d1ae102ee8488a81053215e405d804e825302d401d81bd0ad9049e4aa89bb118e1c9c1d0411987223f8a052c4f90131010e02180a51325010e4f281190076010c01e411980822792052c385014a2792021c90f12be141c44b8b4d1f9a234c29e81190ea21cd419781330086270a08cc935146237b208ac4dd0f81013604c853b222e406438f87ad009904061ee8453013103fe2338605094d03ee02d804a81f3024c04c40f7807600f2001c0030c1103be001812a81d7000c40640e18006420a06cc00304a902fe0019224816f000c1dd40a58006361a051c003044902760018640812f000c343409380060fcc2a090b101be04dc270813d0c6e18ec31f8097258618244c5847b0126179c14886a11d46186c2ea4093812e262c06f813d067a15041f984e1026e4044858890d01261a8438e814508b1025e04983f32162150406c409387e61504270863f067a037c808833880e34b2453a829300ea21ec4a1404b80e2012c04989888097025c049895501de3fcc3e887dd1afa1cfc0254093812e01c400e85430125025e038809303b602644b784fd0f861f4c3e8879b0f1a25d429d8097007600f41f791a90a9235c44268976812f000c7f2409380e20264032801d115e24e412d896a809743ac111804b063a195419d8757180e1ba41ca9123182205dc8c98dd109320b540e78583049603f40a6817d1811021607e814a80e301c403f8099034e1f84942808392ea231c70089ba8103000c1c58d8680ff000c802895480e3000c6c6406980d237ac42e8ff71d4e03f40e7849905aa01ac0c74069863a0e5439b40658006362a029c389063e0e9c1bd91ff052e0614075403d8006362c01e404f8a76010e0278a80807b275401e80431af6014c4a9898712e60edc48281f30341014e029892e8087010c4ef405380822752028c24905f1010e028837900060144021808512a6016c46287d30de2021c4ea853d137204cc0708fed125e0edc154885480a3275402890911501014601789d50a76013e0018fed106a0edc10080348093000c7f64043807a00744b9404180063fc201ec355001a00f43f089da807b00f44a98973118a26e418e812f14c6275201ed01b13a9007600a801d131100d62bc8033004616b200ec53d066200544588985127a44644c081db10b200748428131183e045480c900d0c76454c38f81e50fda17a200ec0151162261488c89810caa1cf43ee83b30cde13f404c4015872a007417b8015227e360a00ec3950caa1a8c00ac5b90c2a17d42dc83950caa399c86e401381fa073c0a5400380d2005400e803d02c605a40018035089a113c93d804f008229ac5848af71622044c00940358086000c00a801d0d0605a40b1868103822c4c5378959162d000e00a801d0d0600d411f8055048605a4001812902c6040c834816b057a00f4316863310f60d7c024403580a200d4029899a806b010c01a8051102e04c401e801d002a000c3418649154a2c4c226844f16122bf457b8b4d05960b0c081816b02c60bbc5488a6b0396044c0098b1110f605fc2cb834c80a7007400a868102d6208a021c5b90085014600e804f0083010400a404f803a005434089d320dd00f600a80030d06013c47a803c809f366c00a403d802a3cdc00a801d02d200f404c80350d021a0c324864b038a013c02880531506286c552819d117a266a029c0350c922d32028c003147a290c1528006809f0264324864b124a0c5c52784f9125500f600e816b002900d600e801502d600d42fa8547007a1ff2024c015011200740b180030d06192487c92b1014900f601e8035003a005400186830c92036c043808910f64a7a01ec03d006a151c2fa809910e213f44cd403d803a0054340864b007a02640b48a4f0ada4a1201ec01d009e00d400a80030d0619240b18089007a036c043887b078643e201ec94b006b007401a803d009101060b48a4e807b00f400a86810d06) (q (ReplayFast.packedGroup 6 0x241a026c12f001202240b48101120e059c7e6804d0ad6009c7a840158112002400a812f02d2040402980bc802b0224097800902d20404029841d025e053c0298da902d2040406e84a1094605fc00a817500be03ec04d8b7f17421a245ce409b81363f1207dcb87023e340a02fc38700be0ea46e68c67024a06cc04b408981f6008404440fb801205a4097400d801a03ea00ec00d0039060e006919482ff00343464003a31a000a0bbc00d165505d600691d482cb00346414161801a404a0afcdf10005056e6ef800282a319ec001414f86ca000a0a6c6750005052e33980028293199400141478cc6000a0a2c00d1321050e006885282830034479413d801a260209cc00d10b104de00688b0824f003449e40f9801a263a074c00d12c5037e006831881b719dc0014095801a245a046c00d12c1022622c845707a2000c56587e680ff32c46ea8cbe80331c1449c40098006001c2e6800300fe0024003812f1bbe30f46f186370c720064600816301f1006627784ed187230fc91e84a100321a1450e407f8006310406d80070cea375c31c91530d32247c0448cb510e50026620807f011a00340018009025e261407483650bca23a2046c547011a454c480408d988201fe001807f185a001c09783651bae27346ea896f0492309a03fc26f04f209d46138b27057a3072004c0df000f04bc03f8c41187a02540938c3903322c9c4668f371b32058c609800701a63004277808d0a8202c427182bb098e49340048c0a811b000c097807f188230f40938c3903322c9c04a81631802233460981cb1e6e001c1b28fab185a01bc04f8c2705a23d2c60e826706920234206409f80ae204404f4127812a383c001807f0b8e310204ac003187a30d404d8081164e30e479b8de3201e11f203fc07f0b7202541e8912d0c29025661c8095187901fe61a807f187904760c3811c824700344c240e992aa000c09783650006378c0748123145e003449b893b0cae454c1db854703e60d6a091c93900060e546f180e9801a03a4033893f130a029409b40e9800600346eb819b1c36019c45489850246049c6848c5901d213b468541279baa049a074c0031a1231642778d05094203a479880271a0613446134123825e05840ae8123204632446138197190104de09b80771ab904de00690431eae10746b58d670d1a12ba097c0032266000c6f18d3f026e04e40978b728273000c09b867b01fa106c06b8bd6826f34fc69c819916e63cdc001800d1a7e02546a1819916e602046988fab1a2e03cc33b802d1b32233433280d501a6035c64d83b71906098c2af81571a56350462f844705a612542768158825f026c7078d308257028c66c40d1a266000a05ec5411c1e0f6a033c9bb129a04ac09788ff001a260405e854900ce0342097c12912d504b60538374825700344dd8981025228bc4b441299af6000a006c00d0005049e88f80028247098c13080e50066055a08ac5c7000503fe052890081fb000c2e3841c81f702246d98c6a81f3185422b84a3077103de66d8ce1014e337a029cde3000500862e68002803f008c00f802100a503ae00186750cc6010a073c8c301d501c6005807081c703946fa40e18c8a12dc32c869a81b309241eb40d18a8e1592066c5491399032e0338048818b0c7432d8306817701ec5b740b781ce035c06e846081671b0401283d30db501c6038812c8163002c03884e281571ffc0cc8208805700f4015409987fe0262054c4230131029e2148098814710b404c409d8872026204dc43d013102562178098810f16fc04c408387ca0262040c425013101fe21d809880f7110c04c4077880a026201ec46d007901c629a803c80cf14cc01e406381e2157202ec3d50229016e133928e803701ac00d40538a82018a027d2c31365012e1ca875101360ec2023c8af11420924467404380ee026201dc0a3024500761c381ab00e2087200ac61909460402001c0030085003e02c86c08017130c01e400380ca003c0018081003a002c00a86692316020a00ec00b008d004607e80cc8017000c03d800a8007002c00e800f14ea0e441c3831f0526016c3ee87570fa235f4001865115922d642fa87170e320bdc1d78985002204e404b401d803a005400781b112d60e1c7028974802b002c007803b12a2005401e818d12a900562a4806716b1003e0078015007724e403f801c802b016c3e98735001e22ac0058951002a024c4a6853109a60f8c0938dd311190056007895100b61f443c6800312b6026427e91a901ed003e0018015001e00ec04385bd12ee233c4df801d0fc206d201dc00b007614f4094403b801e39b43e98735024d003e00780930cd2000c12c800b0076024c07d87d10f1a35f43e9879b0132174405d80ca801f08fc04986690006173c12c800b002a08dc01d80bb2296155c67140038006002c0e3804a80070c7c00581c70016003c2b88667013a016c3e9879b01b2000c02780c5229600f42a084c7001e15c496184b50c0649bc3f1845b0b5a050c2868a6500a61762027c003001615c4333809d096a016c3e9879b00e6180c937869308b6013c01e40038016199c0018571013a017429e85710c061a4c59a861900f613344eb88fb0905017600586670ae24b0c001809d098e180c30c81a70b5a275c071400380160ae4001404fa2961432001c00b1eda) (ReplayFast.packedGroup 6 0x3cdc0148077001232246298be301e20562014cc1b190a313c5f0811301e2072c0b640098af6161403b80a700fe002464380c918a1005e2bd8029169235cc130826300ee08ac00b80e5015a25c201cc41d045202da014cb430b0a2d22009c0290026049a014c013145e255200dc5f502bd004e2fa80130036185414e831d0b7205dc0a0832904921ce43898e6304f5006e009831d0c8e17f42ff8657007201b42c1824b007e40040218ddb0f7e44e484282390052437c27881d90236006c25f84968053004c32b85ff0bfa00e40218ddb227208e40368583049600fc800831d0c8e1efc08d9085060600a483f81d909e20552014c1cb02fa00a2021c6570bfe17f4009806d0b06092c01f9001072a0c7432387530fee0ec41d78f93039e0c0c02187c7054e0ca4399869b09e2046c0aa4043839e0c743238043210a1ccc34d84f10a120602021c19f031d00fe1ca831d0c8e1d0435287430e6a1f243fc87532272421408b8f9307620ebc11c81cf060605e40bd87a3097a12fc2a84039872a0c7438186470172374406283370e821d0c0e787350ea644e41d78303054e1ef40cf8829031d004e18e85f70bea004c01c8395234a1d0c3a991ca80730cc409c8145012a28fc7f383870526008c0bf863b0c7a18d415780ee80472cc451f8fe70526060c31e823a802705044818395063a191c2fe85ff0cae20a40098dd12002160c01c854909e21f240258799026202c40114039a0fe437c0e5808480271a943a187f90ea61a3c1d88013075d00060b18000806f05a4000403382d60002018c14b000100be0b38000804f000409b8b330466053c457831d072a014c02388cf07ae37442fb874311a21d4c1d782f7166100960008541089e284a011c13300cd00460918051139900060298000800b3f341db853d22a6078c107804f0d8202cc02c400181a204bc0118005000200cc4218026800b04bc0688011004600bc0128005072628bc0bb402f9dde41ec7068fd300aa001c01c4025999a029c0188cc91c1e331a008c0d100a600bc0978037004a042c42180a70062004201bc03d006e000201eceef00aa001c12140378c32454c2528f370b5e2774162856d04023bc2008c08b128234ba002c14901b500060178f370066014c0a880db025e03cc0a480a7004e366400288cd01aa054c0b28d3d00c2048413180110916073c00082dd028605ba013c0a70062036c0a481511a5e03f40bf8026805f014c01781508047008c021403380a603440a880db0292009468c86191632095c0978d3b0912008c03780a91a66366402b88cd000e05941218c9d1a5a17c401f402582a2034409780230216210c0458d33004a02a4566402f804604ba015d00f1e4e11ea011c02b0046001405d8d3a805700ac018807b16d900ae699809d16e9009e0538d2f094612846934023814e028c5ba40119a52029c6964007842e00dc019802f0046035406980d701da009c00b810b0206014c20c812902ca098c026816902c601743ba802b1186016c0038045007a004202ec0170046014c085804d02d204a40b280370206009c0698033005e02c415d924d108e18640d28b2c809b014c00b810b01aa04a4131810301b618e431a805d0a82211c30c81a5009a08c202ec0270066034c094815700ba05c2030cc9d014e326202ec03301a6009c01b8023005e230c02d813f02ca018a01ec031014e00f202dc56d0d0a49ac0b0403d839a0e44019802300c225544dd8063027e00f402e805b013e30ca031c037005e008c08e405d9376073401e805b185601cc612405b839a018c099928117de3a0c03e403d979620045ff40118022300c5e78c69007a3172008c06b00b633ac6148beb0022341a02dc33500b62fec7df8c3a80b70cd416e81cd0152122402e818902e606447a58e1d00ee2ff402d8c2e808b01146538c97182a311c649848905a6075c089833502d9011601880a700c2328464a8c43191e030c7a582671909001e00b8103004e03b410b800700e232a46228c9117b63294030874d02260b7402281550132006a038c0170206042c0388be917e22f34039c335075a0232038cb4f000d018605289ba80bb355c61b8d551a3e328c5fb803d80de0046244819d002100ae0158d4f1aa202a46a5402b805635340408d48805700c40538d46802f00ac14c8023005e00cc3fd801701ae00dc0298419004e17bc0808475021d00ae00b80532365005e06b803700a61064080881101ae00dc08380eb004e034c01785410ada184c2af847f006a005c0154027806e035c20b8109020220440298105021a035c06a80330dd6211c30c86110bce00f40138f4d0c6e036c0a7805300660414375884701aa035c08686190c22179c01e80271e9a150413190cd009b012411f402781a603540b381b901b6493431c81492589003e007812d0411005666e819919ad003e453837503321fba004c12f0012059c1db805300120054030812f011205a4075814b029e36a402e802d004e150409d83f11dc2013402f81530092039c007405f805601c2026c12f029e0e7404887b51a15009e0328026802b0054004808900be01cc0268027804e1f02039c05f01123f344dd80ff1f9a04bc0a788eb12aa421439d878900be26ec03981950012059c0ae808902d22e6c6548c6d09b2020c129405f801204bc0b385410ada)))) (q (q (ReplayFast.packedGroup 4 0x25d438980b50a7a09fc0158014803b04a4074401b863a0e5406c4019800e23fa007c00f11c5005e0a3814c8017000412483950015003e093800f029a052449c8013072a35b427b87f8801f16e4094812712720e54029801312b60064005cd6d07ae1fdc3138300800f002c00380371e99001e049800701d5002e00386370299001e2a0800b004a00dc00380cf09d1002e018815b0a8204a40188053009202f411f80170036002c02f815301c6037c48380bf001d006e11f8053025216e41ce872701ee15240668123026a24040608926802f150402483b7000a00bc03a40078a8200dc08884e9000e20ea009c013022a3fd2009c0130002005c000804113c1005e4ad890b01f22cec499401380020026029897680033fd401085f7002604a44bc8ff50af6004c0948001001200c42fa808f002e150404b801b003a08fc01d82b516c100762a0809700f202ac0808015005a0e4c15885eb121a18ec00f401b903a00d45404017802604a4000800900f204047a5801d0726005600a807b025500262bd801b0bee004c094800880033fd4010857b0bee004c0948001001300e44bc40018252004c2fb8979000208cc0948013072617d401140019fea0004010803d047e04047918f4a800304a47fa8031002617dc2fe85ff02b6005c01b80330002) (ReplayFast.packedGroup 3 0x4a44b78d6d1c4e032c4ba40058006003c00c8005025223b2002c141000235b43fa873523f202bc4504003800605040948907145e23b2001c00700ca003c0338005114a02540018087001604a448a4003826620dc04a8929018e000c48a4005801e04a400a815b0c6a003459d800512e90036003801500420194094800f00ce03a409b8123096e02841f1800d08b1005600380650252019c00780870cae000400a82ff01d204dc12491050f5614c409987390e7618943d7878901421354040858a802b021c094800f002a2cdc0744015800e003c0328129010e000411b8067047e15ec6f580f5115e0cbc33f87390b42)) (q (ReplayFast.packedGroup 2 0x1ce4399873b0f5e1e24003831d027a15ec000800d02b618e4008811901c215bc0a2400d8492197c043800c802b0074005c1290016003c00a8fcd115e009c03440158252003c0028001003625d2006c5890b16189426a808109ad002e0038067001e000c005873523f204a402089748017000400187f51ada) (q (ReplayFast.packedGroup 1 0xc748948deb04ce3e92002c0010011000e00080f9022a000400b80f88003000c0578007002a0014124865f001e002c09e8003026e14c409991f90172) (ReplayFast.packedGroup 0 0x14c094800f00060004009890b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32608 : (runProg 6 (evenMask 217) (s32608,get4 s32608 0) p32608).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h48 h50 h63 h64 h76 h84 h90 h93 h102 h104 h107 h108 h114 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32608 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4050 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u76 Z791 76),Z5994,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1767,(R Z7048 u104 104),Z1767,Z1767⟩,(R Z2848 u56 56)⟩,⟨⟨Z164,Z4643,Z164,Z164⟩,⟨Z1023,(R Z6278 u108 108),Z1023,Z1023⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z7327 u104 104),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5158 u48 48) u84 84) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1194,Z6646,Z1194,Z1194⟩,⟨(R (R Z2264 u12 12) u48 48),Z7602,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,Z3475⟩,⟨⟨(R Z625 u29 29),(R (R Z5611 u50 50) u114 114),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z6852 u108 108),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,Z2623,Z3692⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z4150 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),Z6058,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,Z7093,Z1818,Z1818⟩,(R u57 Z2940 57)⟩,⟨⟨(R Z269 u38 38),(R (R (R Z4915 u50 50) u84 84) u114 114),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1079,Z6378,Z1079,Z1079⟩,⟨(R u71 Z2021 71),Z7461,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3328⟩,⟨⟨(R u65 Z421 65),(R Z5270 u48 48),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),(R Z6727 u108 108),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2342 u125 125),(R Z7713 u104 104),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3528⟩,⟨⟨(R Z673 u30 30),(R Z5680 u48 48),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u93 Z1582 93),(R Z6877 u104 104),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2652,Z3753⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4291 u50 50) u90 90) u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z913 u84 84) u114 114),Z6122,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1835,(R Z7165 u104 104),Z1835,Z1835⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u7 Z309 7),(R (R (R Z5023 u50 50) u107 107) u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1119,(R Z6454 u28 28),Z1119,Z1119⟩,⟨(R u57 Z2102 57),(R Z7518 u108 108),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3382⟩,⟨⟨Z493,(R Z5353 u90 90),Z493,Z493⟩,⟨Z1372,Z6786,Z1372,Z1372⟩,⟨(R u126 (R u102 Z2391 102) 126),(R (R Z7760 u28 28) u104 104),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3574⟩,⟨⟨Z702,(R (R Z5775 u50 50) u114 114),Z702,Z702⟩,⟨(R Z1655 u128 128),(R Z6896 u104 104),(R Z1655 u128 128),(R Z1655 u128 128)⟩,Z2686,Z3824⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4490 u50 50) u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z967 u84 84),Z6198,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1895 u38 38),(R (R Z7253 u28 28) u108 108),(R Z1895 u38 38),(R Z1895 u38 38)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5081 u48 48) u84 84) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),(R Z6542 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2183 u108 108),(R Z7561 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3430⟩,⟨⟨(R u76 Z578 76),(R Z5436 u48 48),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u76 Z1426 76),Z6822,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7825 u104 104),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3637⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5838 u48 48) u50 50) u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1704 65),Z6952,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2745 u61 61),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4063,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z798,(R Z6010 u104 104),Z798,Z798⟩,⟨Z1787,Z7059,Z1787,Z1787⟩,(R u120 Z2857 120)⟩,⟨⟨(R u76 Z185 76),(R Z4667 u48 48),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1049 u29 29),(R Z6310 u28 28),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1984 7),(R Z7407 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z365 71),(R (R Z5176 u48 48) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1206 u56 56),(R (R Z6674 u104 104) u108 108),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2296,(R (R Z7623 u104 104) u108 108),Z2296,Z2296⟩,Z3501⟩,⟨⟨(R u93 Z635 93),(R (R (R Z5632 u48 48) u50 50) u114 114),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z6859 u108 108),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,Z2635,Z3713⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4165 u50 50) u84 84) u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),Z6074,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1823,(R Z7103 u108 108),Z1823,Z1823⟩,(R u57 Z2947 57)⟩,⟨⟨Z287,(R Z4939 u90 90),Z287,Z287⟩,⟨Z1095,Z6394,Z1095,Z1095⟩,⟨(R (R (R Z2051 u38 38) u48 48) u56 56),(R (R Z7479 u104 104) u108 108),(R (R (R Z2051 u38 38) u48 48) u56 56),(R (R (R Z2051 u38 38) u48 48) u56 56)⟩,Z3351⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5279 u50 50) u107 107) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z6744 u108 108),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2347 u125 125),(R Z7734 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3545⟩,⟨⟨(R Z678 u30 30),(R Z5689 u48 48),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1604 u127 127),Z6884,(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2658,Z3763⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4322,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z926,Z6138,Z926,Z926⟩,⟨Z1847,Z7202,Z1847,Z1847⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z315 7),(R Z5037 u48 48),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1127 u118 118),(R Z6478 u108 108),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2126 121),(R Z7524 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3388⟩,⟨⟨(R Z517 u12 12),(R Z5361 u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1377,Z6799,Z1377,Z1377⟩,⟨(R u63 Z2413 63),(R Z7771 u104 104),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3610⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z5796 u48 48) u50 50) u107 107) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1659,Z6900,Z1659,Z1659⟩,(R u120 Z2698 120),Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4564 u48 48),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z973,(R Z6214 u104 104),Z973,Z973⟩,⟨(R u102 Z1902 102),(R Z7274 u108 108),(R u102 Z1902 102),(R u102 Z1902 102)⟩,Z3071⟩,⟨⟨(R u71 Z332 71),(R (R Z5093 u84 84) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),(R Z6558 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2188 u108 108),Z7581,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3446⟩,⟨⟨(R u76 Z586 76),(R Z5464 u107 107),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6835 u108 108),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2504 u104 104) u128 128),(R (R Z7844 u104 104) u108 108),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3645⟩,⟨⟨(R u71 Z746 71),(R (R Z5855 u50 50) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1735 u38 38) u50 50),(R Z6966 u104 104),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,(R (R Z2766 u118 118) u125 125),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4096 u48 48),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z803 76),Z6026,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1794,Z7073,Z1794,Z1794⟩,(R Z2877 u127 127)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4680 u50 50) u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1056,(R Z6334 u108 108),Z1056,Z1056⟩,⟨(R u7 Z1992 7),(R Z7418 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3317⟩,⟨⟨Z387,(R (R (R Z5202 u50 50) u90 90) u114 114),Z387,Z387⟩,⟨(R u120 Z1217 120),(R Z6690 u108 108),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2320 u61 61),(R (R Z7648 u28 28) u108 108),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3510⟩,⟨⟨(R u93 Z644 93),(R (R Z5639 u50 50) u114 114),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1553,(R Z6865 u108 108),Z1553,Z1553⟩,Z2643,Z3725⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4170 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z859,Z6090,Z859,Z859⟩,⟨Z1827,(R Z7128 u28 28),Z1827,Z1827⟩,(R u121 Z2952 121)⟩,⟨⟨(R u102 Z292 102),(R (R Z4985 u50 50) u114 114),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1104,(R Z6410 u28 28),Z1104,Z1104⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z7496 u104 104),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,Z3357⟩,⟨⟨Z440,(R (R (R Z5292 u48 48) u50 50) u114 114),Z440,Z440⟩,⟨Z1341,Z6757,Z1341,Z1341⟩,⟨(R u62 Z2367 62),(R (R Z7743 u28 28) u104 104),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3551⟩,⟨⟨Z683,(R (R Z5696 u50 50) u114 114),Z683,Z683⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6888,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2662,Z3795⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4434 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z940,Z6158,Z940,Z940⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z7210 u104 104),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z319 71),(R (R Z5043 u50 50) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),Z6502,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2151,(R Z7530 u28 28),Z2151,Z2151⟩,Z3415⟩,⟨⟨(R u76 Z522 76),(R (R (R (R Z5384 u50 50) u90 90) u107 107) u114 114),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1386,Z6807,Z1386,Z1386⟩,⟨(R Z2423 u48 48),(R (R Z7787 u104 104) u108 108),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3615⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5805 u50 50) u107 107) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),Z6918,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2719,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4594 u48 48) u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z980,Z6230,Z980,Z980⟩,⟨Z1923,Z7293,Z1923,Z1923⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u7 Z336 7),(R Z5115 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R Z6586 u108 108),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2202,(R Z7589 u28 28),Z2202,Z2202⟩,Z3452⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z5477 u107 107),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R u93 Z1479 93),(R Z6842 u28 28),(R u93 Z1479 93),(R u93 Z1479 93)⟩,(R u121 Z2544 121),Z3661⟩,⟨⟨Z754,Z5962,Z754,Z754⟩,⟨(R u102 Z1743 102),(R Z6987 u104 104),(R u102 Z1743 102),(R u102 Z1743 102)⟩,(R Z2771 u125 125),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4126 u84 84) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),Z6042,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1814,(R Z7085 u28 28),Z1814,Z1814⟩,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4702,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u93 Z1067 93),(R Z6362 u28 28),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1997 7),(R Z7446 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3322⟩,⟨⟨(R u1 Z398 1),Z5248,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1229 u84 84),Z6713,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2330,(R (R Z7693 u28 28) u108 108),Z2330,Z2330⟩,Z3521⟩,⟨⟨Z654,(R (R Z5666 u50 50) u114 114),Z654,Z654⟩,⟨(R u63 Z1572 63),(R Z6870 u108 108),(R u63 Z1572 63),(R u63 Z1572 63)⟩,Z2647,Z3733⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4231 u50 50) u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z881,Z6106,Z881,Z881⟩,⟨Z1831,(R Z7153 u104 104),Z1831,Z1831⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z303 7),(R Z5014 u48 48),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1110,(R Z6434 u108 108),Z1110,Z1110⟩,⟨(R u57 Z2089 57),Z7505,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3375⟩,⟨⟨Z473,(R (R (R Z5321 u50 50) u90 90) u114 114),Z473,Z473⟩,⟨(R Z1364 u28 28),Z6765,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2384 126),(R (R Z7749 u28 28) u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3568⟩,⟨⟨Z690,(R (R Z5762 u50 50) u114 114),Z690,Z690⟩,⟨Z1640,Z6892,Z1640,Z1640⟩,Z2666,Z3805⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4448 u50 50) u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z958,Z6178,Z958,Z958⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z7222 u104 104),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5067 u50 50) u84 84) u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),(R Z6518 u108 108),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2162,(R Z7548 u108 108),Z2162,Z2162⟩,Z3424⟩,⟨⟨(R u76 Z573 76),(R (R Z5401 u48 48) u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1390,(R Z6814 u108 108),Z1390,Z1390⟩,⟨(R Z2449 u107 107),(R Z7810 u104 104),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3620⟩,⟨⟨(R u7 Z723 7),(R Z5819 u48 48),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),Z6937,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2735,Z3862⟩⟩,⟨⟨⟨Z141,(R Z4602 u107 107),Z141,Z141⟩,⟨Z989,Z6246,Z989,Z989⟩,⟨(R u102 Z1968 102),Z7313,(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R Z3121 u108 108)⟩,⟨⟨(R u7 Z340 7),(R Z5133 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1183,Z6622,Z1183,Z1183⟩,⟨Z2244,(R (R Z7593 u28 28) u108 108),Z2244,Z2244⟩,Z3469⟩,⟨⟨Z599,(R (R Z5495 u50 50) u114 114),Z599,Z599⟩,⟨(R u93 Z1490 93),(R Z6846 u28 28),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u121 Z2551 121),Z3670⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z5978,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u102 Z1756 102),(R Z7017 u104 104),(R u102 Z1756 102),(R u102 Z1756 102)⟩,Z2838,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4051 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z795 76),Z5998,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1771,(R Z7049 u108 108),Z1771,Z1771⟩,(R u120 Z2852 120)⟩,⟨⟨(R Z165 u12 12),(R (R (R Z4650 u48 48) u50 50) u114 114),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1044 u29 29),Z6294,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z7401 u28 28),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z361 71),(R (R (R (R Z5159 u50 50) u84 84) u107 107) u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1196,Z6650,Z1196,Z1196⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z7607 u104 104),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,Z3489⟩,⟨⟨Z626,(R (R Z5618 u48 48) u107 107),Z626,Z626⟩,⟨(R (R u93 Z1499 93) u125 125),Z6853,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,Z2626,Z3694⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4154 u84 84) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R Z6062 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1819,(R Z7097 u28 28),Z1819,Z1819⟩,(R u57 Z2941 57)⟩,⟨⟨(R Z270 u38 38),(R Z4930 u48 48),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1082,(R Z6382 u104 104),Z1082,Z1082⟩,⟨(R u71 Z2022 71),(R Z7464 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3333⟩,⟨⟨(R u65 Z422 65),(R (R Z5271 u50 50) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),Z6734,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2344 u125 125),(R Z7714 u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3531⟩,⟨⟨(R Z675 u30 30),(R (R Z5681 u50 50) u114 114),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1585,(R Z6878 u108 108),Z1585,Z1585⟩,Z2655,Z3754⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4292 u50 50) u90 90) u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z6126,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1836,Z7195,Z1836,Z1836⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z310 7),(R Z5029 u48 48),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1124 u118 118),Z6466,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2115 121),Z7520,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3384⟩,⟨⟨Z512,(R (R Z5354 u90 90) u107 107),Z512,Z512⟩,⟨Z1373,Z6793,Z1373,Z1373⟩,⟨(R u126 Z2393 126),(R (R Z7761 u28 28) u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3575⟩,⟨⟨Z703,(R (R Z5777 u50 50) u114 114),Z703,Z703⟩,⟨(R Z1656 u128 128),(R Z6897 u108 108),(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R (R Z2687 u50 50) u56 56),Z3825⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4492 u50 50) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z968 u84 84),Z6202,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1897,(R Z7254 u28 28),Z1897,Z1897⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z329 71),(R (R (R (R Z5082 u50 50) u84 84) u90 90) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),(R Z6546 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2185 u108 108),Z7564,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3441⟩,⟨⟨(R u76 Z580 76),(R (R Z5437 u50 50) u114 114),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1427,(R Z6829 u28 28),Z1427,Z1427⟩,⟨Z2484,(R Z7827 u108 108),Z2484,Z2484⟩,Z3641⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5839 u48 48) u50 50) u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1712,(R Z6955 u108 108),Z1712,Z1712⟩,Z2757,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4071,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z799,(R Z6014 u108 108),Z799,Z799⟩,⟨Z1788,(R Z7063 u104 104),Z1788,Z1788⟩,(R u120 Z2858 120)⟩,⟨⟨(R Z190 u84 84),(R (R Z4675 u50 50) u114 114),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u93 Z1051 93),Z6314,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1986 7),Z7409,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5178 u50 50) u84 84) u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1207 u56 56),(R Z6678 u104 104),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2310,(R Z7624 u104 104),Z2310,Z2310⟩,Z3503⟩,⟨⟨(R u93 Z637 93),(R Z5634 u48 48),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u126 Z1541 126),Z6861,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2638,Z3715⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4166 u50 50) u84 84) u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),Z6078,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1824,Z7121,Z1824,Z1824⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u102 Z288 102),(R (R (R Z4946 u50 50) u90 90) u114 114),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1097 u30 30),Z6398,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z2052 u38 38) u48 48),Z7490,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,Z3352⟩,⟨⟨(R u65 Z430 65),(R Z5283 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6750,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2348,(R (R Z7736 u28 28) u104 104),Z2348,Z2348⟩,Z3546⟩,⟨⟨Z679,(R Z5691 u48 48),Z679,Z679⟩,⟨Z1606,Z6885,Z1606,Z1606⟩,Z2659,Z3784⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4331,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z932,Z6142,Z932,Z932⟩,⟨Z1848,Z7204,Z1848,Z1848⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z316 7),(R Z5038 u48 48),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1128 u118 118),Z6486,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2128 121),(R (R Z7526 u28 28) u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3390⟩,⟨⟨(R Z518 u12 12),(R (R Z5373 u90 90) u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1381,(R Z6801 u104 104),Z1381,Z1381⟩,⟨(R u63 Z2415 63),(R Z7772 u108 108),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3611⟩,⟨⟨(R u7 Z710 7),(R (R Z5800 u48 48) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1663 1),Z6910,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2700,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4567 u50 50) u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z974,(R Z6218 u108 108),Z974,Z974⟩,⟨(R u102 Z1903 102),Z7275,(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u71 Z333 71),(R (R Z5095 u48 48) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),(R Z6562 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2194,(R Z7584 u108 108),Z2194,Z2194⟩,Z3447⟩,⟨⟨(R u76 Z589 76),(R (R Z5467 u50 50) u114 114),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u93 Z1475 93),Z6837,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R Z7845 u104 104) u108 108),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,Z3647⟩,⟨⟨(R u71 Z748 71),(R (R Z5858 u50 50) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1738 u38 38) u50 50),(R Z6967 u108 108),(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,(R (R Z2767 u118 118) u125 125),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4099 u50 50) u114 114),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z804,Z6030,Z804,Z804⟩,⟨Z1797,(R Z7077 u104 104),Z1797,Z1797⟩,(R u120 Z2911 120)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4686 u50 50) u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 Z1058 93),Z6350,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1993 7),(R Z7419 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3318⟩,⟨⟨(R u1 Z389 1),(R Z5206 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z1223 120),(R Z6694 u108 108),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2321 u61 61),(R Z7690 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3512⟩,⟨⟨Z647,(R (R Z5641 u50 50) u114 114),Z647,Z647⟩,⟨Z1559,Z6866,Z1559,Z1559⟩,Z2644,Z3726⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4172 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,Z6094,Z864,Z864⟩,⟨Z1828,Z7145,Z1828,Z1828⟩,(R u121 Z2953 121)⟩,⟨⟨(R u102 Z293 102),(R Z4995 u48 48),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1105,Z6422,Z1105,Z1105⟩,⟨(R (R (R Z2056 u38 38) u48 48) u56 56),(R Z7497 u108 108),(R (R (R Z2056 u38 38) u48 48) u56 56),(R (R (R Z2056 u38 38) u48 48) u56 56)⟩,Z3359⟩,⟨⟨Z459,(R (R Z5298 u50 50) u114 114),Z459,Z459⟩,⟨Z1355,(R Z6759 u104 104),Z1355,Z1355⟩,⟨(R u126 Z2377 126),(R (R Z7744 u28 28) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3563⟩,⟨⟨Z685,(R (R Z5754 u48 48) u107 107),Z685,Z685⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6889,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2663,Z3799⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4441 u48 48),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z941,Z6162,Z941,Z941⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z7211 u108 108),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z320 71),(R (R Z5045 u50 50) u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),Z6506,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2157,Z7532,Z2157,Z2157⟩,Z3417⟩,⟨⟨(R u76 Z525 76),(R (R (R Z5391 u50 50) u90 90) u114 114),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1387,(R Z6808 u28 28),Z1387,Z1387⟩,⟨Z2429,(R Z7798 u104 104),Z2429,Z2429⟩,Z3616⟩,⟨⟨(R u7 Z719 7),(R Z5809 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),(R Z6922 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2722,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4598 u50 50) u107 107) u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z982,Z6234,Z982,Z982⟩,⟨(R u102 Z1955 102),(R Z7297 u28 28),(R u102 Z1955 102),(R u102 Z1955 102)⟩,Z3106⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5121 u50 50) u84 84) u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),Z6602,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2207,(R Z7590 u28 28),Z2207,Z2207⟩,Z3454⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R (R Z5482 u50 50) u114 114),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u93 Z1481 93),(R (R Z6843 u28 28) u104 104),(R u93 Z1481 93),(R u93 Z1481 93)⟩,(R u121 Z2547 121),Z3663⟩,⟨⟨Z758,Z5966,Z758,Z758⟩,⟨(R u102 Z1749 102),(R (R Z6996 u28 28) u104 104),(R u102 Z1749 102),(R u102 Z1749 102)⟩,(R u62 Z2781 62),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4131 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),Z6046,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1815 u107 107),Z7088,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4906 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1072,Z6366,Z1072,Z1072⟩,⟨(R u71 Z2016 71),(R (R Z7448 u28 28) u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3323⟩,⟨⟨(R u1 Z402 1),(R Z5249 u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1235,Z6717,Z1235,Z1235⟩,⟨Z2332,(R Z7695 u28 28),Z2332,Z2332⟩,Z3522⟩,⟨⟨Z657,Z5670,Z657,Z657⟩,⟨(R Z1574 u29 29),(R (R Z6874 u104 104) u108 108),(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z2648,Z3735⟩⟩,⟨⟨⟨Z35,(R (R Z4232 u50 50) u114 114),Z35,Z35⟩,⟨(R Z887 u50 50),Z6110,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1832,(R Z7154 u108 108),Z1832,Z1832⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z304 7),(R (R Z5015 u50 50) u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1113,Z6438,Z1113,Z1113⟩,⟨(R u57 Z2095 57),(R Z7512 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3376⟩,⟨⟨(R u76 Z479 76),(R Z5322 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1365 u28 28),Z6772,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2386 126),(R (R Z7750 u28 28) u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3569⟩,⟨⟨Z692,(R (R (R Z5768 u48 48) u50 50) u114 114),Z692,Z692⟩,⟨Z1643,Z6893,Z1643,Z1643⟩,Z2674,Z3806⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4478 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z961,Z6182,Z961,Z961⟩,⟨Z1871,Z7224,Z1871,Z1871⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u71 Z325 71),(R (R Z5075 u84 84) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),Z6522,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2167,Z7549,Z2167,Z2167⟩,Z3425⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5403 u50 50) u90 90) u114 114),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1391,Z6816,Z1391,Z1391⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7813 u108 108),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3632⟩,⟨⟨(R u7 Z725 7),(R Z5821 u48 48),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1700 65),(R Z6941 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2740 u61 61),Z3863⟩⟩,⟨⟨⟨Z160,(R Z4614 u107 107),Z160,Z160⟩,⟨(R Z992 u28 28),(R Z6254 u28 28),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z7315 u104 104),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨(R u7 Z341 7),(R (R Z5148 u84 84) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1184,(R Z6634 u104 104),Z1184,Z1184⟩,⟨Z2245,(R Z7594 u28 28),Z2245,Z2245⟩,Z3470⟩,⟨⟨(R Z620 u29 29),(R (R Z5497 u50 50) u114 114),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z6847 u28 28),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,Z2613,Z3689⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z5982,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R Z1762 u114 114),(R Z7018 u108 108),(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R u63 Z2839 63),(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4055,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z796 76),Z6002,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1773,Z7054,Z1773,Z1773⟩,(R u120 Z2854 120)⟩,⟨⟨(R Z166 u12 12),(R (R (R Z4651 u48 48) u50 50) u114 114),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1046,Z6298,Z1046,Z1046⟩,⟨Z1977,Z7404,Z1977,Z1977⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5166 u50 50) u84 84) u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1203,(R Z6654 u104 104),Z1203,Z1203⟩,⟨(R (R Z2268 u12 12) u48 48),(R Z7613 u104 104),(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,Z3498⟩,⟨⟨(R u93 Z628 93),(R (R (R Z5619 u50 50) u107 107) u114 114),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6856,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,Z2632,Z3696⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4162 u48 48) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),Z6066,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1820,Z7100,Z1820,Z1820⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z271 u38 38),(R (R Z4931 u50 50) u114 114),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1088,(R Z6386 u108 108),Z1088,Z1088⟩,⟨(R u71 Z2023 71),(R Z7469 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3339⟩,⟨⟨(R u65 Z424 65),Z5275,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6741,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2345 u125 125),(R (R Z7723 u104 104) u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3533⟩,⟨⟨(R Z676 u30 30),(R (R (R Z5687 u48 48) u50 50) u114 114),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u93 Z1590 93),(R Z6879 u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2656,Z3756⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4307 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z6130 u28 28),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1837,(R Z7197 u104 104),Z1837,Z1837⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z312 7),(R (R Z5030 u50 50) u114 114),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1125 u118 118),Z6470,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2117 121),(R Z7522 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3385⟩,⟨⟨(R Z514 u12 12),(R (R Z5356 u48 48) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1375,Z6795,Z1375,Z1375⟩,⟨(R u126 (R u102 Z2394 102) 126),(R (R Z7763 u28 28) u108 108),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3579⟩,⟨⟨Z704,(R (R Z5789 u48 48) u107 107),Z704,Z704⟩,⟨(R Z1657 u128 128),Z6898,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R (R Z2689 u50 50) u56 56),Z3830⟩⟩,⟨⟨⟨Z87,Z4494,Z87,Z87⟩,⟨Z969,Z6206,Z969,Z969⟩,⟨(R u102 Z1899 102),Z7262,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z330 71),(R Z5090 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),(R (R Z6550 u28 28) u104 104),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2186 u108 108),(R Z7568 u28 28),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3443⟩,⟨⟨(R u76 Z583 76),Z5439,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u76 Z1430 76),Z6832,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R Z7828 u108 108),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,Z3642⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5841 u48 48) u50 50) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1727,Z6957,Z1727,Z1727⟩,Z2758,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4086 u107 107),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z800,Z6018,Z800,Z800⟩,⟨Z1790,Z7068,Z1790,Z1790⟩,Z2863⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4676 u50 50) u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1053,Z6318,Z1053,Z1053⟩,⟨(R u7 Z1987 7),(R Z7413 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5179 u50 50) u84 84) u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1210,(R Z6682 u104 104),Z1210,Z1210⟩,⟨(R Z2316 u61 61),(R Z7627 u108 108),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3505⟩,⟨⟨Z638,(R Z5636 u48 48),Z638,Z638⟩,⟨(R u126 Z1542 126),Z6863,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2640,Z3716⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4167 u50 50) u84 84) u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R Z6082 u104 104),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1825,(R Z7123 u104 104),Z1825,Z1825⟩,(R u121 Z2949 121)⟩,⟨⟨(R u102 Z289 102),(R Z4959 u48 48),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1102 u30 30),Z6402,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z7491 u28 28),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,Z3353⟩,⟨⟨(R u65 Z431 65),(R Z5285 u48 48),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1312 u28 28),Z6751,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2354 62),(R (R Z7737 u28 28) u108 108),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3547⟩,⟨⟨Z680,(R (R Z5693 u50 50) u114 114),Z680,Z680⟩,⟨Z1614,Z6886,Z1614,Z1614⟩,Z2660,Z3787⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4334 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z935,(R Z6150 u104 104),Z935,Z935⟩,⟨Z1854,(R Z7205 u28 28),Z1854,Z1854⟩,Z3018⟩,⟨⟨(R u7 Z317 7),(R Z5040 u48 48),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,Z6490,Z1129,Z1129⟩,⟨(R Z2131 u107 107),(R (R Z7527 u28 28) u108 108),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3412⟩,⟨⟨Z519,(R (R (R Z5376 u50 50) u90 90) u114 114),Z519,Z519⟩,⟨Z1384,(R Z6802 u108 108),Z1384,Z1384⟩,⟨(R u63 Z2418 63),(R Z7777 u104 104),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3613⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5802 u50 50) u107 107) u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1666 1),(R Z6912 u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u120 Z2709 120),Z3839⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4583,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z976,Z6222,Z976,Z976⟩,⟨(R u102 Z1905 102),(R (R Z7283 u104 104) u108 108),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨Z334,(R (R (R Z5096 u50 50) u84 84) u114 114),Z334,Z334⟩,⟨(R u71 Z1169 71),(R Z6566 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2196,Z7586,Z2196,Z2196⟩,Z3449⟩,⟨⟨(R u76 Z593 76),(R (R Z5474 u48 48) u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1476 93),(R Z6840 u28 28),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),(R Z7850 u108 108),(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩,Z3649⟩,⟨⟨(R u71 Z749 71),Z5954,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u102 Z1739 102),(R Z6982 u28 28),(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R (R Z2769 u118 118) u125 125),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4115,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z808,Z6034,Z808,Z808⟩,⟨Z1803,(R Z7078 u108 108),Z1803,Z1803⟩,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4687 u50 50) u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1060 93),Z6354,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1995 7),Z7437,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3319⟩,⟨⟨(R u1 Z392 1),(R (R Z5216 u50 50) u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 Z1224 120),(R Z6698 u108 108),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2323,(R Z7691 u28 28),Z2323,Z2323⟩,Z3517⟩,⟨⟨Z652,(R Z5663 u107 107),Z652,Z652⟩,⟨(R u63 Z1560 63),Z6867,(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2645,Z3729⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4176 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z869,Z6098,Z869,Z869⟩,⟨Z1829,(R Z7147 u104 104),Z1829,Z1829⟩,(R u121 Z2955 121)⟩,⟨⟨Z294,(R (R Z4996 u50 50) u114 114),Z294,Z294⟩,⟨Z1107,Z6426,Z1107,Z1107⟩,⟨Z2083,Z7499,Z2083,Z2083⟩,Z3372⟩,⟨⟨(R Z462 u12 12),(R (R Z5301 u50 50) u114 114),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1358,(R Z6760 u108 108),Z1358,Z1358⟩,⟨(R u126 Z2380 126),(R Z7745 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3564⟩,⟨⟨Z686,(R (R (R Z5755 u50 50) u107 107) u114 114),Z686,Z686⟩,⟨Z1637,Z6890,Z1637,Z1637⟩,Z2664,Z3801⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4446 u50 50) u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z942,Z6166,Z942,Z942⟩,⟨(R Z1867 u104 104),Z7216,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z321 71),(R Z5061 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),Z6510,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2159,(R Z7541 u104 104),Z2159,Z2159⟩,Z3420⟩,⟨⟨Z531,(R (R (R (R Z5397 u48 48) u50 50) u90 90) u114 114),Z531,Z531⟩,⟨Z1388,Z6811,Z1388,Z1388⟩,⟨Z2431,(R Z7799 u108 108),Z2431,Z2431⟩,Z3617⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5817 u48 48) u50 50) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),Z6932,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2725,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4599 u50 50) u107 107) u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z983,Z6238,Z983,Z983⟩,⟨(R u102 Z1957 102),Z7307,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R (R Z3118 u108 108) u128 128)⟩,⟨⟨(R u7 Z338 7),(R Z5128 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),(R Z6610 u104 104),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2210,(R Z7591 u28 28),Z2210,Z2210⟩,Z3456⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R (R (R Z5488 u48 48) u50 50) u114 114),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R u93 Z1484 93),(R (R Z6844 u28 28) u108 108),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u121 Z2548 121),Z3665⟩,⟨⟨Z761,Z5970,Z761,Z761⟩,⟨(R u102 Z1751 102),(R (R Z6997 u28 28) u108 108),(R u102 Z1751 102),(R u102 Z1751 102)⟩,Z2825,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4132 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),Z6050,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1816 u107 107),(R Z7090 u104 104),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩,⟨⟨Z247,(R Z4909 u84 84),Z247,Z247⟩,⟨Z1076,Z6370,Z1076,Z1076⟩,⟨(R u71 Z2018 71),(R (R Z7449 u28 28) u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3324⟩,⟨⟨(R u65 Z415 65),(R (R Z5252 u50 50) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),Z6724,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2334,(R Z7696 u28 28),Z2334,Z2334⟩,Z3524⟩,⟨⟨Z663,(R (R Z5673 u48 48) u107 107),Z663,Z663⟩,⟨(R u93 Z1580 93),(R Z6875 u104 104),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2649,Z3741⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4255 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z6114,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1833,(R (R Z7163 u104 104) u108 108),Z1833,Z1833⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z305 7),Z5019,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1114,Z6446,Z1114,Z1114⟩,⟨(R u57 Z2097 57),Z7515,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3378⟩,⟨⟨(R u76 Z481 76),(R (R (R Z5346 u50 50) u90 90) u114 114),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1369,(R Z6774 u104 104),Z1369,Z1369⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z7751 u28 28),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,Z3570⟩,⟨⟨Z695,(R Z5772 u48 48),Z695,Z695⟩,⟨Z1649,Z6894,Z1649,Z1649⟩,Z2675,Z3818⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4486 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z964 u84 84),Z6186,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1893 u38 38),(R Z7244 u108 108),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z326 71),(R (R Z5076 u84 84) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),(R Z6534 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2171,(R (R Z7557 u104 104) u108 108),Z2171,Z2171⟩,Z3427⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5404 u50 50) u90 90) u114 114),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1392,Z6818,Z1392,Z1392⟩,⟨(R Z2451 u127 127),(R (R Z7823 u104 104) u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3633⟩,⟨⟨(R u71 Z733 71),(R (R Z5824 u50 50) u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1701 65),Z6946,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2743 u61 61),Z3864⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4615 u107 107),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z994 u28 28),Z6258,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z7318,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u7 Z342 7),(R (R Z5150 u48 48) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1187,(R Z6638 u108 108),Z1187,Z1187⟩,⟨Z2250,(R Z7595 u28 28),Z2250,Z2250⟩,Z3471⟩,⟨⟨Z621,(R (R Z5592 u50 50) u114 114),Z621,Z621⟩,⟨(R (R u93 Z1496 93) u125 125),Z6849,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,Z2619,Z3690⟩,⟨⟨(R u76 Z785 76),Z5986,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1765,Z7039,Z1765,Z1765⟩,(R u63 Z2842 63),Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4059 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z797 76),Z6006,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1782,(R Z7058 u28 28),Z1782,Z1782⟩,(R u120 Z2855 120)⟩,⟨⟨(R u76 Z182 76),(R Z4666 u48 48),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1047 u29 29),Z6302,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u7 Z1981 7),(R Z7406 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z363 71),(R (R (R (R Z5172 u48 48) u50 50) u84 84) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1205 u56 56),(R Z6658 u108 108),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2295,(R Z7614 u108 108),Z2295,Z2295⟩,Z3500⟩,⟨⟨(R u93 Z631 93),(R (R Z5626 u50 50) u114 114),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z6858 u104 104),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,Z2634,Z3708⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4163 u48 48) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),Z6070,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,(R Z7102 u104 104),Z1822,Z1822⟩,(R u57 Z2946 57)⟩,⟨⟨(R u102 Z286 102),Z4935,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1089,Z6390,Z1089,Z1089⟩,⟨(R Z2024 u104 104),(R Z7470 u108 108),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3341⟩,⟨⟨(R u65 Z427 65),(R (R Z5278 u48 48) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z6743 u104 104),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2346 u125 125),(R Z7733 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3534⟩,⟨⟨(R Z677 u30 30),(R Z5688 u48 48),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u93 Z1591 93),(R Z6880 u108 108),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2657,Z3757⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4308 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z924,Z6134,Z924,Z924⟩,⟨Z1838,(R Z7198 u108 108),Z1838,Z1838⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5036 u48 48) u50 50) u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1126 u118 118),(R Z6474 u104 104),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2119 121),(R Z7523 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3386⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5357 u50 50) u90 90) u114 114),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1376,(R Z6796 u28 28),Z1376,Z1376⟩,⟨Z2401,Z7769,Z2401,Z2401⟩,Z3609⟩,⟨⟨Z705,(R (R (R Z5790 u50 50) u107 107) u114 114),Z705,Z705⟩,⟨(R Z1658 u128 128),Z6899,(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R u120 Z2697 120),Z3833⟩⟩,⟨⟨⟨Z88,(R Z4554 u107 107),Z88,Z88⟩,⟨Z971,Z6210,Z971,Z971⟩,⟨(R u102 Z1900 102),(R Z7273 u104 104),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z331 71),(R Z5092 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),(R (R Z6554 u28 28) u108 108),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2187,(R Z7578 u28 28),Z2187,Z2187⟩,Z3445⟩,⟨⟨(R u76 Z584 76),(R (R Z5448 u50 50) u114 114),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u76 Z1439 76),(R Z6834 u104 104),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2503 u108 108) u128 128),(R (R Z7843 u104 104) u108 108),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3644⟩,⟨⟨(R u71 Z745 71),(R Z5848 u48 48),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1734 u38 38),(R Z6961 u28 28),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2761,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4093 u48 48),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z802 76),Z6022,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1791,(R Z7072 u28 28),Z1791,Z1791⟩,Z2864⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4679 u50 50) u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1054 93),(R Z6330 u104 104),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1990 7),Z7416,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R Z386 u104 104),(R (R (R Z5181 u50 50) u84 84) u114 114),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u120 Z1212 120),(R Z6686 u104 104),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2318 u61 61),(R Z7633 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3506⟩,⟨⟨(R u93 Z641 93),(R (R Z5638 u50 50) u114 114),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u126 Z1546 126),(R Z6864 u104 104),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2642,Z3718⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4168 u50 50) u84 84) u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),(R Z6086 u108 108),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1826,(R Z7124 u108 108),Z1826,Z1826⟩,(R u121 Z2951 121)⟩,⟨⟨(R u102 Z291 102),(R (R Z4960 u50 50) u114 114),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1103,Z6406,Z1103,Z1103⟩,⟨(R (R (R Z2054 u38 38) u48 48) u56 56),Z7494,(R (R (R Z2054 u38 38) u48 48) u56 56),(R (R (R Z2054 u38 38) u48 48) u56 56)⟩,Z3355⟩,⟨⟨Z436,(R (R Z5286 u50 50) u114 114),Z436,Z436⟩,⟨(R (R Z1314 u28 28) u30 30),Z6753,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2358 62),(R Z7741 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3550⟩,⟨⟨Z682,(R (R Z5694 u50 50) u114 114),Z682,Z682⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6887,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2661,Z3789⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4343 u48 48),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z938,(R Z6154 u108 108),Z938,Z938⟩,⟨Z1860,Z7208,Z1860,Z1860⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u71 Z318 71),(R (R Z5042 u50 50) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),(R Z6494 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,(R Z7529 u28 28),Z2136,Z2136⟩,Z3413⟩,⟨⟨(R u76 Z520 76),(R (R (R Z5383 u48 48) u90 90) u107 107),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1385,Z6804,Z1385,Z1385⟩,⟨(R u63 Z2420 63),(R Z7778 u108 108),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3614⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5803 u50 50) u107 107) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),(R Z6913 u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2716 u84 84) u114 114),Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4584,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z977,Z6226,Z977,Z977⟩,⟨Z1914,Z7290,Z1914,Z1914⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u7 Z335 7),(R Z5097 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),Z6578,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2198,(R Z7588 u28 28),Z2198,Z2198⟩,Z3451⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R (R (R Z5475 u50 50) u107 107) u114 114),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R u93 Z1478 93),(R Z6841 u28 28),(R u93 Z1478 93),(R u93 Z1478 93)⟩,(R u57 Z2518 57),Z3651⟩,⟨⟨(R u71 Z751 71),Z5958,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1740,Z6985,Z1740,Z1740⟩,(R (R Z2770 u118 118) u125 125),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4116,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z811,Z6038,Z811,Z811⟩,⟨(R Z1813 u107 107),Z7082,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4688 u50 50) u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1064 93),Z6358,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1996 7),(R Z7440 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3321⟩,⟨⟨(R u1 Z396 1),(R (R Z5241 u50 50) u114 114),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u120 Z1228 120),Z6702,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2325,(R (R Z7692 u28 28) u104 104),Z2325,Z2325⟩,Z3519⟩,⟨⟨Z653,(R Z5665 u48 48),Z653,Z653⟩,⟨(R u63 Z1571 63),Z6868,(R u63 Z1571 63),(R u63 Z1571 63)⟩,Z2646,Z3732⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4229 u50 50) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z875,Z6102,Z875,Z875⟩,⟨Z1830,(R Z7148 u108 108),Z1830,Z1830⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z302 7),Z5000,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1108,(R Z6430 u104 104),Z1108,Z1108⟩,⟨(R u57 Z2086 57),(R Z7502 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3373⟩,⟨⟨(R u76 Z470 76),(R Z5314 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1363 u28 28),Z6761,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z7747 u28 28),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3566⟩,⟨⟨Z689,(R Z5761 u48 48),Z689,Z689⟩,⟨Z1638,(R Z6891 u28 28),Z1638,Z1638⟩,Z2665,Z3803⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4447 u50 50) u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z943,Z6174,Z943,Z943⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z7217 u28 28),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u71 Z322 71),(R Z5063 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),(R Z6514 u104 104),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2161,(R Z7547 u104 104),Z2161,Z2161⟩,Z3422⟩,⟨⟨(R Z545 u107 107),(R (R Z5399 u48 48) u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1389,(R Z6813 u104 104),Z1389,Z1389⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R Z7808 u104 104) u108 108),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3619⟩,⟨⟨(R u7 Z722 7),(R Z5818 u48 48),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),(R Z6936 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2729,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4600 u50 50) u107 107) u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z986,Z6242,Z986,Z986⟩,⟨(R u102 Z1959 102),(R Z7310 u28 28),(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R (R Z3120 u108 108) u128 128)⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5132 u50 50) u84 84) u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1182,(R Z6614 u108 108),Z1182,Z1182⟩,⟨Z2213,(R (R Z7592 u28 28) u104 104),Z2213,Z2213⟩,Z3458⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R (R Z5494 u50 50) u114 114),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R u93 Z1487 93),(R Z6845 u28 28),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u121 Z2550 121),Z3668⟩,⟨⟨(R Z779 u12 12),Z5974,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1753,(R Z7012 u108 108),Z1753,Z1753⟩,(R u63 Z2836 63),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4142 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),Z6054,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1817 u107 107),(R Z7091 u108 108),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u57 Z2939 57)⟩,⟨⟨Z268,(R (R Z4914 u48 48) u84 84),Z268,Z268⟩,⟨Z1077,Z6374,Z1077,Z1077⟩,⟨(R u71 Z2019 71),(R Z7456 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3326⟩,⟨⟨(R u65 Z418 65),(R Z5268 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z6726 u104 104),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2336,(R Z7708 u108 108),Z2336,Z2336⟩,Z3525⟩,⟨⟨Z665,(R (R (R Z5674 u50 50) u107 107) u114 114),Z665,Z665⟩,⟨(R u93 Z1581 93),(R Z6876 u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2651,Z3750⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4278 u90 90) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z6118,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1834,(R Z7164 u104 104),Z1834,Z1834⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z306 7),(R (R Z5022 u48 48) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1116,Z6450,Z1116,Z1116⟩,⟨(R u57 Z2100 57),(R Z7517 u104 104),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3380⟩,⟨⟨(R Z491 u90 90),(R Z5347 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1370,(R Z6775 u108 108),Z1370,Z1370⟩,⟨(R u126 Z2390 126),(R (R (R Z7759 u28 28) u104 104) u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3572⟩,⟨⟨Z701,(R (R Z5774 u50 50) u114 114),Z701,Z701⟩,⟨(R Z1654 u128 128),Z6895,(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2676,Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4488 u48 48),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z966 u84 84),(R Z6194 u28 28),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1894 u38 38),(R (R Z7252 u28 28) u104 104),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R Z6538 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2180,(R Z7558 u104 104),Z2180,Z2180⟩,Z3428⟩,⟨⟨(R u76 Z577 76),(R (R (R Z5406 u50 50) u90 90) u114 114),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1393,(R Z6819 u28 28),Z1393,Z1393⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7824 u104 104),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3635⟩,⟨⟨(R u71 Z736 71),(R (R Z5826 u50 50) u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1703 65),(R Z6949 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2744 u61 61),Z3866⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4627 u50 50) u114 114),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z996 u28 28),Z6262,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R Z7322 u28 28),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5151 u50 50) u84 84) u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1193,Z6642,Z1193,Z1193⟩,⟨Z2256,(R Z7596 u28 28),Z2256,Z2256⟩,Z3472⟩,⟨⟨(R Z624 u29 29),(R Z5610 u48 48),(R Z624 u29 29),(R Z624 u29 29)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z6851 u104 104),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,Z2620,Z3691⟩,⟨⟨Z788,(R Z5990 u28 28),Z788,Z788⟩,⟨Z1766,Z7046,Z1766,Z1766⟩,(R u63 Z2843 63),(R Z3947 u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32608 ok32608)
