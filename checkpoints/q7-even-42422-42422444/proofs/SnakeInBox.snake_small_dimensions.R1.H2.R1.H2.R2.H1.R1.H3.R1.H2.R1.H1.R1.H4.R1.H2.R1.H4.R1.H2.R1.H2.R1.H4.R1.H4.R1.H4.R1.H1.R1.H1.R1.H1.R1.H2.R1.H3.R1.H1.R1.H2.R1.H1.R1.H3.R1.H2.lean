import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s15017 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1103492970386636836) (lf 155653) (lf 155653)) (lf 167129056116776) (lf 69826438291535) (lf 94563637493771)) (node (node (lf 1400971) (lf 747674509326467084) (lf 1400971) (lf 1400971)) (lf 1144019321196232862) (lf 1711434936395595868) (lf 12214796342)) (node (node (lf 1319061) (lf 108858631127110) (lf 1319061) (lf 1319061)) (lf 120960038027460) (lf 3162411) (lf 6442876968)) (node (lf 125355869642914) (lf 17114587295) (lf 3195245) (lf 9371981929517390020684))) (node (node (node (lf 1335435) (lf 12349038696) (lf 1335435) (lf 1335435)) (lf 1387172460461703204) (lf 2097328) (lf 1026940568519524363)) (node (node (lf 1695889) (lf 101165136936982) (lf 1695889) (lf 1695889)) (lf 15235375299) (lf 1153061708849987774) (lf 15301640256)) (node (lf 981886983952621706) (lf 16040845519) (lf 3359031) (lf 125352379449384)) (node (lf 26940786647049) (lf 1859747) (lf 3219847) (lf 1103503963624030216))) (node (node (node (lf 9463472261) (lf 693629116385280008) (lf 9463472261) (lf 9463472261)) (lf 34638576050203) (lf 2023603) (lf 100067101294636)) (node (node (lf 11879587985) (lf 828759099465662500) (lf 11879587985) (lf 11879587985)) (lf 125357547602052) (lf 3293449) (lf 126457528238156)) (node (lf 10671579287) (lf 1728711) (lf 3547567) (lf 100062001020980)) (node (lf 26941055131661) (lf 134155788124324) (lf 11543085067) (lf 134699570495500))) (node (node (node (lf 1368199) (lf 891813890416492552) (lf 1368199) (lf 1368199)) (lf 35738356244535) (lf 7986798647) (lf 13690830900)) (node (node (lf 10000416900) (lf 891809488611885104) (lf 10000416900) (lf 10000416900)) (lf 57729796874249) (lf 3277079) (lf 17046683744)) (node (lf 11476967587) (lf 6510321755) (lf 3539285) (lf 139646433230900)) (node (lf 792728653582860428) (lf 57731273269289) (lf 15301640199) (lf 1103503964563554326)))) (node (node (node (node (lf 286739) (lf 1103512761596231716) (lf 286739) (lf 286739)) (lf 1466419) (lf 1958095) (lf 5637570571)) (node (node (lf 9887797121270128132100) (lf 76972793921548) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 175926223028256) (lf 2007261) (lf 112162668904506)) (node (lf 1319049) (lf 1695823) (lf 3309867) (lf 1026920777309929512)) (node (lf 56628540153895) (lf 1585320401457348688) (lf 3482023) (lf 1103463281693196296))) (node (node (node (lf 7158066364012550996100) (lf 134703462809670) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 34638307581975) (lf 974899) (lf 12482723880)) (node (node (lf 1302663) (lf 999900282681540634) (lf 1302663) (lf 1302663)) (lf 55531042021443) (lf 3195139) (lf 13690830920)) (node (lf 2214846487) (lf 1513254010252525640) (lf 3359035) (lf 94564442865708)) (node (lf 10920940892388331929636) (lf 59930430971973) (lf 3441021) (lf 1103466580496564236))) (node (node (node (lf 10000375941) (lf 6125057697579801018376) (lf 10000375941) (lf 10000375941)) (lf 11585104749883086422042) (lf 1108019663920054450) (lf 112161729380396)) (node (node (lf 1812127763) (lf 891802893152731172) (lf 1812127763) (lf 1812127763)) (lf 98531217785703672605851654) (lf 3244301) (lf 786516)) (node (lf 14966841503) (lf 1108007568218308758) (lf 3293511) (lf 102261024309300)) (node (lf 11068532859376786292748) (lf 131407143526599) (lf 12482723851) (lf 1103475377126588436))) (node (node (node (lf 1188989884648439812) (lf 7305793433487435923464) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 69823216705591) (lf 2023655) (lf 15301640244)) (node (node (lf 10256632915856606773254) (lf 104465953521726) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 120410416455883) (lf 3195163) (lf 15436021862)) (node (lf 15235113123) (lf 6241820749) (lf 3490139) (lf 100060390490166)) (node (lf 11879702699) (lf 66527500509225) (lf 15436177510) (lf 1103473178908606496)))) (node (node (node (node (lf 1138821) (lf 134701583564842) (lf 1138821) (lf 1138821)) (lf 3557187603) (lf 17114718383) (lf 100061195714571)) (node (node (lf 112711552835717) (lf 891794097059708948) (lf 112711552835717) (lf 112711552835717)) (lf 5033730115) (lf 14093884496544902529118) (lf 125356808634426)) (node (lf 1269787) (lf 7449747535) (lf 3211569) (lf 5637668904)) (node (lf 1035923583015338118) (lf 6913040483) (lf 3375481) (lf 1103472077786349576))) (node (node (node (lf 2483101701) (lf 828743704423596040) (lf 2483101701) (lf 2483101701)) (lf 105015777091735) (lf 811059) (lf 688168)) (node (node (lf 1695903) (lf 101165808025632) (lf 1695903) (lf 1695903)) (lf 55531042086981) (lf 3449251) (lf 15301640264)) (node (lf 4228112411) (lf 1794259) (lf 3522875) (lf 9371765739143089799212)) (node (lf 1342096881098178570) (lf 107598678076773038304280644) (lf 3359103) (lf 1103475376589717516))) (node (node (node (lf 13221798021) (lf 738665112659066888) (lf 13221798021) (lf 13221798021)) (lf 855787295844221098) (lf 958517) (lf 125355869110316)) (node (node (lf 12013756563) (lf 855785095410728998) (lf 12013756563) (lf 12013756563)) (lf 57729259987013) (lf 3244303) (lf 17046683732)) (node (lf 158336117121054) (lf 104576584816600607743361050) (lf 3391821) (lf 125351036977204)) (node (lf 103915728511147) (lf 1108016365720846534) (lf 13690830855) (lf 1103469879702585366))) (node (node (node (lf 79174032212100) (lf 891787498379329544) (lf 79174032212100) (lf 79174032212100)) (lf 140200551866551) (lf 1693419988264583272) (lf 12214337590)) (node (node (lf 12282224791) (lf 108864000032838) (lf 12282224791) (lf 12282224791)) (lf 14698520779) (lf 3211553) (lf 94562295316520)) (node (lf 29140078370853) (lf 69825498701915) (lf 3440993) (lf 981886979791339578)) (node (lf 11745452199) (lf 15973761194) (lf 1138808) (lf 134700912476192)))) (node (node (node (node (lf 1204359) (lf 134703463465030) (lf 1204359) (lf 1204359)) (lf 12282388627) (lf 2097390) (lf 1026922976333217803)) (node (node (lf 1187979) (lf 828752501456273430) (lf 1187979) (lf 1187979)) (lf 14161584323) (lf 140204310388927) (lf 13690830912)) (node (lf 120409073901723) (lf 13893198023) (lf 3424565) (lf 139646433132584)) (node (lf 57727112241189) (lf 15369789603) (lf 3473785) (lf 1103486371437723656))) (node (node (node (lf 4630618117) (lf 7305586267904576503816) (lf 4630618117) (lf 4630618117)) (lf 9076653869361651826838) (lf 2007267) (lf 15435874344)) (node (node (lf 10805715085) (lf 6494001601647080685604) (lf 10805715085) (lf 10805715085)) (lf 125907840311429) (lf 3178761) (lf 13690896460)) (node (lf 10805829787) (lf 14698569875) (lf 3408193) (lf 1026915279752134700)) (node (lf 12550758563) (lf 125909316706469) (lf 3539327) (lf 1103490769752735756))) (node (node (node (lf 319495) (lf 747672311913824264) (lf 319495) (lf 319495)) (lf 855786745484361882) (lf 8121147495) (lf 12214255668)) (node (node (lf 46732801122323) (lf 91266445082662) (lf 46732801122323) (lf 46732801122323)) (lf 57729259986953) (lf 3227925) (lf 139652607492186)) (node (lf 2885984291) (lf 999920078253867162) (lf 3342673) (lf 139646433132596)) (node (lf 103915728511141) (lf 57731273498697) (lf 14630469639) (lf 134702523662358))) (node (node (node (lf 352267) (lf 909801898499457032) (lf 352267) (lf 352267)) (lf 140200551833759) (lf 1007707) (lf 119858981978166)) (node (node (lf 12416376981) (lf 891817185193279550) (lf 12416376981) (lf 12416376981)) (lf 44535388921925) (lf 3162407) (lf 1144008871808172072)) (node (lf 88255274378863047984037892) (lf 14967070927) (lf 3424613) (lf 125351037042752)) (node (lf 16040452263) (lf 7315693613) (lf 112155286634507) (lf 134702523777060))))) (node (node (node (node (node (lf 286725) (lf 134701180911652) (lf 286725) (lf 286725)) (lf 11879702701) (lf 201218077802574) (lf 1026915279751708683)) (node (node (lf 1663115) (lf 101164465848332) (lf 1663115) (lf 1663115)) (lf 1144019320927797406) (lf 2105589) (lf 139650191573046)) (node (node (lf 12416360585) (lf 999907975907491910) (lf 12416360585) (lf 12416360585)) (lf 120960038027404) (lf 3195179) (lf 126450682724392)) (node (lf 125355399856260) (lf 1144036915530023070) (lf 3244397) (lf 1144039658134208596))) (node (node (node (lf 1335443) (lf 134703328395332) (lf 1335443) (lf 1335443)) (lf 1387172460461703188) (lf 1007735) (lf 1144039658134208523)) (node (node (lf 1302667) (lf 891795194960723990) (lf 1302667) (lf 1302667)) (lf 1613893) (lf 1153061708313116862) (lf 15435874368)) (node (lf 981886983751221386) (lf 1071978770998051014) (lf 3408183) (lf 1144039658134208552)) (node (lf 57727649128485) (lf 1876069) (lf 3375485) (lf 134699302060040))) (node (node (node (lf 10000343173) (lf 7305631303900850290696) (lf 10000343173) (lf 10000343173)) (lf 11585104751532957909034) (lf 1859795) (lf 102266124582956)) (node (node (lf 1204243) (lf 792723701350400036) (lf 1204243) (lf 1204243)) (lf 1026932878448541828) (lf 3326217) (lf 13691191372)) (node (lf 12819095707) (lf 1827015) (lf 3227973) (lf 1026920777309929524)) (node (lf 26941055082509) (lf 1892455) (lf 425991) (lf 1103469879568367636))) (node (node (node (lf 1630343) (lf 101164197216264) (lf 1630343) (lf 1630343)) (lf 69823350956091) (lf 17114783975) (lf 688180)) (node (node (lf 10256632915856606773254) (lf 891809490222497840) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1663051) (lf 3293463) (lf 126459138850916)) (node (lf 12013838499) (lf 6241869909) (lf 3359067) (lf 125352379449396)) (node (lf 846773498580123788) (lf 66527500738633) (lf 15301640203) (lf 134700241584150)))) (node (node (node (node (lf 548899) (lf 134702523793446) (lf 548899) (lf 548899)) (lf 3691421747) (lf 1958063) (lf 119852807651339)) (node (node (lf 95117487743109) (lf 891813891221798932) (lf 95117487743109) (lf 95117487743109)) (lf 175926222913568) (lf 2007229) (lf 12482936890)) (node (lf 1515681) (lf 5436465227) (lf 3326251) (lf 1035927976698888232)) (node (lf 10846928731713944436742) (lf 1585320401457348640) (lf 3391859) (lf 1103464381204840456))) (node (node (node (lf 1089541) (lf 16442523728) (lf 1089541) (lf 1089541)) (lf 11437512784544503578662) (lf 1007715) (lf 524328)) (node (node (lf 1433735) (lf 101165405372442) (lf 1433735) (lf 1433735)) (lf 46734412161093) (lf 3227907) (lf 688200)) (node (lf 4228128799) (lf 1513262256791076936) (lf 3391803) (lf 94566053478444)) (node (lf 10920940892388331913224) (lf 59930430971941) (lf 3473789) (lf 1103469879031496716))) (node (node (node (lf 11074117765) (lf 6493992579054663139336) (lf 11074117765) (lf 11074117765)) (lf 103916399583387) (lf 991349) (lf 11543412780)) (node (node (lf 10134659219) (lf 90166933454884) (lf 10134659219) (lf 10134659219)) (lf 12027736546106338197510) (lf 3293453) (lf 15301640276)) (node (lf 1318945) (lf 1794139) (lf 3342663) (lf 1026922976333217844)) (node (lf 11068532857727317475340) (lf 127008828350631) (lf 524299) (lf 134702523645972))) (node (node (node (lf 9740205152082650513412) (lf 882780299124572168) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 11732417495893935570974) (lf 16577781943) (lf 983092)) (node (node (lf 10671546515) (lf 107764488208452) (lf 10671546515) (lf 10671546515)) (lf 13893214411) (lf 3244315) (lf 139653412798566)) (node (lf 1351717) (lf 14832853197) (lf 3318163) (lf 9371981917422762115126)) (node (lf 11879702695) (lf 16040878283) (lf 983047) (lf 1103475377931894816)))) (node (node (node (node (lf 1204357) (lf 134701583761450) (lf 1204357) (lf 1204357)) (lf 3959873587) (lf 17114718439) (lf 918836583665713163)) (node (node (lf 774698310208405636) (lf 81370840432660) (lf 774698310208405636) (lf 774698310208405636)) (lf 5033746499) (lf 14093884496544902529086) (lf 12483231802)) (node (lf 50031738740763) (lf 5302214727) (lf 3309873) (lf 125351036977192)) (node (lf 1035927981531652230) (lf 15504023779) (lf 3408249) (lf 1103473177297993736))) (node (node (node (lf 4630585349) (lf 7305577260705321746440) (lf 4630585349) (lf 4630585349)) (lf 7010591510958326464662) (lf 679987) (lf 14630469672)) (node (node (lf 1695919) (lf 891800692518862880) (lf 1695919) (lf 1695919)) (lf 55531042021381) (lf 3514795) (lf 15435874376)) (node (lf 6375596059) (lf 1728707) (lf 3309887) (lf 837764096744439852)) (node (lf 11745468587) (lf 107598678076773038304280612) (lf 3383707) (lf 134702523580428))) (node (node (node (lf 1105927) (lf 6494001586253917896712) (lf 1105927) (lf 1105927)) (lf 855787295844221082) (lf 2007269) (lf 126455380754476)) (node (node (lf 14161240211) (lf 882796793409601574) (lf 14161240211) (lf 14161240211)) (lf 40136939708425) (lf 3260687) (lf 14630518874)) (node (lf 10805821584) (lf 121510733373595) (lf 3211601) (lf 126450682888244)) (node (lf 97318390292621) (lf 1108016365720846502) (lf 13690830859) (lf 1103472078725873686))) (node (node (node (lf 1138699) (lf 8191246156226359771144) (lf 1138699) (lf 1138699)) (lf 140200551866543) (lf 206716307161204) (lf 12214403126)) (node (node (lf 1499287) (lf 12348883024) (lf 1499287) (lf 1499287)) (lf 14698504387) (lf 3244321) (lf 94563637493800)) (node (lf 55528357437477) (lf 69825498701903) (lf 3490145) (lf 9371927876426256826426)) (node (lf 12819226795) (lf 15973564586) (lf 17046683655) (lf 134700912672800)))) (node (node (node (node (lf 1335431) (lf 134703731900490) (lf 1335431) (lf 1335431)) (lf 12550824099) (lf 17181819056) (lf 9060384840)) (node (node (lf 1187975) (lf 738672809240461334) (lf 1187975) (lf 1187975)) (lf 15235326147) (lf 140203773386943) (lf 688192)) (node (lf 120409073868947) (lf 14966972619) (lf 3473717) (lf 1144034160575987752)) (node (lf 26940786663433) (lf 1892579) (lf 3506553) (lf 1103489669972656136))) (node (node (node (lf 2483200005) (lf 675614716265152520) (lf 2483200005) (lf 2483200005)) (lf 9076653868811560468630) (lf 2007251) (lf 983080)) (node (node (lf 11879456909) (lf 828753601907441700) (lf 11879456909) (lf 11879456909)) (lf 125358017388738) (lf 3211529) (lf 119860458373196)) (node (lf 10805829783) (lf 12544308438262509879364) (lf 3440961) (lf 1026915281094344748)) (node (lf 6862972516324592599178) (lf 134155788370116) (lf 9060483083) (lf 1103492968776024076))) (node (node (node (lf 581639) (lf 828759097586614280) (lf 581639) (lf 581639)) (lf 12685107373) (lf 8121147447) (lf 12482723892)) (node (node (lf 46732801122309) (lf 101166479114282) (lf 46732801122309) (lf 46732801122309)) (lf 57729796874309) (lf 3162391) (lf 15301640288)) (node (lf 6644080675) (lf 999920078253801626) (lf 3391829) (lf 119853210615860)) (node (lf 97318390243469) (lf 57731273498665) (lf 14630469643) (lf 1103486372377247766))) (node (node (node (lf 614411) (lf 74773770665992) (lf 614411) (lf 614411)) (lf 860289795624386718) (lf 1007675) (lf 12214599734)) (node (node (lf 1237129) (lf 891820483728162884) (lf 1237129) (lf 1237129)) (lf 44535388872717) (lf 3260711) (lf 100059182432296)) (node (lf 125905692565667) (lf 17114587355) (lf 3457381) (lf 112156629106752)) (node (lf 16040583343) (lf 7315497005) (lf 5637472267) (lf 1103486373316771876))))) (node (node (node (node (node (lf 286731) (lf 1103503965503078436) (lf 286731) (lf 286731)) (lf 11879686289) (lf 1958119) (lf 100059182432267)) (node (node (lf 1206988890263601156) (lf 891789697402585100) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 35738356162593) (lf 2105565) (lf 12482773050)) (node (lf 1220745) (lf 990904631520952460) (lf 3244331) (lf 8053489704)) (node (lf 125355869642884) (lf 53332690051105) (lf 3285391) (lf 1144039658134372452))) (node (node (node (lf 1597587) (lf 134703328591940) (lf 1597587) (lf 1597587)) (lf 1387172460461588500) (lf 974947) (lf 11543085096)) (node (node (lf 1433739) (lf 891795196571336726) (lf 1433739) (lf 1433739)) (lf 46734143692867) (lf 2105599) (lf 983104)) (node (lf 1302559) (lf 53331750412361) (lf 3424567) (lf 819749693805723692)) (node (lf 57727112224777) (lf 59930162520133) (lf 3391869) (lf 1103463281961631756))) (node (node (node (lf 11074084997) (lf 720650712538939400) (lf 11074084997) (lf 11074084997)) (lf 11585104751532957909018) (lf 1859763) (lf 11543248940)) (node (node (lf 1543675923) (lf 101166076461092) (lf 1543675923) (lf 1543675923)) (lf 125358017388676) (lf 3178765) (lf 139651667968076)) (node (lf 14966579355) (lf 2023647) (lf 3162439) (lf 1144014369366392884)) (node (lf 59926672416805) (lf 57731273252903) (lf 425995) (lf 1103472078591655956))) (node (node (node (lf 1122313) (lf 101164197412872) (lf 1122313) (lf 1122313)) (lf 69823350956087) (lf 2089207) (lf 14630469684)) (node (node (lf 1252017190627065862) (lf 96764003221552) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 99739700883462732043010058) (lf 3326231) (lf 15301804132)) (node (lf 15235063971) (lf 6510321749) (lf 3391835) (lf 1144039658134208564)) (node (lf 846771849111306380) (lf 66527500738601) (lf 15301959780) (lf 1103472078994309146)))) (node (node (node (node (lf 77978150488493595035746308) (lf 134701315129382) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 3959857203) (lf 17114718439) (lf 125351036878859)) (node (node (lf 112709673787525) (lf 101165002719252) (lf 112709673787525) (lf 112709673787525)) (lf 1597507) (lf 1810621) (lf 119859250413626)) (node (lf 1515657) (lf 5436465223) (lf 3391789) (lf 1144014369366392872)) (node (lf 10847144904496058220550) (lf 1585320401323032608) (lf 3506547) (lf 1103466580228128776))) (node (node (node (lf 872488965) (lf 630578719991365640) (lf 872488965) (lf 872488965)) (lf 11437512784544503578646) (lf 1007667) (lf 589864)) (node (node (lf 1695879) (lf 891797393983979546) (lf 1695879) (lf 1695879)) (lf 55531042054213) (lf 3252619) (lf 14630469704)) (node (lf 6375612447) (lf 1728595) (lf 3440955) (lf 1144008871808237612)) (node (lf 1400875) (lf 57731139018789) (lf 3506557) (lf 1103472078054785036))) (node (node (node (lf 13221601413) (lf 828752500516749320) (lf 13221601413) (lf 13221601413)) (lf 105015911211163) (lf 958565) (lf 119858310889516)) (node (node (lf 12013707411) (lf 828759099599880230) (lf 12013707411) (lf 12013707411)) (lf 1035941177349128326) (lf 3162383) (lf 15435874388)) (node (lf 53330676293663) (lf 104576584825608357357961290) (lf 3195211) (lf 4832362548)) (node (lf 11068532859376786243596) (lf 131407143297191) (lf 589831) (lf 134700107366420))) (node (node (node (lf 9740205152082650513412) (lf 882780300735184904) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 105015911309487) (lf 2023607) (lf 17046683700)) (node (node (lf 12282159251) (lf 107764488405060) (lf 12282159251) (lf 12282159251)) (lf 120410282221763) (lf 3277083) (lf 17046683768)) (node (lf 55528088969251) (lf 1826911) (lf 3342687) (lf 1026922976333332538)) (node (lf 12819243183) (lf 16040681643) (lf 1106040) (lf 134702523744288)))) (node (node (node (node (lf 1335429) (lf 134702926594110) (lf 1335429) (lf 1335429)) (lf 12550856883) (lf 17114718415) (lf 102260219002891)) (node (node (lf 918813498284261508) (lf 828747003898052630) (lf 918813498284261508) (lf 918813498284261508)) (lf 13356277955) (lf 14093884496544902398014) (lf 139650460008506)) (node (lf 10404224882845061103626) (lf 6375989323) (lf 3375413) (lf 112155823800360)) (node (lf 26940786663461) (lf 1876195) (lf 3424633) (lf 1103475376321282056))) (node (node (node (lf 1409392645) (lf 666607517010395144) (lf 1409392645) (lf 1409392645)) (lf 9076653869361651925142) (lf 111830139851395718072385586) (lf 786472)) (node (node (lf 7600842271574581133446) (lf 891800694129475616) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 97926681079912863791333380) (lf 3547567) (lf 983112)) (node (lf 4228112407) (lf 1728659) (lf 3350935) (lf 94562832351276)) (node (lf 11611234467) (lf 107598678058756990325784612) (lf 3408255) (lf 1103486371706159116))) (node (node (node (lf 73735) (lf 828753600028393480) (lf 73735) (lf 73735)) (lf 855787295844155546) (lf 2023543) (lf 11543707692)) (node (node (lf 7748434236364146507923) (lf 891803991053746214) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 57729796874311) (lf 3293455) (lf 125358956118106)) (node (lf 1335331) (lf 122610245001371) (lf 3244369) (lf 6443139124)) (node (lf 103915460059301) (lf 1108012517094375590) (lf 688139) (lf 1103473178237517846))) (node (node (node (lf 106507) (lf 891787499989942280) (lf 106507) (lf 106507)) (lf 140200551866527) (lf 206716307144808) (lf 112162400469046)) (node (node (lf 12282159251) (lf 122058139566174) (lf 12282159251) (lf 12282159251)) (lf 8043708269824413548682) (lf 3277089) (lf 94564442800168)) (node (lf 55528894308389) (lf 69825498701855) (lf 3514795) (lf 1026922976333529146)) (node (lf 16040452267) (lf 15168258218) (lf 3489988619) (lf 1103473179177041956)))) (node (node (node (node (lf 1597575) (lf 16443179088) (lf 1597575) (lf 1597575)) (lf 12550824083) (lf 1949872) (lf 1026932871938015243)) (node (node (lf 1302673) (lf 882806692101259286) (lf 1302673) (lf 1302673)) (lf 13624729795) (lf 1153061708850118878) (lf 14630469696)) (node (lf 837756402512576650) (lf 16040714443) (lf 3506485) (lf 125351037239336)) (node (lf 57727649128487) (lf 15504007363) (lf 3539321) (lf 1103490769484300296))) (node (node (node (lf 4630683653) (lf 675614717875765256) (lf 4630683653) (lf 4630683653)) (lf 1515702) (lf 2007219) (lf 17046683688)) (node (node (lf 10805715081) (lf 747687703466000420) (lf 10805715081) (lf 10805715081)) (lf 112163408068740) (lf 3227913) (lf 13690994764)) (node (lf 12819112095) (lf 12544308438262509879316) (lf 3506497) (lf 9371972904725949218860)) (node (lf 1417261) (lf 134155788370084) (lf 1138728) (lf 134699570298892))) (node (node (node (lf 1122439) (lf 792708308187611144) (lf 1122439) (lf 1122439)) (lf 12685099180) (lf 8523800679) (lf 524340)) (node (node (lf 1243022085866012676) (lf 891806190077001770) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 44535120437257) (lf 3211543) (lf 15435874400)) (node (lf 2886000675) (lf 990912328639266970) (lf 3424597) (lf 1144034160575987764)) (node (lf 103915728511117) (lf 66527500755017) (lf 1106016) (lf 1103489670912180246))) (node (node (node (lf 1155211) (lf 999873891047030792) (lf 1155211) (lf 1155211)) (lf 1144019321196298414) (lf 1007725) (lf 125356540198966)) (node (node (lf 1515671) (lf 891820485338775620) (lf 1515671) (lf 1515671)) (lf 100344827939107644646129676) (lf 3309863) (lf 4295393320)) (node (lf 125905692565637) (lf 14967070879) (lf 3506533) (lf 112158239719488)) (node (lf 1450033) (lf 1639370194458083372) (lf 119852807553035) (lf 1103489671851704356))))) (node (node (node (node (node (lf 548875) (lf 134701181108260) (lf 548875) (lf 548875)) (lf 97318457409680) (lf 2089199) (lf 102258474123275)) (node (node (lf 1207006482449645572) (lf 891789699013197836) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 175926223028272) (lf 2105533) (lf 12482838586)) (node (lf 1515669) (lf 120960037978252) (lf 3260715) (lf 139646432870440)) (node (lf 1368103) (lf 53332689952801) (lf 3342703) (lf 1103458883646619656))) (node (node (node (lf 1597603) (lf 134703462613062) (lf 1597603) (lf 1597603)) (lf 1499191) (lf 974931) (lf 426024)) (node (node (lf 1695883) (lf 82470352060438) (lf 1695883) (lf 1695883)) (lf 55530236715075) (lf 3162371) (lf 17046683712)) (node (lf 2214846491) (lf 53331750395977) (lf 3522871) (lf 94562295382060)) (node (lf 57727649128457) (lf 59930162520101) (lf 3416479) (lf 1103464381473275916))) (node (node (node (lf 13221568645) (lf 720650714149552136) (lf 13221568645) (lf 13221568645)) (lf 11585104751532957843482) (lf 1728691) (lf 11543314476)) (node (node (lf 1812111379) (lf 891802891542118436) (lf 1812111379) (lf 1812111379)) (lf 56629748359235) (lf 3195149) (lf 14630469716)) (node (lf 14966579351) (lf 2023623) (lf 3227975) (lf 102259413696564)) (node (lf 11068262641749675245580) (lf 108203214782563847118798918) (lf 12214255627) (lf 1103473178103300116))) (node (node (node (lf 1188972292462395396) (lf 855758702970912776) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 69823350956063) (lf 17114783927) (lf 786484)) (node (node (lf 1252030385236402182) (lf 891817192172601406) (lf 1252030385236402182) (lf 1252030385236402182)) (lf 12175202411205714526218) (lf 3162395) (lf 139653278580836)) (node (lf 11476983971) (lf 6510321741) (lf 3440987) (lf 837769592691966006)) (node (lf 846773498580074636) (lf 57731139051561) (lf 15435874315) (lf 1103472079396962336)))) (node (node (node (node (lf 1106053) (lf 134702523826218) (lf 1106053) (lf 1106053)) (lf 3557187619) (lf 17114718415) (lf 139646432870411)) (node (node (lf 112711552868493) (lf 891794095449096212) (lf 112711552868493) (lf 112711552868493)) (lf 4765294659) (lf 140753864720572) (lf 12483035194)) (node (lf 828750302433935496) (lf 6376005711) (lf 3178801) (lf 102260219002920)) (node (lf 819750800901554310) (lf 1859683) (lf 3252619) (lf 1103469878763061256))) (node (node (node (lf 1409359877) (lf 630578721601978376) (lf 1409359877) (lf 1409359877)) (lf 105015777091751) (lf 811091) (lf 13690830888)) (node (node (lf 1433759) (lf 738678306798600224) (lf 1433759) (lf 1433759)) (lf 55530236715013) (lf 3318163) (lf 786504)) (node (lf 2080595991) (lf 6107603027) (lf 3506491) (lf 8412535047308448284716)) (node (lf 10994520700901422022666) (lf 59930162274341) (lf 3539325) (lf 1103473177566429196))) (node (node (node (lf 11074183301) (lf 738665111048454152) (lf 11074183301) (lf 11074183301)) (lf 102816351084699) (lf 958549) (lf 11543511084)) (node (node (lf 10403111059) (lf 792724800862027814) (lf 10403111059) (lf 10403111059)) (lf 44535120453701) (lf 3211535) (lf 983124)) (node (lf 158333969637406) (lf 104576584825608357357961242) (lf 3244363) (lf 6442975284)) (node (lf 97318390292645) (lf 135805189808295) (lf 1105992) (lf 1103466581167652886))) (node (node (node (lf 9731907717) (lf 7453376393276635529224) (lf 9731907717) (lf 9731907717)) (lf 105015911309471) (lf 1693419988264583272) (lf 102266795671606)) (node (node (lf 1237139) (lf 108863999836230) (lf 1237139) (lf 1237139)) (lf 13758980291) (lf 3178785) (lf 819749693805658152)) (node (lf 55528894275619) (lf 53332690034767) (lf 3408225) (lf 102261024522298)) (node (lf 16040468655) (lf 15973761226) (lf 983051) (lf 1103486373048336416)))) (node (node (node (node (lf 1597573) (lf 134703329247300) (lf 1597573) (lf 1597573)) (lf 12282388643) (lf 17248936113) (lf 981886979388424203)) (node (node (lf 1216014782356865030) (lf 720658410730946582) (lf 1216014782356865030) (lf 1216014782356865030)) (lf 13624713411) (lf 14093884496544365527102) (lf 589888)) (node (lf 10404368998033136959498) (lf 7449862223) (lf 3391797) (lf 6443139112)) (node (lf 22542605918217) (lf 15369789635) (lf 3449251) (lf 134702523547656))) (node (node (node (lf 2483134469) (lf 666607518621007880) (lf 2483134469) (lf 2483134469)) (lf 9076626847213796245654) (lf 2023669) (lf 15301640232)) (node (node (lf 9731940489) (lf 87967910199328) (lf 9731940489) (lf 9731940489)) (lf 125907840311491) (lf 3383707) (lf 17046683720)) (node (lf 6375596055) (lf 14698569923) (lf 3375425) (lf 1026915279751872556)) (node (lf 12550774955) (lf 107598678076773038304034852) (lf 3441023) (lf 1103489670241091596))) (node (node (node (lf 188423) (lf 747672310303211528) (lf 188423) (lf 188423)) (lf 846779546229620890) (lf 8523817079) (lf 139649520484396)) (node (node (lf 1220629) (lf 891803992664358950) (lf 1220629) (lf 1220629)) (lf 44535120453641) (lf 3178773) (lf 14630715482)) (node (lf 2617548835) (lf 999920078253867210) (lf 3260753) (lf 8053751860)) (node (lf 95119232770189) (lf 66527500755045) (lf 1138772) (lf 1103475377260806166))) (node (node (node (lf 221195) (lf 909801896888844296) (lf 221195) (lf 221195)) (lf 140200551833775) (lf 1040507) (lf 12214501430)) (node (node (lf 12282224791) (lf 130854232637544) (lf 12282224791) (lf 12282224791)) (lf 1679437) (lf 3195173) (lf 94566053412904)) (node (lf 55528894341157) (lf 12913153249393756454942) (lf 3391845) (lf 1144016568390189114)) (node (lf 12819226791) (lf 7315693645) (lf 100059182333963) (lf 1103475378200330276)))) (node (node (node (node (lf 1204363) (lf 16443179112) (lf 1204363) (lf 1204363)) (lf 29140480991253) (lf 17181819056) (lf 125351037141003)) (node (node (lf 1433745) (lf 999900282413105174) (lf 1433745) (lf 1433745)) (lf 15235342531) (lf 1153061708850118846) (lf 786496)) (node (lf 981871590588432522) (lf 16040714439) (lf 3522869) (lf 8053850152)) (node (lf 57727112241161) (lf 1859779) (lf 3187075) (lf 134699301863432))) (node (node (node (lf 4630814725) (lf 7305604282303086018568) (lf 4630814725) (lf 4630814725)) (lf 1531963) (lf 2023651) (lf 11543150636)) (node (node (lf 11879456905) (lf 747687705076613156) (lf 11879456905) (lf 11879456905)) (lf 1026932878448541828) (lf 3260681) (lf 125358016593996)) (node (lf 14966595743) (lf 102762974726246480931749908) (lf 3522881) (lf 100061195714612)) (node (lf 26941055131685) (lf 1099004218327990436) (lf 11543085063) (lf 1103503963892465676))) (node (node (node (lf 1237127) (lf 882806691161735176) (lf 1237127) (lf 1237127)) (lf 1564735) (lf 8523800631) (lf 589876)) (node (node (lf 1243039678052057092) (lf 101166881767472) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 57729259970569) (lf 3227927) (lf 983136)) (node (lf 11208532131) (lf 1810525) (lf 3490133) (lf 125351037239348)) (node (lf 846773498580123812) (lf 66527500754985) (lf 1138784) (lf 1103492969447112726))) (node (node (node (lf 1269899) (lf 738667310071709708) (lf 1269899) (lf 1269899)) (lf 1144019321196298398) (lf 893021) (lf 126456051843126)) (node (node (lf 12416458901) (lf 107759119499332) (lf 12416458901) (lf 12416458901)) (lf 112713566560397) (lf 3457321) (lf 4832264232)) (node (lf 94569074278532) (lf 17114587343) (lf 3457383) (lf 6443139136)) (node (lf 35737416605737) (lf 1957999) (lf 837764092583575563) (lf 1103490771363348516))))))
set_option maxRecDepth 524288 in
private def p15017 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x256e11085170a720a1a2d3c5a709710a5614a82bc92a3121c21045098a1214a249ec5291306045a2d7c5af04f5244628281b08b670c7c14a82cc8b5f07ec24e45ad88ca12722d5c035010913864a484e112b516a606481270992131426f84e701c60454113823f04f5169e26d80e48b470a5416045a18992137c294459f82b2080610081b085330a6c14c8448847311b411d42338466110411c418580b2061224ac477092906be03c81ae80070c3c001459780ea25e22c7c1291321039609480e48b1b01d44a8458988f616ca2c3c4770b45161623b893c80cf0154033406d80aa01b2034c05500d10d3623c834c876b11341da411580ee04520c5c0590315022603a8088836301e40d8411780ee045a164c05b0591021603a808485cf01ec17342cb80b60b2a0c6c0590319039e02b80e681c7015c07142e580f60b92043c075010d088e2288222844b1144112433f889e0cfa19ec44f067908862288220892311dc248424388f6090a1a8c47906a10d3e23c834e8aeb11e4488424988f60922123c47b048d091623d824488eb112c23a433b889e0cea249c4770925125e23b8496876f11341db43b1889a0ec21d9c44d076514962cb85248aa3169c2c645418b4e1542286c5a70a1900362c7800c89b3163c26c44cd8b3e1332253c59f094d14fe2a0853e8a631504298451f8a82147a2b9c5750ae515a62ba85688abf15d42af457f8b1215fa2bdc5890af514d629a85868adb14d42b645598a6a156227ac58509e90ff62d083fc8953168425444f78b4213da240c5af090116962d684808b1b169424045838b5612022c0c5a9090110d62c6843487fb16041fe44ab8b060ff2006c4ab001912a6254800c894f129c006494980b225224adc0c900ae256a4cac12713292586228896085eb020c17a43bd88a60ef20c7c061031d06460308190832701840c941bb810206ea166c0630599025603e8094812701f404943bb88a60eea1e0c45307810efe22983be80e30174038490b80fe242a08fc07f023d047603f811c824701fc0914919808a24624cbc1bd02fd265603b80c70229264e1cf80288ad70e0c283c33106b9128e25284a289db141c27645338ad614ca273c59f09cd264606280e2827704ec05a498f804e0b0a269c05d008a01c204bc4d3012d25d602c8974931b19bc132868493170c7c1a4454d8b4215324c4c08103d202d24c3c205016904c60988077130d00061148000930f032411480e892a300b40444505897a14122c5c30b00aa0a4c16b82c880d701ac04b44d181761082035c4d1097a01aa27ec09d015e081a072c05501c913362668096830b06140c644c18b4e162c21a432b84c61a0a004c055032e00c40334003870e0caa000c055000215ac27e818b0012000c4a8400180aa13042718000930b01540734975819204bc03c8241045204544ba898389be13aa4aac00d012e255425445438b1e150a4c0c16103c5152e29a854a92ff05840bf44cf899e025a145c969051525f605d820692f71a84131869092f30154042806912ef12f426449758192038a0d7c241035d25ce03c81ae92cb112c4b2497183fe0a2a4b7c263050d25b62da852b8b4e14aa284c4df09e5141e2c28506899714242b584ca92d702ec0ed820692d3165429d447188e2259e24085930b4e169227fc58909fd12ce259855e92cb115c23845658b4e15922cac5970b29135626a80968ab7169c2ad496388a208341114961841a08822d9c21304d209122d8c5b30b62250a4aec0b712b914062cf8500897b163c25e450f80b2066c287452980ae0392074c05701d114462d985288a071144110894108e1080628185110401143e0178066898f168426344b78a1e080224ac4b70929257e2d0850292bb01f44ae454789a2025a289c58f0a8d12be25782008003019c00080e28a23168428844ad895a025a26fc58f09bd12b626f858f09a103a604b84d1095a137c07444af895e144a26dc59f09b525760208092928f025c4a384b8929b161427644f9929a13e24adc12f01c525662cf84f889d3168427445458b3e15124abc09709d225562d084ce92a704f414044fb812e134425684df01c91386270858509f525460718067129f136c4a6c59f0971252e25784fc830b13f404b84af09a906060c080150309048603f8120929305740c5450f812e143c4a3c59f0999168e22b8493121e11ba293c017004e05fa25bc5b1096e09fe2d1848084fb09fc057827c896b12d42934923924614a2259c4b30b35251607982369287115c49d4937926e14a24a0c5930a2f169c28b44b18b2a12c429d8286927f07f41434921924200a249ec45f092914862d98520927711dc24a49398b62248e2d985148a331204491851888e7112c239455d8b2e15722b1c563126f16cc2c849358182081a499c4b10a4a08b2498c5970a3124be1b582f1060124b61c485718b2a165c2b8492b88be0994115492982c6058412b4917853a245a493c25b04ad24962c284e08af312042bc89238b2e16a2490c16302ca112248fc419084207bc48ec3210169246e05781529233017405f8070922f020c18c82f4922b120414385a50b4e14e2489c44b08e20ecc2c985778b4e15da488c361069d243e2c8890d8b6616c2485c0d3023d242622583e908e9241e225845b08e5241623d821304c2090a237c44b08dd) (q (ReplayFast.packedGroup 6 0x4c4031806100be026c46a88a311c202a6062884a813720dc098806300c20b84056815109e612f404d850f11ad026e03188e280a707f441b813100c6018402f80530996177446a88a3115a053c08a823f00be018c451802f10fa017c03188a300c2235405580a901360024463820703b607a40de888511ba02144ba85a911f1053e09480c5005e13ac27384bd09b2137c00480dd1356163c105814e899720dc09885dd003202a408e823f00be018c451806111aa00bc007801b10fa0024463817f037a076c0e788850996237243ec0c50b4d212e2d3850e90870dac18145dd815a1772072c0c501c91356031800f003613543ff48398156026c103483780ba018c02f88390262218408588430252031429484df09e621c40a880ad870e02b241ac035010d20ce06f84d909d520c601a89988adb018c02e856d10d221c416d88748adb0b4443682cf10f50b4616a82d086ef0ddc2b684e4826304c408388331062212c02e8834906720c402e82d705aa20da418c0631066041c09844b3896611d2098c05d10fa04c443182d911e504c643e805d05ae04c4418487d80c604c4445487988de2504111418b832e062a439c3c912c921be1b18a0c90670174419888f05c22242435c5a700110b46168886a90cf0e4c1de485d90ba2162420c2d311fd20fe28b82248263006400780e0815b018c02e80ad0262218417088f08b1b114c2474131826202b4193810705c2018c030805f001e006c46b88a51122042c06288b501ca137449284c7097e002428788c911c605fc0de81db0b1a221a256c45709210b9617883ee845308a42564131815a0174031887302620c94083810b1066210c02e806300be20e409480c509f504c602e806300f601dc437883f06aa26c2056c2d705aa0c9419380ad0152018402e887d10ca20f442c82e50706129420c89b109362104098886685cb0b5416b805d020e20dc41e887d05ca042c42342e582520d2c062850b0a52210426e83550a9a0b9443c4a2b84c6250a172c29305c926c605489b09453164c513c51704412666043899901bd2896031805d10c20b54432483d80c6017c02e883d05aa20e2423c06300ba211c16a884294470bdc161490386c2125243ec06300ba21f448182e110e521f616b82d510f9256e105895a917b146c11048a784be08ea42ec19510b9224e16c88a690970b64449419d833a212a427c06100ba288c51288bd033e213a512c06100ba06640d288569447018402e887b11b2065c46548c18336065c4604a2187260f52505c48b1415253e4a780e6859b0c7c16649af85fe0a5c17a493d88ce127a29ac33305421122174c36b05d226ba285c12f019224f205bc0b700e1100e0d8850b0a6a100a231c40d08c6127250fc46d08912876079846d1435158621384290ac1286e1988357053a0d2250cc2f10609285e1c983ba93df0ef41dd805113dd28561b083710699236e1fc817303fe073228cc4510a31070646d88830382237a2d2c5a50715284e21a8a118abe0cea010c2230a3e1674239401180fa004404080210306079228dc57b0a35146628c8960941f164c28b8960941b0cbc19e4561867a088c28f8560941713540f24a098b0615ec1d84a0787261122502c1e51407004401081829403020c04089a2845b116c1164933926616da4fcc51f13f108b61168473096b12d42ce49ff810601fc2834977805a01a44bb858c939327242c049eb93d60cea4fec407083d27ee225846f0b2615dc2a8842b076527e62ce846e93ef07c40b3819093eb07ac4f9c15f0321129e02c8157094d0306060813d016925ce060813f016907a60f481cf0b6305840dd43c98b62164214fc343053e12741e482cc8997057404284cb12e5045609780c9022916962b985a489f7015c27d431980a200a20dfc159037e06c214ec319053912b609484ad01cd27c6498853a858b0a8c19d429d853a0b3215dc2bb002e0b124f7c297057927b6105851f044127ae2af85a4885f156c2bb83b1085e0cea17ec36905620bf24f4c263048d277e1b58457072a0bc41ab89df07dd279e1ff849093cb03cc4f1c46d06912786236823493bf0ffc1b6849093bb082c132822c93b711b4079823493b306dc49349d786da0d624eac39507dd274e12f825293a30dac1788356939f0e6401449cd890e10624e5c55f0b3611ca4e4c55d0679271e22b8472938b164c23949c386620d624c3c203130d144e1b185129383104405a49bf92d20a224dec1b707e126ee0db82509373101c24f494b841a09222b3c96708e515262b385478b2a11ca289c32f06a1001602c85490a26252c2a38005031902e603e80b9016926de2468300936b0dac1ae49b3809a0252299c03500ae02142c784c589b6131226ac45303050a161cd83ee84d70a1426a853304d526c600c811e935f0de41988356935b0504067811c935704d411480e289c704e408e408980720bec04440d3823a04840698356895f12bc27149a9837e167a4c9c3a11325269e233849c89f30b641e2806d09f206320c5c157001213e40c549a5872a0eea4d1c40707e504ee02f813a93430a0c10a8256923b052448e499f881202d24cec051057913c60a88087098e13c248ec1fb1239266e1ca83f4933313642644991841a090a4c1c5a700cd25e64b08923048513be17d8086829f135c27780dd029e) (ReplayFast.packedGroup 6 0x287e1988a1e8ad715ac1ad44ef816613ba42dc395077a216c51fc051077513be0508206807300e42774a3d852e00a22c7c44b0b1d25161b884988b2f11442cb41f781e625144f081f7032128ee22f89dc9473098c1444a3593a627c44b048c1872a27541fa8161146922ee166841c90ab10144ea484d90aa213446088ba835305c40d44a3782e2258238dc719006a1c6a430c2d505c221823abc46d0ead28d61fa840b0375216e1ca83f512fe0ef22b3c44b0ed6159a10cc2170431215642a885a8433086401441f983f2064200ec457003928ce213833a90ab06840ca8854866b11b419a821908911bfe1ee86fe94630db424c494588da2512517c20d106d08ce0798232919b098c121485b919a230442d49a781ee278a41ec96104c620f23b3c20d04161d9a2d0ca0f12c912662d084ac867f1264224421f843e0cfa49bc46907a522f60bb89a690af07b4141449f84ca0a1a139c2730822127a1e4c8bd07650d3e19785930b2215944868937069d0e7622b83c886670ccc1ce8856944b12945124a2d894a127a514c4a51279236622d88d8944b103420c46f982ee1be43964a19855a00d2508c2e30601143e225850e941b0ccc2244a07854600d224bc5510b6a125a4f6c40f083127ae1c983be9397116c4e58034925b24b42394575865e15d211cc0f3047122de22988b693a707fc14349cf843609423b5c45708b611643b54509889614224e2c25304aa020410d49bf80fe020412a421b8436087401444d988a61362010c457004126c60b882209357116c44349a792ca268648985930862289a45ec4291179224e1fc88928deb05dc0ba86f493330dc4272489382ee224a4cbc17702ea1bda4c1c6df06c21b5a4bac66706c219924b3c3270711256e34e83610d3d11c6225847092971114128478188ae11643c0471d82e21c724a0c6db06ce1afa49fc3670d3124e633383670cc124de4a1811113a5224e2288892924707fc48a48fd91fa1b1a258c4b108dd23fe496896491fb0d8436448fb84ca256a47cc3f90aa12396508857c8de305dc0ba86f0910b009444248e3855a0cea470c051058123761b186d891b3082c26089c491ab0d8c1b286d2910b047c44282548df305d437c48cb86ca19ea464c3c1077a0ae44e748c784be24fa452c3ff114922de2368a06916b113c4f5487790ee241a459c3650d3d22b61b28666914b07f420e48a384160882072c027002e0392449c9ed09010a860fe842081cb0a8414b80e49123224435c83670d9122461b483650d79223e22c88869117082c445456183fa077a19ec5610679222e0b58220911311dc22b888788a2159a442c11f1341126e24d84a091030854137825090ff249c1288143023d21f62bc83b290ef082c514486b894e172242bc469089107460e8841e909f02c4141484b884e24ea423c4650891151e29684570a8d211613285ba8927117c1328492907b248c4c8483b84c6259449b8990850302c4140454988ae152441645a18b4216da41cc9390925033e0a080cf023d0cf623985930a2e156c19e438d8ae60e3241bca2908e920be1378234905b0cbc50a4563865e285422b85628eaf0cd4224474584be21ca07ac44301ea035230dc37110e517761ff84188b9f005c0c145638ac611ba2b8c57108e90f261e484728b7726fc48345a9857205f41df45a18b2a25922cbc44b089e1d5a2c7c4770aa2164c4b2456d8b2611ba004c0090b9d14a6004861a867b0cf421982228a1f11dc22b85668a13259c23a44fb88ae116c3a2429f868e0a7a27cc19f09f10b4616c82d089e30dac50c40c183da0302275c02d0b2d05fe0a2817e831b05140c644e584ca1612265c0570b1d118e2528462816f010405b44a780ee01e44a541f5864207d405a449b88820942248c17703950c4e011801303050b2e1ca83bc858f0c840a4849b07050af61bd89c2809f013c070429385ae026a140c281134e09ea0bfc31b06aa0e0a098c13102fe18fc0ba865082ff05c40b986688263189431b81770c4d02b623483d0812706dc0ef405f809a024a029c3f707610026004805300be017441e883a80a7014c004805f05ae224a01ac363065e0cea00ec491121e11ca007c03509e10026029813109960024007801d061a042c0628847025202b42dd84fa810b12c423a401d82160314030805d10ee215c4228313052604a429484e50a960b2c1e2887a801f021400e800f057a021400484cb021604c4062805d05ee0bfc16384a7108a04a40bf44a7826200d400484cb0216211c09480ad09e10b1e004805300ba20b416a882e831b0d5408f417f8b4220d20abc12909f503960bf83be8153054409480c50a1102162b6800980a60b6416b81310996042c03081570012236404282d7005e03144278982810b02a416b82d911ca076c41c400985ae0b640048889005e003c00d80e509ba131c4cb808480130b6416b802f018a01840c688d90012232a0c6c2d700c22204435887e82af0b5c16c88b68013055c0cb8075001212e44ac84a7058e063226cc4a5091d132e02e84cb144a218a265c05305b20b5c479414f825204560628528815704b40a84053906e018c02988f105c223ba029c10b00a5026e04d82dd05be240204dc8fb05c223f2029c83700a6018c45a82e11165014e41b806300be014c04d812911460b84452409b906e))) (q (ReplayFast.packedGroup 6 0x25dc3d887a5005e244403440eb8a0206c2070c4eb0f59000e044845303b61ff4026800301870a5c17f40038112076c3fe804d0fce007c1018801000601a401780e10f89000e18584b9098615142ac80030652201417b834301861ffc2c5880707860f140c887f48113080c0de8033011203b40ed880305ba01a425e84c30aaa040407588008203076c03484b909ce200c0e987f7003e080c2a585590006201418d8101024e0bdc048832901c2063418887c50fca20244ca82c704821fea093c127100d04061a5835502021f92093c2f5122e009c14687ff0e86064418682c9078a1fd2080c12709d21f14077c04901c103b60de8203011200cc151801f09120c1c06587bd0f5a0b740e7885300d2130c2ac80030f7e035419080eb0f760bd41a583550f52049c274804f0f4903ae17c8a6a81ab10e41f840cb837a2094275408980661f9c3f8896b05ba1eac04484c9097a01a2061c453002a263a012c453091608144c3898900fa281200fc01f020e007c06587d9004a114c18987f902021fb406185a701d9019649284bf104a01a200fc023003e10f421d80eb01aa050c21b802500ca04e4087823d0476051424189e511fa106200fc0ef0876006400f8987086e120c102814713161062076c825053502ae0ba871e807f08f440c83c5101500961028025002601c2012c79f08a600fc0098025058100fe055855701da1e2c02b822708a60c4c3c880c30032007c0118483037a1e6c01f87a308320eb40f787a1026e038c26e84c709ee02243c381d30f2a01e40ac84a902f20a3c0cc879d11fa1e4a055c75f09ea02aa2abc23d0f2d13d60838796815708140a3878f0f42000c1c3855709ea02aa0a3c019003e10f4241843b123e051c0a280d4904b08143af8927104a20ac411882705b2011c3cf48cf93ee27d40f2482594162094493875f0912114c245848308321e7c41188cf0576168c5404a8387da0c0a505c75f1055249e3af892705be20aa493c75f104a1e7a429c027002e282a262c4c501cd20963af810d10391d7e3af82db05ba1e8c086881e8ebf214c05b875f0b462094170879a8b4701342d1475f8ebe0b54170879c90a7120c20c848908a6122c49382bb10a62a0618183ed03c9249e41282e10f36043440b48538912114c15d805106060a5c1604713924e050c12841a786ca18c20d1c383014e02d20cec0d10239066e0cd81a3034e067237ec6fd0de21c4a0d1c19b034606940cc885291730fec0e5486d85ae0b3c4364047808e01c22f2c9ef057515ae537856a8bbf129420c42598106020403f825504b21234223835c8b7b175c1b285de8ad717c42f283e50b79029e05380a3010601fc2b5409b85b2026a0d3c19f034e069445c4849810201fc10a8926833b06744244a7f810201fc12d825494fb121c20381d114c926d634783650d15059e0128337136a059c1ab4a7b84b6074c0f68257028602d253cc6cf06ca1b7a53bc47f0eaf0f943ab4a7586ca1b2a539c68d06c21a3a4e2c02902362712538c395004a06dc10e89bd1336249c18e811b05e929be04080831335296e0db825b0126079405d809494af0dec2d64a4784c6296c51c475f8f461d7c41548cf85be0b8416c8823119e209a4fcc36d13a11d7e16b88288e7315dc513843107691ca622d89f911451c7611e881e8e031c043af81730e511bd637a871d0e7125e6218822091cf114c098456d87f215b2467c0510b45230e04781e685ff0bfc16145a388a6168a45fc39b07e116860ba85a090bb098448282870ac306b42b04851841a25e22b6c177079110be217856c8eaf05d41e444b58eae00a20f7c32103dd0686232838109410626134845b07be062425a8964829305140a441898312295a0cdc19b10ba21420cdc1a10336065c46141a1917e068446748bd88ae0fe445e48d186e212b23b1c1b704aa094422280d1031a0fd23a1c39b148d1cbe20282848e0b239c1e288d0800b0f1400246f78e421c140bb86f68e4b05c40b98762857f0afc3a181710e5d0afe0ba81730e490a6e018806881a7050c12680d283e30d2c08f418f85360afa0c2c2130489059e0a2811c80171adc35783710d59001e0b381f1031d001600282c9000e002c0c24a6d862e0c441c449a185e226d21e4c9a1084a0f224d0c9a108dd236622888d894d70c2c19449fb889a27ec212842310f929a618d82f484a70144129493388be24cc2c2406b80aa01aa274c02f018e045c27480688377031c093811682d306ec0b483ee94cf0e541f84a5b94b614e2532c40707e1298e1cd89bc804308340104a6184c2296252fc3670aa1297617183ee94b714ac52cc20d0489295e109822a94ab04442c445798af2014a4ddc25b1375294e4de81b7129523f61e681f884e7129413948d591aa23f2049c25b01251dce23b877284530164114426b825609aa4e0c2dd006601a2490c045124123e622688f8881f103c4e041ef83de25ca528c3710b090c1603e80830609293e03f808306b9293614e83008eaf08643ab49e1888e2782274c4e90975292e1cc817b077928362368a0c9073098c41c896094930834103477388f211ec3b94a47880a0fc2522c4291275290e0d68990947b01fc0408256946b098c51a4253810628f20bfc38302fe05260a482529483121c20d420784c60912052c099014a081a145c28b138d) (q (ReplayFast.packedGroup 6 0x764210406786620dec15e84650942211c0a1819c805b1d243a78a2b0ec100861fb834b04b6121c348831f004200b435086e507ee1b2c10683f701b21b9c36d89c704c6063c18c85930b3a0dd4295853f00ce25ba016c3f70cd100861fb847f005a19a41fb825b0d220084372432994561b9a192c98714810c8608889d6863f101c52b431987ee11fc1ce89c70b3615cc18c896704c61de218cc3f708fe1db44b387748247048c1ae431582522612176c36511c50b5616a886c82cf0bb40b3431184b61d8a187c3e50b410c3625289b880bb01744904309889e284a0bfc31b02fd0bfe1fc8490859312944f642c386ee045214dc367056210ba14bca3912d2271a146c5930a560612068c21501a2138a120c45b08e1061e0c388a6846f05d40e9423184be030a117c47b0426130210fc36b143907e61bd81ef866227420dfc55b08a2087c26040679322081c03381be83a711442c184810af6147c0e941db87f205dc2bb851703a725e41d941af80c6110c4d041a584c6143c4e3839d0b3a0e140d2419f84c6067c1ce41a58a7e28e20cbc9330b6a14ac0cb419f86da0e144e18111148d066622f82650416114423b855109021254291853106e227740cbc50b040d063e50789c6831b0d94443418b830226040c1417993260fd20aac417091d051e192837311fd048e08e8123028a0d5a09dca3308e504d61ca83bd077601444bf41278b5e1282051c0990146054a092c58108560ec2081c25b036e29c443f4101880e119451640ff87ea079418e89ae81fb0bc44d140f98742018a01fc03f0e8503c60db825b03c903be0ba820d0a0503b6228891481cf03c410a882e81c7101453140d58816267a065c42b1225030e0d682428113146c1da406d83c2079c2468a8280d70e044d3406983f20fc2030c9d5031e0fba018c0610061019e276811680cb06dc1fa406385e20fd202ac485060100c60af803080830f2c1e78448807f0e6c1f683d28067017405f80b480630a6418c402f93a627c44d8402d8eca1e0c19e8784804b1c64131870e803f0d1c1a08448800b096c3894003894a0682000c001000600143c7810b00021e5c002c10d000604243f640038002000c1138557020a000c113823d0f9606f400287b30002155c00f80fb0fb1007e2d584c909be053a002c003044e00042ab8205008201c2001c14b000206f40018061000a00b42ab879f0f1604a400f810f0f1208bc29980c509961e643c384dd03a6076c4af87950f22056401781af06120c3c3c68025028a1e8200fc01f01de000c24588cf0906006a016c003090608141018071002a064400dc4050831001600080fb0035000e00080030f260434405400380060014000801b81e6155a002c0fb0007000c00081bd000a006c3c587870a66041c3c4401b80060434002c001086e10f40de82370aae1ecc3ec8533020a1f2a001c001086e10f40018005046e02dc2ab4005887a10dc241823d0476106400081db000a018c0e9831f004a050c05b878b0f2a1e8c3c6819909c1001605b8790800720940ed81d30002006c0018005033204343c84005821a1e2c3cf879d02520c3400240038f46204c3f1882b1052040c03c8129061a000c3e6401b886e10e41ea843d046e1c7401f87f903321c2a001c0c501d100060168003047a0154118822f044e006c000801f104a0a6c25c84db03161f5426580ef0f8d00b6001823d00aa08bc01982270036074c00080310fd61fa40cb894912b212e401640558066000c11e8227000200c407e810700aa1fbc3e187d1026a03140718925097e20943f981a500d9015602a800301fa01943ed812b0002056403c843d086e08f411d8061003600c40de88250fc60a6c0d284b9097601ac28084f7061206bc0bc80250f9e0eb40a287dd0fc2030c18a87de80cb0004001823d044e04a4412894f05350156001823d01fa041c01982270036074c00080310fae1f243f58065099500ce0858002805f01e407440038002000c000801b03a6203c0ac8031040a06f403384bb098613dc2ac817900660bdc01788170186206c40e830b06520b5c2d18818806726cc40b802f875a207a016c82500d9006e0008031104a01a425c84db01961ecc11e801b044e1e9408580fd0f56132c3d3401b847a089c07c80ff0f4e1eac09480e68007069440f4001904a00b40178089039e214c2298a030006080c02a803300021edc4e084c30ab20ca4184830f061a1efc26a8972800301542418419005e022422980510306057c3d78489039e214c16183030036280c001820504060c743e0813b004a03040cf87a7024a00043da403388a60bdc0198051058500ce3d887b7006603543e0874313ea0b343d787b902ba13e2016c825005e1ef4044802d039e06f43a189f5101a20ac408815d033e06c4282806c811300bc06587ac80ab06f4275402f83b60224076802f05ba168c3fe402f81da018c04481db03a61fdc03c807d0006015400f820301de1f1401780d5063e07bc05c880500d20494187894681db02240ed87ff05ae201c22986b50d620f9431640e181c20ca2061c04d08a6030a070c5530a9a0b9a044c1db1005000e412808908a6080c0de80031006208c4b581cf00a21ef44298a2312ed000e04481bd0006038407684eb0f6d03b62298051030605540e7885305860bdc00f81bd009e) (ReplayFast.packedGroup 6 0x574350862b07ca05d451740df88b20f7c23740d784c60652044c08912c101ae50b8120807705741068013034a00ec06c806b01ae0a5c1a38373032e01b40a68077022e17644ab40d78d6e1b6419780d70dce037c1f4863c81bf067c23a40d787c612cc176406b80260574106806b0d5a037c41b80d701eb1b540ba863281af0e5453e406b8076002406d80d90026035c46a815d041a11ec0ab832f02b211d441b85090b2605ac295855b094e00d415183af03420a9415580f500d627ac090c67d090e104c49e8231117d03d623a816b0b26112c0de845909820e3c0ad83bf0bc20034255406b8026096c246867f0bd21b8c36083bf08860e5c1cc8a4d060e01ac048812101ea00a20d0c3c10d61056606f8a2501d71acc1ef862c81bf0f741f48a250c7100ee0d2815d00261b1c355806d0da200ec1ee8a250d9901b61b883468077069423a859b0ae6164c295815d041a20dc01d816b02ae19dc3558529037a01b412f8a590486031c0ac80df01d6135a036c46d0bae004c46a84870942068449e836d06fe259c4c3840f0d72023c03641a58d921abc00988d502ba083423d86d3034a11d428485930ab600d441b82a302d60ebc1e086da834b0fa431a419f906e164c0b5855b030b281c1e0415d84b61a1c12d81850c52004c346832f0d1e29cc48483e90b26156c19d82ed05461a4412d839502ba0f040ea83f0830b096c345415d87fe101c4a2869482af05740ab801304b629cc346865b139611e4197887713560a8c1d788d902d61a441c783be82bb096c34581578026055c4ad847b08b6057434e865d065e21dc4d588d908e605ac1d3838f0b261a842ad82c5077d057634d81578426116c0de8261120e16ec11685930b22053c295852109ba2414115895f02ba06c20a8c2610426241c2dd822d0b2604b4062814f0a56137c482818509e601e4285815706de05420ccc3df0dfd0656144896912c906260d983f281eb111407a413b8d2e0f8c350412780ce21ca04bc203083d019e4c6802d832a1a9c134867080331adc1f186e680270064236846908aa096c009809700ce00b42468127027629e4352869303321a0209dc47702760d942b3413b8d161a6c0cf8888812f096c347801908da096c009806708aa11a401686df0dba19ec0c48634805b1b84376802d007f11ec34a402d8cda0634368401984b6019c0098331091a00641ac836d005a1bb42cb80670cda1b8434a86a70da211ec1b2818d0aa21464284888f084e16d40b586eb116a219c15e402d803200b4246833106b2096c009836d0696165c23b8a790d261a941038263092e125421386df00ee15442b785a514da05342f586cf012e27244a681ba805b00fc016801900261234283850f05e224fa01fc69f005b1234198801906b20db412d8067090e00fc09d802d0e9216e4131853f05420a1a09dc03f04b6004c08ec1a50cb500fe24680190a0e096c01f811d06ce067c1788688823b1234198801906b20db41a3825b0d1d00fe00988888033096c0098331091a293c088803f06da0de41be811d00320a34225813b08ee09fc2a885b5095a0ffc192427f84b6123413f86670d1e1a7c515896d149109fe08a83650cc6067c4da413b84b6019c09d819d8dc20d94368413b84b6019c34a825b00ce1a9c12d80670cda0a3412d803f06fa06741b6811100ce004c198847b111e142428c844b04fe144452c85810aba15442da8593032a1b44375813b116e0af61d68328851b096c03386ed04b600fc1b6811100260a32103c26308ee09fc24a85110852081a146c4770b2e29e42a8827f0b6a144434986a504c62914103403f84b60cc44d68349091a286c1ab803f079a2732093c66b024e19b2111c8a111320eb444e416784c20612093c65b034a1972091c11504c626d208ac8b30d35008617888428027008408a83310025008609180210d85048e093811504b60db403380210662121c1118013891a096c0b382f10246004c16084f103ba2542111c6c50bba007208ac127091a096c08a80670042122c111833105e20e5419a812284471b0c34c868906da088c1c9878108e616444868a2b0d89088e198833513de048a0e8c17d0595065e2a38a48824f0454246825b138626b42368487143610140e8874280cf0cc4246848b090e0dec52b835500cd045612d848d090e04541bd812705790456010825b06ea0c8408a819584c20caa08ac37704b600841ba834b022a08343768683045a241c285828c822b0e141bb832104b600841ba833106961234161814d022a2964088835906da065c1ce8680822b06f412d802106ea0ddc10683210a5a165408a89c70d01045629585390a5a149449888a3147624ac1118287022a065425742c3841a0d2c33d819706da04b44e1811114c214b429889310a4a16e41118a3b09260c5c161438584b600841ba8377064211fc198834b091a0a2429c853d0a5615cc52c811106b20db41c586e1032e19ea1bbc65904b600841ba866b0cda117c134848d073a11cc1b68593138614ac52a43218d4a096c0108375091a0cc4338845b08e6164c2c886a70a5624341348589064216121bac68506621a54344866f0d2609944fc839c832f0984109819709c9049e23284a10286049a1aac3eb06ad0c661ff86ed0dd2117441c402180420e5418c434784c60e7218cc487077a)))) (q (q (ReplayFast.packedGroup 6 0xffc0f0414384a20a0c128814304ad0bbe14e85b307dd0b8629a802885bf02cc42742db889a21f209bc13711510b6617783f485af0c6c1f942c98ed611ba139c3e10c7508be14e82cd13a9001e20280070e85077616988d68137026c0ee4125824a08bc17082db10bd08be43282dd11d9079616c886511e60b5c478412591e6218c16f88ea816b11bc2c985950aee0492040c55b045d000e0098003010201f40f2400380261194164800304e6084c46180b485db05d445141738de21bf40b987268197108c065423184b608c2142c39705d903fe07f83f0824b113409240ef87ca03ba13fc07d0509032e23e80ca84b3096413f432988f6146213cc9bf04f10c9636683650db90c7e1c085ac8293046418f835b088e052218fc11906b9000e13a80028613232c33b42d1861218c20d3c31f034e1c5a04dc09b05a221a416d887085b3218443182d911dd0c8638688770e0d0c7e1b28634863b0d943704159920e167429f8159062e211424f812d096d0c66456866284ef09dc2088a2886130da431743078772067a16ac453072a0cd2034c9f700d103ae32383fb0d51006600c82d501d50bb615b83ba84d30f0415b826885ab0fa41ee8638803f028405881528033006400f80318726285c2f28854803f15ac50b886700a20adc10c839308d6114c2b58335003e00c451042c587ee297a00cc01902ae0af631b81a587be1b8a09dc09d01420e0a056c26d04de02d202fc4830841012e1b5884306ae02340cc404183be012c0f1401980820db402f83ff081a007400c405f80820d0c1cd80ac80831014231813b08d603cc02f82c507a20d040d280410412085400c89c70b26145c2958743035a23344da8691057a143c1d582208477000427e405f81e6118c09d846b00be08ec12f841d03fa0a1c29d8595138e0062162c44307960d22161c45706c20dc449642bd8e8e0f8c3a542a184b6294a149c3710416116c2258a51052621cc2da83ab144d0a7e14b86b10d0e197c187862c845f0cbc117429b862e12da14bc24b0d6d0a4e1b88902800f001c49b41f388ca12940f9428d8d5e0d9c3544067813e246a004c00900cd06660048198833f00240cf4179801205e206ac00901a9094e0048252850b002453d427f801227120d1c009034509e600489ce8433002410c421b8012086a134c0091191098600489728183002406042138012261a05cc0090171080e004891c816b002405a4029801200a20f9c407036e084c24e4169880e0bc407e82e502d210fc0f9830c80a70da41588203084a109c4728052849b0ebc1d48836845f08bc1d280348427268c1098a648497101c2ef424780120e5417883f50372091c0cc82b91349091e00482f1072a0fd40dc89a1046e24bc12582b9056e271211bc0091342046c4e882f1049a05e41f9891d011a210a118c1b712960192115c22b08ee1ada069c36b05e2018c069835a845708ac116c4a5063d08ae23c86ac84270e7c534420786960bd201ec20b0079080e1fb829a83eb0fdc1c8857883c30b9422189d083bb076443d88411201076614982d510e907561cc815f077906ee138830c836729d436d41b18dea1c020d2c4830831068612d8250833f283425a419986720cdc014418380ca0c744de404b8096060a0cbc47708f61dda0cac3a1036a0fc20c2c25b036e078a033c08103e900b6033802d0d290566483890f0925055e0ab863b07ae18e20abc3db07ca1ba2090c12d026e225a044c6f90e0e05cc0ba872c80db12944fe406b836e299a02fc441088a0f4a01dc30300be0c0200dc2f10509004e01d86cf04b600ec349847b00361ba4009898300d601b404486e50c760f6c11b408980da096c01d869308f6004c4c1806b011205ac28c408980d6114401d825b0d2611ec009898300da16042ae812080db00ec035825b0d2601b400d80890dca055c0b581d5072a299c532831882af00ec04486e502ae157c090c03b0026061436b408982ae15a401d801b0dd2096c349806b07220fdc36181210c760a8c0ba83db0111055e009803b0dae0cbc035825b0d26083423d801b0dd217b42f88451090e14bc0ca86e507220fdc21a86c308c2117434086ed02ae0b2408081d902b1065628e806b04b600ec349815d841a08840adc16b0595056612f827704f2264405a8987035a023c0f04157872210d422e89fd0dd90486009803b0dae1b7c2468487060e26dc0ee82e3083e20b420386ec8227117406ec371127501b601d86a480d700ec335401b890e006a01ec45b10f100ee01e803b02ba258c28f859d00d6004c46a8909067a18c2035c03b007a004c46a833d0d5500f6313803d0b26242432f403d8076004c332855b10de198a01dc03b00261994331803b002625d40ae848d065e19742e2865f0cce170c313806d121219b42c9806b0ab615940638113006a0a8c01e82ab01ba198426b812114220d32090c36f099901ae01d806b08da0574243812108ea164c29585650a2615d4171836d0942127412f8247035a10541fa8443053e2792090ca25022f06643a983e90e0501ae01d81570cb100ee01d869b002600ec34e832f022e256c0ae820d08f601ac0b583c110ce0ef415186a3071e1164184406b802600ec34e811707460574106815712c2063c28a851d0a3e1a9c288855f0b3a00d423982a308b201ac35141178076) (q (ReplayFast.packedGroup 6 0x662095ca77034d003e18c81bf03460c940d3800f0b2604aa007c1a3064a069c08a889102e207fc17b847f0a1a145c0e689b1044a0844007859d0257037c53c400f8a7e274c4b8812b10620d9400741a3834606fe009809e8347069c23f8319034606cc3ab8a78834706f412e8215091623541c98a1e82ff0b1c0bf83f282f30dcc201413b823605e209ac1350ded0156014829900a904d609a8725132e1caa09ac7210e4a1cea096c843027503fe1ca81b7078203fc031830481df04d453340d784c603bc1eb80d70ada161c43984b1025a0a6a0cfc019117903ae075858f0d6d064e0be817b005106260f4841a8133026437e875102e21cda05ac01913f5001612d8453046e0e5403581b70b520b6413c821b03f6276400280b512160cfa0b9c5930b221594486834082cf00642c341598172079a0a8ca4b005205f4134413f85e2216a09bc5b1055504ce4f389d4825f057c034405187760ef4028819e824f0adc15c821882031134162409f813e193a07bc0f7027e27844f140bb842a26ea04fc3650c9502661d18172812f111c0cf4091812204dc44a4091825e04cc44f4083804e173a01ec24b0122025c20280e301060e6c172803d07c60264339865f0d6e1ab405d86ae813308ac3a687690e6a256c4494097807a0f5c1f186b28103059c04082e4812300f41f183a3053d020629883ff048101f612d81b7012603c416c807d0122086c13c82df04fd00f6041809f007a2804252808104b606dc18889a304ea0bac1664081807a027c01fc4a5080e040418f809704f500f60c4809f01060e8c01e825b036e038c00882d90ed611bc2c8859d121a14fc01f80810d061ca4353816b01e20d9c048821a81031dac2378591121a096c0de8081024e164448680990d8e266433b40998b2224342c985650a2e05441b8832f013211141a041518cf217642ed82ed02b21392093c8d50b1e11dc237859311aa19ec36986dd0d921ca41c8832f075e06fa040c69d0d3e0dc4468835d10e500fe1d1866d0a7e06dc12d865d007e19644cc8664807f1d04249849f07fe07f41b0403d8312235404f8081007a1a0c22d8377007d00f600988d50b1e049c0d1802d007a25942ce853f10e60e1c14441278d3a1a7c1b88126810319b40c484fb08de164c2c8890d0ee60c6c0a8844d0eb61d543a080810e910546016865914a2199201ec3a3053e25942c9855b032625942cd85730b26156c46a858f0026068c1c482c30cf20d8c0a8803c834725942ce853f0b26156c28b8767044209340b582bd0671064e34e8a1905861dfa0c4c083013e0516178836b014e0cc4174850713a20514181808f034603540c441438926094427240b5836e050a04fc24b06ea020c04f8257125e0a8c32b83f906aa0c7405a409f81060e8c1bd809f0c821914327864d0c7e02ee1328292813f0dac178872f060600ec4ae809f017608f40c08193109a18921bec36d03c10dee23b83f9117a0c6a1bac45708b60dd427d425784ae11bc2c986570ada23e423c875c86370c6418d437986d6029c11b437788de164c22686950da21a0c04086d886eb15b4398434191a20d0450a423785e201941188443046d0d8e3468a190d150d860ca8040868f0ffc518430d849618f2158c24b0cd90a061f2836281870b8c50a40858596021406186be848316e424940c38186090213bc4790a11090604282cb1282092c28786e681870b2c12082b1068e004c00c82cb010a19a423a85930b3a14ac29f830d0d22083415e86e7020209dc116825f01860a02186c21506cd0af641d856112dd0ac6120808505960d1c00982b10cfa241c2c9859d0a5614fc42e869101c60af2168c3df0c6d0ac6009867d08ea164c2ce852b0a7e21743488093036e0d9c0fe8445093e299437342418596021435041bb80260972042c24101060b44362846703762244120808300320ac4168824101060fe400c86990d8a1a243308467041a0c3423a883704be164c0ba816f010a14ac100899085a3224416842b185621a22168c2410106006422b858f07f20b4410a836086cf26ec463809286c31a6432489bb0126097c0fe84b085a3020c00c858f07f209044b2859d0a7e164c28b86990d1219844b7883b061e167c4b0424187ee09043ab82d0856311ec28442418106006412583f71272163c1b080b48107020c1b383e50cea116c23785930a2e0bb433040838482020c1b3424187ee0d9c1f280b505621d5c11e873f104209021b3c62f05a30b441b1c3e30c590b4616883f7016a0ac43184281850229921a7c38d0b3502d622580b5084a108c504424794de091a16cc39f05b102661b1834e80970264025427f817609fa188c1b70622126a0c1c06503060bd21b0c2b10eb10d7612f83ff0541001e1cd800686b315b433643558ada1d621a5c2b1076d020e53b893880ff01fc041835a868f0fdc1fd865086830ffc52e43398ee200d43b7432b87f6198201fc45b08e2163c01f431b89f611c207fc25b036e03fa182ca5b009a03c2170c4790db100960128710859b084c0364281873e101c14089a2853b0a7416683f28337001408f410d821a066a0fac2b103e9015602a830505c1012652d804901e10aae06a83f085070aac15686be82f300a417981788503129453482f50502128a12bc8dd0da1059e0b38905035a04440d7425186da) (ReplayFast.packedGroup 6 0xce1138453000213bc4be8181126a029401980f3001603ac3c387910f1e1e2c3cf8037036204a419384c5010d03ae000893501e603ac2298181044e07f408187e7026a0264125828b00fd040e0058453030225f447388030f5a1f4c16e83150ffa137408382bb098e1f1417b883481d7114c0c081310ff1034e22683f9124501ce28b82091361002e07586b10d6a00f407586b5089608ac096859502060a5c08485810d620fdc12586470d6a00642e6865f0d5e1aa434b80730d0e002405d800b0e8901ce22b812d0b2224342c9851700322584515883b01a601cc0b7817882131ad4358865f14ee18b2081c12d0b26006435881db0cbd03ae35a8103003204240de824b0cbe045414680ea822b092c35a812d0b26145c3168a37022a002434341158d6a04b42c985170c5a26c421983950d6e1ab40b986ae8213197c32386b5020604b42c98517072a29bc2298a4b077a05ac110820900a1040e339810302b61ad443b874c8207092c339865f02061adc2db80e5114a124a032ca4b01fe01944d2410584be08e207dc16b023503b6042888b0cf903a62b8838a809b238402640df84c6004c07640d7825a0b22066c45d107206b4091400594de0012062c205118502fe09685930a2e19b405bc9610d2902d61ca81b713de266a021c177008502c646981dd10b102a60048038814f04b42c98019089615442c782e080e701cc06b407b80e6255203cc073045101c603980e880df01cc135405b80e6133a006c0730019011e33388510d1d010e1fc81d280431294203802080730604042402b820a00ac03780bd116202fc05b8883111a00e42d584c909be03ec0a788a08073237c44181bd038607044bf88c4805700ac47a80710086223407d81091142048445880a9070e23ca015c02b068623c2015c8f300e6011c476828f00b601c4021888d09a6231401580b711060bec01c82cf099218b42a182b501f6088c0b680c5001901de1b98401093101ce2f780730b2604b403b85f700e6164c48385ee80ef01cc2c980de80eb000c03e40738baa029c03a856500ee01ec28985d30bb601cc11b80b480eb02c4165816b019a170403d80770aca144c0b5852b0a1a172c03a8079038e07fc2fa85f90bfa129c004811c819b14342e5807500f218040e381ff0bf502c6058850d0b9601d403c85c105fe236c2fa40b18aca14ac2e5807700f601e430f861d0a26188406680090c4627a430c40a78a1a17bc225807500f204ac0a48369014e02c4165860307f607242a881fd08ee01b431140b18a1a05ac09d85c0814f0bdc058816b014d02c604285ee814f0bdc28b80b1014e228c2e340a78aca14ac2e5807300f2183430280a7120a045430340b185ee05442b2852b0b9601cc03b80790c1a029c229839502fa05ec07c81990c0e27a4307824908ce02c20a8c2f70a56129c2f1807301f217220a4c2f70a56145c28680730c3e0b2c0b5813b0c02182445184a70c2203e430a413b80ea01e445c412b8a8204ac2ea40df8bde037c00385e6825701ec03a83f705f902d605a85c4823b17fc2b285170a1a01dc03d807500f205ac0e5822108fe0fec219861306a223041788616814f01dc03d80a6816b14ac43540a78c12144c3054063814e018c01e801906b1029e05383f9007a067c32e811d0ccd029e22b847707f200f400c819f014d018e031828107f206f401e812b001e02d40b580cd010904ae4ba82770cc9018e031803c807f08b40f9803e805328f40958028826f0884334412788a6049c183411b8236199a096c01908e904ae0b18161033624a2026c2c1009a079a091c3ff07e1047e23f83c88237258434741039262056c45140ed88a203b4194848103fa05ac2988a4303bd0236537808c81ef04f407b40cd801205a2027c0cd009d03f622681f481f3085408a810281cb056c47d40b38626047a010c021059501961ca8a6f00ca094c0028a70815b02b405d40b184121122053c471127200244ba40a1872a230407282f5016602840588136811b045407f4055850a0542025ca3f077900ee1fd8580804306245334009925e00240268020801300241b584a5014e120c01d804b037206644d0811b049e0d1402a404b86d6002425280a7090e0bc401d81e1029206e402580d481130afc37d86ef02ee1c2203fc0890e461cf40b8876480770dac17889ff035e03e407e83f507e604ec08c844301aa0d5c046812c80130bc4421800906d6134401d400986d6096c03f82f10292048c24780010256079c0ef808f0012107a095c2f106d6096c091848f0b1a01fc09581d7108504ae000843d04b600440f181a1011e080c20f4123894a0de203fc36b00fe08da08ac39500ca05ec0be8a7105e600a2069c26302cd031e38288e8813f031c4198994810305c451a4063803215b2007c00f00c606cc01e8a7880c7018c0ce800f0612224446a8115072a020412389b480c722440fc88d4801f0d7c0078a790032018c04f80d3033a13640d140d394f200644b284570b222434069836d1276048c53c801900c6027c09581a3836615b418c412b91aa091c44840d391aa22441af800f14f20bc44e881e108860cdc1ff83f501a6059c0918303060206e4026825880c7018c0d98a7902560c62031c8d511220d7c0078a79003216f426c819d12ca1644486892f072a018c0da89df0572))) (q (q (ReplayFast.packedGroup 6 0x1dc01383fd04ce016a00ac0850a4e26744d24007800e289401c8015080a006c010801d0e5e0b8c006808c802b0054104812d0b26145c01c8085001a05ac09b40158736033c010846b01660cb409680390496164448685930aca003400a40398736219c3a1804b12fe00ce4338743080a073c20e4025801a1b9a00ec00d0db5004e1868013004a00cc03f80130066009431a802106e201ac1ff801c8067009401980ed0c6218d41b880130a92007417183ff13a900ce31a8033138e16541b284770896189401d862e806711dc22589c70b2a003c38a803b0de500a600c802a804b003431b8627049618a40128019059605ac0c78320804b11d42c9851702b9008e1b6801f83de0082009c637001b00f400c812d0b2615dc012816b001a00a400f8699001a00940b58019025a164c2bb8029003e092c362800d004a05ac00c812d0b2615dc014801f0046167429f85170026198411087390ba21af4108820f05660aa405d80e304be1b0414480770149004e330812d0b26145c0094029803204b42c9802502d6032c00686c902021ae2012c00d0109004e4b08688801b008c00980230066008c1d18025004200340eb81cf0316011401e83a3005200940368023062604b42c9801902d61ce4026851712c21a3c08f808300160ab42b2804111761cbc17180388083002c01e8019005204b42c987390546145c4b081d905861a52006c00b004600f41d18029004a0c4c0968593003205ac41f87390546013428b89610d1e047c04182ad055e0a9c2cd85730aca0bdc3a1829d044210cc108820f008202bc04e89f309a602c40ec805901320e24006836f0a9e0b9c04f835080831d0c041829d1406015402081e3032a023c06a40558016246404d404d84b6085400481b710fd009601e8023009a081401280539092038c0db80ad01120b6414e82eb08120c8a012c00f0016092c014803d025a164c2ad851700460e8c0a28021014e2864364802512c202aa026c24b0046014c0a2800f0016092c0148023012600f409685930ab6145c00c8021014e2864364802512c20134462870f13ee0432012c03d025a164c2ad800b00422864125802902ea0ebc38d8025004d014e202841c809b092c010812d0b2224342c985650a2e046c05f88d104420ffc21980c307e500e63648221086608241a88a150222276405b4029804600a4019c1f9028900a601e812d0042164c2ad800b1432198a013c12d0b22243400c81671286186c1ff80f48047018c011864300c6092c32b80630c7e00f409685930a2e018c1068961061e015432240238046018c3254023807a0064031810300a6192401e812d0b26156c00c824b0cae00240108a190ac600d401982c2803f0fdc1a540118022092c02f846d0296042c013821501ce03944ed801f0146054c06080bd0016008c009804d0249009e0858011001e092c02f812d0b26145c079846d0032089c0a5801f00ce028c4a98235046627840dd80d1004e03dc4f280b906da098408380e901f6079a013c343079a024445088f711ea22ac064831700e1008e10a812d0b2224342c9856508da02a4010839b0166041c1968115002b1b9c1a086da8023017c0088015042a042c0fb40158022019c0c8824b00ce254c02f810b0465004603380390496017c00a8023004e085c008816502be033c11c802912a5004602f821700ce007c00880390026042408589da821304f40608158802300e400980108073092c02f803902120db410f8021022a1b9c1b886da822b018c08183710cad042602f812d0b3615cc0a5811500c6042208ac00f025a166c2b9838b0db50426007838b0c9d041e007801901d21b6c081c0630c9d03d61be80208157002c3458a190d21011e02380ab0ccd03b6004802081d70ae41e04051825a00aa000c00100a10396000833281c300040aa405d8002017206cc0010669033e0008a1e8167000422440978002110c04b4089909202ec0db80ad04060b5a043c36b004100ae02f8007047a02240158086806f00dc33e408d8dce15243654089801602241ee827281130b2c0b5800b0dd200641f4870b10ee1c0a043c3950016269417781e480ff29bc11b808c80ab167429f85930a5625bc4d488cc8053096c01440218d3a1b4c36b802100aa0224346824b042a11b4043864d04b606dc07180bb00fe2764440817f05b2033c485829d0691021e03186d480ab0084346824b0db2115c23b83950cca003c02a808502d61aec363818d07f621dc32680870cf1015653786c70166193403282d500a902ce12586d90a1e02cc33c80e5038a21da059c001072a002c12586d9138e167429f833d01b603642ec85930ab6145c00c821508da051c224832d0c660cec4d88971054a083c052c14d00f5008633280a502d61b5c4b0851f0b3a08fc09680890042063c36c40a5814a258428f859d0dae04b41658088814b0b2c07a4099807a0d3c0964089807a1b52043c25b017606dc0c1826f04da221203fc085042a02ec4ec826f0165017e01b803d0cf900de113803d0d42092c113803d0dce00dc113803d000e1b8a01bc227007a0b4401e826508b611bc43985930b22145c48686db06e21b540a180ed0cd100ce18582f905220382000c05f0066000411d823d08a606043fc80990112092c42b807f04ca2052019c23b087a00cc0f681eb0471) (ReplayFast.packedGroup 5 0xbc49189d301a610a41fd8537007600a4013890d01ba007c022836d0265011e04182068043021c022802080170f9c005402186b60082022c2f10041010608c8020807f0bcc010403586a60082006c17d01d500264b080188007000c01a80ff007600fc01e8041036e1d0c01c803501fe096c0ef81fd0b2e000c007825f001200ec007802b07b603f40064035800600d401fc271007d00d600181b7016a010401d803d0069010623b8014806b00ec3a18039072205ac007815705b5002648a8034800b08f40874003800600ec14282cb14de0e5400280d90325000e0058009004206dc3a1803907b20e44020800d000605ac1da857d0abe2862001c25b018a000c029807c80830ab4006403d87ee00a2003c007008d00ee00386e48073001c3744037800e065a01ac0070ef900ae003863a8053001c3614027800e1b7a012c0070ca9007600387328037001c3524019800e1a4a00ac0070dd9004e003866a8023001c340400d8d9e001e003800d14de0054042801101f20192008c02b002a00340098007010a05ac09685930a2e258412580110d29005600689a50596001c52581d114de049c015400d801a00dc00380150496003436d86e7004e097c05d897a802b004c042816b001a2504005812d0b26156c28b822108661b2c141833a80270034334800700560ac4008c2cb134a292c0e88a6f00320b5404b812704a60a544f2834700c1001e00680110cd20b2c008863f0022199c0158395000e04bc1258015002608543368105004d004e00980110496001c06b8591121a199c33688c105e2008446883ff01dd00560098011049624e4336832b0b1d004e0088007022d00460038013001a00540d28013003605c4125801503020214006800b00be014411385930b32145c27f8025146e004407988af1136015c00786db028e009c03780790351006e00a800d0ca1005600d8013002a05c41ca824b003a00ac09685930a2e088408d8433027e00840b980b6803b0214537801b0142004c00a8395005604b406780730b25006e009801502e20e54003844b005604b410a85930b3a165428b853f044210b4219824b00360214097800f0076033c11c802104be274c36281730ef5006e1258015005608541ca80090042002c007801302e204b42c985170442083c1088429086208942ce853f0b3615cc2cc857f09fe156c00c800700361a9c37585f30da21b840ff897101b600d40d5814d054a01ec1698a6d078d006e0098171025a164c28b82210866167429f859909fe00640b9869f03fe274c23680f3030e06a200ac0150052092c015800f000e0bdc00686570ca619142df864f0b1e)) (q (ReplayFast.packedGroup 4 0x92003c0070051002600180190036001c00582cb0011002e003824b02d600a400a83f70076004c1ca8031107a033401c4009807a00ea003c24b002a0034009820d047e002c01d847f0022002401c87430e5e06b41718045000e090c1b8852f0a6215a42dc884b0699004600682630035002622e8013001a08fc005803b07f2004400b893b0b6a16e428b852b0a7e00244c8801b050e05bc0ba8200802f04441b6802106e2009a008c45d001a004c10682450a6216e40138113004624ea006c00b00760fe400680010039003600180188017004452582850496002c0068a6f072a00cc4d282cb00d200e41178127005a09f411e80c680230004009824b002a006c0128005803202040154003800629fc005825b036e02ec11882a11376095420484470882087400f8017002204e40a08041008e0b6402e800480230a842048a7f01aa084c0088184802f10240db825b03be01d4078820501c2005c01a401f800602ec4dd804f00ea012200bc095002e081a008c1b70342087412d82550462027404581f1007e086a005c00301760192000c0010022092c009820b004a006c00a8265005e00aa000c013001e0094015824b002a11dc000803b0016010a000c013042a009400d802b0496005400f825f047229bc1ca81d50001007e23b8451001e) (ReplayFast.packedGroup 1 0x1b0006004c012824b002a000400240038496000c01b8013001e001c00c80df0029001e004800707f6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15017 : (runProg 6 (evenMask 217) (s15017,get4 s15017 0) p15017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h8 h14 h23 h28 h30 h64 h76 h78 h84 h90 h96 h104 h107 h108 h116 h117 h118 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u76 Z2272 76) 107) 108)
  have u112 := (R u108 (R u107 (R u76 Z2275 76) 107) 108)
  have u100 := (R u108 (R u107 (R u76 Z2277 76) 107) 108)
  have u124 := (R u108 (R u107 (R u76 Z2278 76) 107) 108)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s15017 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6378,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R (R Z1205 u8 8) u23 23) u56 56),Z2842,(R Z4215 u106 106)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z6966 u104 104),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R Z1603 u96 96),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R (R Z4964 u14 14) u78 78) u124 124)⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R (R Z7825 u104 104) u116 116),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,(R (R Z1971 u104 104) u118 118),Z3517,(R (R (R Z5081 u84 84) u90 90) u112 112)⟩,⟨(R (R Z912 u84 84) u90 90),(R u107 Z2446 107),Z3811,Z5746⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z6563 u28 28) u116 116),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1310 u28 28) u30 30),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),Z4627⟩,⟨⟨(R u71 Z322 71),(R (R Z7255 u28 28) u116 116),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u65 Z1704 65),(R Z3260 u125 125),(R (R (R Z4985 u14 14) u78 78) u96 96)⟩,⟨(R Z649 u78 78),(R u71 Z2023 71),Z3572,(R (R Z5181 u84 84) u124 124)⟩,⟨Z982,(R u121 (R u117 Z2551 117) 121),Z3868,Z6018⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6777 u116 116),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1461,(R u121 Z2957 121),(R (R Z4922 u14 14) u78 78)⟩,⟨⟨(R u71 Z368 71),(R Z7512 u28 28),(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1762 u100 100) u106 106),Z3357,(R (R Z5007 u14 14) u78 78)⟩,⟨(R u71 Z742 71),(R u108 (R u107 Z2217 107) 108),Z3620,(R (R Z5320 u90 90) u112 112)⟩,⟨Z1079,(R (R Z2612 u116 116) u118 118),(R (R Z4055 u14 14) u78 78),(R Z6094 u116 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z6841 u28 28),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1554,(R u57 Z3033 57),(R (R (R Z4941 u14 14) u78 78) u90 90)⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z7713 u104 104),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,Z1837,Z3427,(R (R (R Z5041 u14 14) u78 78) u112 112)⟩,⟨(R u65 Z843 65),(R u62 Z2351 62),Z3715,(R (R Z5402 u90 90) u112 112)⟩,⟨(R Z1125 u118 118),Z2676,(R (R Z4097 u14 14) u78 78),Z6222⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6398,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1235,(R u120 (R u117 Z2854 117) 120),(R (R Z4275 u90 90) u106 106)⟩,⟨⟨(R Z270 u8 8),(R (R Z7029 u104 104) u116 116),(R Z270 u8 8),(R Z270 u8 8)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u126 Z3205 126),(R (R Z4968 u14 14) u78 78)⟩,⟨(R u108 (R u76 Z590 76) 108),Z1977,Z3524,(R Z5096 u84 84)⟩,⟨Z926,(R (R Z2475 u44 44) u64 64),Z3830,Z5958⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6646 u116 116),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1358,(R u57 Z2941 57),(R (R (R Z4907 u14 14) u78 78) u84 84)⟩,⟨⟨(R u71 Z327 71),(R Z7359 u28 28),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1720,Z3319,(R (R (R Z4991 u14 14) u78 78) u100 100)⟩,⟨(R u7 Z710 7),(R (R Z2053 u8 8) u56 56),Z3589,(R (R Z5201 u90 90) u112 112)⟩,⟨(R Z992 u28 28),Z2572,Z3876,Z6038⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6793,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1472 u30 30),(R (R u121 Z2964 121) u125 125),(R (R Z4926 u14 14) u78 78)⟩,⟨⟨(R u1 Z398 1),(R Z7550 u116 116),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1788,Z3375,(R (R (R (R Z5014 u14 14) u78 78) u106 106) u112 112)⟩,⟨(R u71 Z751 71),(R u107 Z2241 107),Z3649,(R (R Z5333 u90 90) u112 112)⟩,⟨(R Z1100 u30 30),Z2651,(R (R Z4067 u14 14) u78 78),Z6122⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z6856,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,Z1566,(R u121 (R u107 Z3058 107) 121),(R (R (R Z4946 u14 14) u78 78) u90 90)⟩,⟨⟨(R Z519 u43 43),(R (R Z7739 u28 28) u116 116),(R Z519 u43 43),(R Z519 u43 43)⟩,Z1899,Z3443,(R (R (R Z5049 u14 14) u78 78) u124 124)⟩,⟨(R u65 Z856 65),(R u62 Z2365 62),Z3739,(R (R Z5431 u96 96) u100 100)⟩,⟨(R u71 Z1158 71),Z2686,(R (R Z4104 u14 14) u78 78),Z6298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6474 u104 104),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u57 Z1245 57),(R u120 Z2860 120),(R Z4331 u106 106)⟩,⟨⟨Z292,(R Z7156 u116 116),Z292,Z292⟩,(R u1 Z1666 1),(R Z3232 u64 64),(R (R Z4973 u14 14) u78 78)⟩,⟨Z599,(R u7 Z1987 7),Z3546,(R (R (R Z5117 u84 84) u96 96) u106 106)⟩,⟨(R Z966 u84 84),(R u57 Z2509 57),Z3858,Z5974⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6738 u28 28),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1373,(R u57 Z2946 57),(R (R (R (R Z4911 u14 14) u78 78) u84 84) u106 106)⟩,⟨⟨(R u71 Z331 71),(R (R Z7451 u28 28) u116 116),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1729,Z3333,(R (R (R Z4996 u14 14) u78 78) u100 100)⟩,⟨(R u7 Z719 7),(R u121 (R u107 Z2121 107) 121),Z3596,Z5221⟩,⟨(R (R Z1046 u23 23) u53 53),Z2581,Z3880,Z6054⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6804 u116 116),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1495 u125 125),(R u62 (R u57 Z2972 57) 62),(R (R Z4931 u14 14) u78 78)⟩,⟨⟨(R u65 Z430 65),(R Z7588 u28 28),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1821,Z3385,(R (R (R Z5020 u14 14) u78 78) u106 106)⟩,⟨(R (R (R Z780 u8 8) u12 12) u14 14),Z2320,Z3672,(R (R Z5346 u90 90) u96 96)⟩,⟨Z1104,(R Z2660 u116 116),(R (R Z4077 u14 14) u78 78),Z6174⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z6864 u104 104),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,Z1592,(R (R Z3093 u28 28) u64 64),(R (R (R Z4953 u14 14) u78 78) u96 96)⟩,⟨⟨(R u76 Z525 76),(R (R Z7752 u28 28) u116 116),(R u76 Z525 76),(R u76 Z525 76)⟩,(R u117 Z1905 117),Z3470,(R (R Z5060 u84 84) u96 96)⟩,⟨Z875,Z2404,Z3760,(R Z5559 u112 112)⟩,⟨(R u71 Z1167 71),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R Z4116 u14 14) u78 78) u124 124),(R Z6330 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6542 u28 28),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u121 Z1277 121),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),Z4399⟩,⟨⟨(R u71 Z318 71),(R Z7205 u28 28),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u65 Z1694 65),Z3255,(R (R (R Z4980 u14 14) u78 78) u96 96)⟩,⟨Z641,(R u71 Z2016 71),Z3566,(R (R Z5156 u84 84) u106 106)⟩,⟨Z974,(R u121 Z2542 121),Z3862,Z5994⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6757,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1392,(R u121 Z2951 121),(R (R (R Z4916 u14 14) u78 78) u84 84)⟩,⟨⟨(R u71 Z362 71),Z7490,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1757,Z3351,(R (R (R Z5002 u14 14) u78 78) u106 106)⟩,⟨(R u71 Z733 71),(R u121 Z2128 121),Z3615,(R Z5292 u112 112)⟩,⟨(R u117 Z1067 117),Z2596,Z3886,Z6074⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6816 u116 116),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1499 u125 125),(R u57 Z3020 57),(R (R (R Z4937 u14 14) u78 78) u90 90)⟩,⟨⟨Z450,(R (R Z7625 u104 104) u116 116),Z450,Z450⟩,Z1828,Z3415,(R (R Z5035 u14 14) u78 78)⟩,⟨(R u1 Z817 1),(R Z2344 u125 125),Z3696,(R (R Z5381 u90 90) u106 106)⟩,⟨Z1113,Z2669,(R (R Z4089 u14 14) u78 78),(R Z6194 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6872 u116 116),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1598,(R u62 (R u57 Z3130 57) 62),(R (R Z4958 u14 14) u78 78)⟩,⟨⟨(R u76 Z575 76),(R Z7777 u104 104),(R u76 Z575 76),(R u76 Z575 76)⟩,Z1925,Z3498,(R Z5072 u84 84)⟩,⟨Z887,(R u107 Z2438 107),Z3778,(R (R Z5592 u96 96) u100 100)⟩,⟨(R u71 Z1174 71),(R u62 Z2790 62),(R Z4147 u84 84),(R Z6362 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6382 u104 104),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u120 Z1212 120),(R (R (R Z2848 u23 23) u53 53) u56 56),Z4231⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z6999 u28 28) u116 116),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R Z1604 u96 96),(R u126 Z3200 126),(R (R Z4965 u14 14) u78 78)⟩,⟨⟨(R u76 Z586 76),(R Z7830 u116 116),(R u76 Z586 76),(R u76 Z586 76)⟩,(R (R Z1974 u104 104) u118 118),Z3519,(R (R Z5083 u84 84) u90 90)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z2451 u112 112),Z3813,(R Z5778 u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6610 u104 104),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1311 u28 28) u30 30),(R u57 Z2938 57),Z4691⟩,⟨⟨(R u71 Z324 71),(R Z7273 u104 104),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1712,(R Z3261 u125 125),(R (R (R Z4986 u14 14) u78 78) u96 96)⟩,⟨(R Z650 u78 78),(R Z2024 u104 104),Z3574,(R Z5182 u84 84)⟩,⟨Z983,Z2560,Z3873,(R Z6022 u116 116)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6786,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1469 u30 30),(R u121 Z2961 121),(R (R Z4923 u14 14) u78 78)⟩,⟨⟨Z387,(R Z7520 u116 116),Z387,Z387⟩,(R Z1763 u106 106),Z3359,(R (R (R Z5010 u14 14) u78 78) u124 124)⟩,⟨(R u71 Z745 71),(R u108 (R u107 Z2220 107) 108),Z3635,(R Z5321 u90 90)⟩,⟨Z1088,Z2613,(R (R (R Z4057 u14 14) u78 78) u90 90),Z6110⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z6843 u28 28) u104 104),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1557,(R u121 Z3055 121),(R (R (R (R Z4942 u14 14) u78 78) u90 90) u106 106)⟩,⟨⟨(R Z514 u12 12),(R Z7716 u116 116),(R Z514 u12 12),(R Z514 u12 12)⟩,Z1871,Z3428,(R (R Z5042 u14 14) u78 78)⟩,⟨(R u65 Z845 65),(R u62 Z2354 62),Z3733,(R (R Z5406 u90 90) u124 124)⟩,⟨(R Z1126 u118 118),Z2680,(R (R Z4099 u14 14) u78 78),(R Z6226 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6410 u28 28),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u57 Z1239 57),(R u120 (R u117 Z2855 117) 120),(R Z4283 u90 90)⟩,⟨⟨Z285,(R Z7130 u28 28),Z285,Z285⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u126 Z3206 126),(R (R (R Z4969 u14 14) u78 78) u106 106)⟩,⟨(R u108 (R u76 Z591 76) 108),(R u7 Z1981 7),Z3525,(R Z5097 u84 84)⟩,⟨(R Z938 u23 23),(R (R Z2477 u44 44) u64 64),Z3835,Z5962⟩⟩,⟨⟨⟨Z35,(R (R Z6682 u104 104) u116 116),Z35,Z35⟩,(R Z1363 u28 28),(R u57 Z2942 57),(R (R (R (R Z4908 u14 14) u78 78) u84 84) u96 96)⟩,⟨⟨(R u71 Z328 71),(R (R Z7360 u28 28) u116 116),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1723,Z3321,(R (R (R (R Z4992 u14 14) u78 78) u100 100) u106 106)⟩,⟨(R u7 Z713 7),(R (R Z2055 u8 8) u56 56),Z3591,(R (R Z5206 u90 90) u124 124)⟩,⟨(R Z996 u28 28),Z2573,Z3877,Z6042⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6795,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1481,(R u62 (R u57 Z2966 57) 62),(R (R (R Z4927 u14 14) u78 78) u106 106)⟩,⟨⟨(R u65 Z415 65),(R (R Z7559 u104 104) u116 116),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1791 u43 43),Z3378,(R (R (R Z5015 u14 14) u78 78) u106 106)⟩,⟨Z758,Z2295,Z3651,(R Z5334 u90 90)⟩,⟨(R Z1101 u30 30),Z2655,(R (R (R Z4071 u14 14) u78 78) u96 96),(R Z6130 u28 28)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z6858 u104 104),(R Z164 u8 8),(R Z164 u8 8)⟩,(R Z1574 u23 23),(R u121 Z3059 121),(R (R (R (R Z4950 u14 14) u78 78) u90 90) u124 124)⟩,⟨⟨(R u76 Z520 76),(R (R Z7743 u28 28) u104 104),(R u76 Z520 76),(R u76 Z520 76)⟩,(R u117 Z1900 117),Z3445,(R (R Z5050 u14 14) u78 78)⟩,⟨Z864,(R u126 Z2382 126),Z3756,Z5502⟩,⟨(R u71 Z1161 71),(R u117 Z2757 117),(R (R (R Z4113 u14 14) u78 78) u124 124),Z6302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6486 u116 116),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u57 Z1248 57),(R u117 Z2862 117),Z4379⟩,⟨⟨(R Z294 u78 78),(R (R Z7165 u104 104) u116 116),(R Z294 u78 78),(R Z294 u78 78)⟩,(R u1 Z1672 1),(R Z3233 u64 64),(R (R (R Z4977 u14 14) u78 78) u124 124)⟩,⟨Z615,(R u7 Z1990 7),Z3550,(R (R Z5121 u84 84) u96 96)⟩,⟨(R Z968 u84 84),(R u121 Z2535 121),Z3859,Z5978⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6741,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1388,(R u57 Z2947 57),(R (R (R Z4913 u14 14) u78 78) u84 84)⟩,⟨⟨(R u71 Z332 71),(R Z7469 u104 104),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1732,Z3337,(R (R (R Z4997 u14 14) u78 78) u100 100)⟩,⟨(R u7 Z720 7),(R u121 (R u107 Z2123 107) 121),Z3611,(R Z5233 u124 124)⟩,⟨(R u117 Z1053 117),Z2582,Z3881,(R Z6062 u28 28)⟩⟩,⟨⟨⟨Z88,Z6807,Z88,Z88⟩,(R Z1496 u125 125),(R u126 (R u121 Z2996 121) 126),(R (R Z4932 u14 14) u78 78)⟩,⟨⟨(R u65 Z431 65),(R Z7610 u116 116),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1822,Z3386,(R (R (R Z5029 u14 14) u78 78) u112 112)⟩,⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z2330,Z3690,(R (R Z5358 u90 90) u100 100)⟩,⟨Z1105,(R Z2661 u116 116),(R (R Z4079 u14 14) u78 78),Z6178⟩⟩,⟨⟨⟨Z194,Z6866,Z194,Z194⟩,Z1594,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z4954 u14 14) u78 78) u100 100)⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,(R u117 Z1914 117),Z3471,(R (R Z5063 u84 84) u106 106)⟩,⟨Z877,Z2409,Z3762,Z5565⟩,⟨(R u71 Z1169 71),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z4117 u14 14) u78 78),(R Z6342 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6546 u28 28),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u121 Z1279 121),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R (R Z4474 u100 100) u106 106)⟩,⟨⟨(R u71 Z319 71),(R Z7213 u116 116),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u65 Z1695 65),Z3257,(R (R (R (R Z4981 u14 14) u78 78) u96 96) u106 106)⟩,⟨Z644,(R u71 Z2018 71),Z3568,(R Z5171 u84 84)⟩,⟨Z976,(R u121 (R u117 Z2544 117) 121),Z3863,Z5998⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6759 u104 104),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1393,(R u121 Z2952 121),(R (R (R (R Z4919 u14 14) u78 78) u84 84) u124 124)⟩,⟨⟨(R u71 Z363 71),(R Z7491 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1759 u100 100) u106 106),Z3352,(R (R Z5004 u14 14) u78 78)⟩,⟨(R u71 Z736 71),(R Z2157 u44 44),Z3616,(R Z5301 u124 124)⟩,⟨Z1070,(R (R Z2607 u116 116) u118 118),(R Z3947 u112 112),Z6078⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6829 u28 28),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u126 Z1535 126),(R u57 Z3022 57),(R (R (R Z4938 u14 14) u78 78) u90 90)⟩,⟨⟨Z460,(R (R Z7650 u28 28) u116 116),Z460,Z460⟩,Z1830,Z3422,(R (R (R Z5036 u14 14) u78 78) u112 112)⟩,⟨(R u1 Z821 1),(R Z2345 u125 125),Z3708,(R (R Z5390 u90 90) u112 112)⟩,⟨Z1114,Z2670,(R (R Z4091 u14 14) u78 78),Z6198⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z6876 u104 104) u116 116),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R Z1600 u96 96),(R u62 (R u57 Z3131 57) 62),(R (R (R Z4959 u14 14) u78 78) u112 112)⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z7798 u104 104),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,Z1937,Z3503,(R (R Z5073 u84 84) u90 90)⟩,⟨Z897,(R u107 Z2439 107),Z3780,(R (R Z5601 u96 96) u112 112)⟩,⟨(R u71 Z1175 71),(R u62 Z2792 62),(R (R Z4151 u84 84) u106 106),Z6366⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z6390,(R u1 Z13 1),(R u1 Z13 1)⟩,(R u120 Z1224 120),(R u120 (R u117 Z2852 117) 120),(R Z4255 u90 90)⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z7017 u104 104),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,Z1614,(R u126 Z3202 126),(R (R (R Z4966 u14 14) u78 78) u96 96)⟩,⟨(R u108 (R u76 Z587 76) 108),(R Z1975 u118 118),Z3521,(R (R (R Z5086 u84 84) u90 90) u124 124)⟩,⟨(R (R Z916 u84 84) u90 90),Z2458,Z3823,(R Z5862 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6622 u116 116),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1314 u28 28) u30 30),(R u57 Z2939 57),(R (R (R Z4904 u14 14) u78 78) u84 84)⟩,⟨⟨(R u71 Z325 71),(R Z7276 u116 116),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1714,(R u126 (R u120 Z3292 120) 126),(R (R (R (R Z4989 u14 14) u78 78) u96 96) u124 124)⟩,⟨Z705,Z2035,Z3575,(R Z5193 u90 90)⟩,⟨Z986,Z2566,Z3874,Z6030⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6788 u104 104),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1470 u30 30),(R u121 Z2962 121),(R (R (R Z4924 u14 14) u78 78) u96 96)⟩,⟨⟨(R u1 Z389 1),(R (R Z7529 u28 28) u116 116),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1764 u100 100) u106 106),Z3372,(R (R Z5011 u14 14) u78 78)⟩,⟨(R u71 Z746 71),(R u108 (R u107 Z2221 107) 108),Z3642,(R Z5326 u90 90)⟩,⟨Z1089,Z2623,(R (R (R Z4059 u14 14) u78 78) u90 90),Z6114⟩⟩,⟨⟨⟨Z141,(R (R Z6846 u28 28) u116 116),Z141,Z141⟩,Z1560,(R u121 (R u107 Z3056 107) 121),(R (R (R Z4944 u14 14) u78 78) u90 90)⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R (R Z7725 u104 104) u116 116),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,Z1893,Z3430,(R (R (R Z5045 u14 14) u78 78) u124 124)⟩,⟨(R u65 Z847 65),(R u62 Z2360 62),Z3735,(R Z5407 u90 90)⟩,⟨(R Z1127 u118 118),Z2681,(R (R Z4100 u14 14) u78 78),Z6238⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6430 u104 104),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u57 Z1242 57),(R u120 Z2856 120),(R Z4291 u90 90)⟩,⟨⟨Z286,(R (R Z7135 u28 28) u116 116),Z286,Z286⟩,Z1659,(R u126 Z3209 126),(R (R Z4971 u14 14) u78 78)⟩,⟨(R u108 (R u76 Z592 76) 108),(R u7 Z1984 7),Z3528,(R Z5101 u84 84)⟩,⟨(R Z940 u23 23),(R (R Z2480 u44 44) u64 64),Z3840,Z5966⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6726 u104 104),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1364 u28 28),(R u57 Z2944 57),(R (R (R (R Z4909 u14 14) u78 78) u84 84) u100 100)⟩,⟨⟨(R u71 Z329 71),(R Z7378 u104 104),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1726,Z3322,(R (R (R Z4994 u14 14) u78 78) u100 100)⟩,⟨(R u7 Z714 7),Z2083,Z3593,(R Z5207 u90 90)⟩,⟨Z1023,Z2576,Z3878,Z6046⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6796 u28 28),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1487,(R u62 (R u57 Z2970 57) 62),(R (R Z4929 u14 14) u78 78)⟩,⟨⟨(R u65 Z421 65),(R Z7578 u28 28),(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1814 u100 100),Z3382,(R (R (R Z5016 u14 14) u78 78) u106 106)⟩,⟨Z768,Z2316,Z3663,(R (R (R Z5340 u90 90) u96 96) u100 100)⟩,⟨(R Z1102 u30 30),Z2658,(R (R (R Z4073 u14 14) u78 78) u100 100),(R Z6162 u116 116)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z6861 u116 116),(R Z165 u12 12),(R Z165 u12 12)⟩,Z1590,(R u121 (R u107 Z3060 107) 121),(R (R (R Z4951 u14 14) u78 78) u90 90)⟩,⟨⟨(R u76 Z522 76),(R (R Z7746 u28 28) u116 116),(R u76 Z522 76),(R u76 Z522 76)⟩,Z1902,Z3446,(R (R (R Z5056 u14 14) u78 78) u124 124)⟩,⟨Z868,Z2401,Z3757,(R Z5526 u100 100)⟩,⟨(R u71 Z1163 71),(R u117 Z2761 117),(R (R (R Z4114 u14 14) u78 78) u124 124),(R Z6310 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6534 u28 28),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u121 Z1274 121),(R u117 Z2865 117),(R Z4383 u106 106)⟩,⟨⟨(R Z295 u78 78),(R Z7178 u28 28),(R Z295 u78 78),(R Z295 u78 78)⟩,(R u65 Z1689 65),(R Z3234 u64 64),(R (R Z4978 u14 14) u78 78)⟩,⟨(R Z620 u14 14),(R u7 Z1992 7),Z3563,(R (R Z5138 u84 84) u106 106)⟩,⟨Z971,(R u121 (R u117 Z2538 117) 121),Z3860,Z5982⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6743 u104 104),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1390,(R u57 Z2948 57),(R (R (R (R Z4914 u14 14) u78 78) u84 84) u112 112)⟩,⟨⟨(R u71 Z333 71),(R Z7472 u116 116),(R u71 Z333 71),(R u71 Z333 71)⟩,Z1735,Z3339,(R (R (R (R Z5000 u14 14) u78 78) u100 100) u124 124)⟩,⟨(R u7 Z722 7),(R u121 (R u107 Z2125 107) 121),Z3613,(R (R Z5235 u96 96) u100 100)⟩,⟨(R u117 Z1056 117),Z2584,Z3882,Z6066⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z6808 u28 28),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1497 u125 125),Z3018,(R (R (R Z4935 u14 14) u78 78) u124 124)⟩,⟨⟨Z436,(R Z7613 u104 104),Z436,Z436⟩,Z1824,Z3388,(R (R Z5030 u14 14) u78 78)⟩,⟨Z811,Z2336,Z3691,(R (R (R Z5375 u90 90) u106 106) u112 112)⟩,⟨Z1107,(R Z2663 u116 116),(R (R (R Z4083 u14 14) u78 78) u106 106),Z6182⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6867 u116 116),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1595,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R Z4955 u14 14) u78 78)⟩,⟨⟨(R u107 Z535 107),(R (R Z7766 u28 28) u116 116),(R u107 Z535 107),(R u107 Z535 107)⟩,Z1919,Z3472,(R (R Z5066 u84 84) u112 112)⟩,⟨Z879,Z2411,Z3763,(R Z5566 u112 112)⟩,⟨(R u71 Z1171 71),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z4127 u84 84) u90 90),Z6350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z6550 u28 28) u104 104),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u121 Z1280 121),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),Z4531⟩,⟨⟨(R u71 Z320 71),(R Z7249 u28 28),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u65 Z1698 65),(R Z3258 u125 125),(R (R (R Z4983 u14 14) u78 78) u96 96)⟩,⟨(R Z646 u78 78),(R u71 Z2019 71),Z3569,(R (R Z5172 u84 84) u112 112)⟩,⟨Z977,(R u121 Z2547 121),Z3864,Z6002⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6762 u116 116),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R u121 Z2953 121),(R (R (R Z4920 u14 14) u78 78) u84 84)⟩,⟨⟨(R u71 Z365 71),(R Z7496 u104 104),(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1760 u100 100) u106 106),Z3353,(R (R (R Z5005 u14 14) u78 78) u112 112)⟩,⟨(R u71 Z739 71),(R Z2159 u44 44),Z3618,Z5302⟩,⟨Z1076,(R (R Z2608 u116 116) u118 118),(R (R (R Z4052 u14 14) u78 78) u84 84),(R Z6082 u104 104)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z6837 u116 116),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R (R Z1547 u78 78) u90 90) u96 96),(R u57 Z3029 57),(R (R (R (R Z4939 u14 14) u78 78) u90 90) u96 96)⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R Z7668 u104 104),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,Z1831,Z3424,(R (R (R Z5037 u14 14) u78 78) u112 112)⟩,⟨(R u1 Z823 1),(R Z2346 u125 125),Z3710,(R Z5396 u90 90)⟩,⟨Z1116,Z2674,(R (R (R Z4094 u14 14) u78 78) u112 112),Z6202⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z6881 u116 116),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R Z1601 u96 96),(R u62 Z3181 62),(R (R Z4960 u14 14) u78 78)⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z7801 u116 116),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,Z1949,Z3505,(R (R (R Z5075 u84 84) u90 90) u96 96)⟩,⟨Z909,(R u107 Z2440 107),Z3782,(R (R Z5606 u96 96) u124 124)⟩,⟨Z1182,(R (R Z2795 u53 53) u56 56),(R Z4159 u84 84),Z6370⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z6394 u116 116),(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R Z1229 u84 84) u96 96),(R u120 (R u117 Z2853 117) 120),(R Z4259 u90 90)⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z7020 u116 116),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u126 Z3203 126),(R (R (R Z4967 u14 14) u78 78) u100 100)⟩,⟨(R u108 (R u76 Z588 76) 108),(R (R Z1976 u104 104) u118 118),Z3522,(R (R Z5087 u84 84) u90 90)⟩,⟨Z917,Z2463,Z3825,Z5954⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6634 u104 104),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1341,(R u57 Z2940 57),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90)⟩,⟨⟨(R u71 Z326 71),(R (R Z7285 u104 104) u116 116),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1715,Z3317,(R (R (R Z4990 u14 14) u78 78) u96 96)⟩,⟨(R u7 Z707 7),Z2041,Z3579,(R (R Z5195 u90 90) u96 96)⟩,⟨Z989,Z2567,Z3875,Z6034⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6791 u116 116),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1471 u30 30),(R u121 Z2963 121),(R (R (R Z4925 u14 14) u78 78) u100 100)⟩,⟨⟨(R u1 Z392 1),(R Z7547 u104 104),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1768,Z3373,(R (R (R Z5013 u14 14) u78 78) u106 106)⟩,⟨(R u71 Z749 71),(R u108 (R u107 Z2223 107) 108),Z3645,(R (R Z5328 u90 90) u100 100)⟩,⟨(R Z1097 u30 30),Z2634,(R (R Z4063 u14 14) u78 78),Z6118⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z6854 u116 116),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,Z1563,(R u121 Z3057 121),(R (R (R (R Z4945 u14 14) u78 78) u90 90) u112 112)⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z7734 u28 28),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,(R Z1894 u53 53),Z3441,(R (R Z5046 u14 14) u78 78)⟩,⟨(R u65 Z849 65),(R u62 Z2362 62),Z3737,(R Z5424 u112 112)⟩,⟨(R Z1128 u118 118),Z2682,(R (R Z4103 u14 14) u78 78),Z6294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6454 u28 28),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u57 Z1244 57),(R u120 Z2859 120),(R Z4311 u90 90)⟩,⟨⟨Z289,(R Z7153 u104 104),Z289,Z289⟩,(R u1 Z1663 1),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R (R (R Z4972 u14 14) u78 78) u112 112)⟩,⟨(R u76 Z593 76),(R u7 Z1986 7),Z3545,(R (R Z5105 u84 84) u106 106)⟩,⟨(R Z964 u84 84),Z2507,Z3854,Z5970⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6729 u116 116),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1372,(R u57 Z2945 57),(R (R (R Z4910 u14 14) u78 78) u84 84)⟩,⟨⟨(R u71 Z330 71),(R Z7409 u116 116),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1728,Z3326,(R (R (R (R Z4995 u14 14) u78 78) u100 100) u112 112)⟩,⟨(R u7 Z716 7),(R u57 Z2089 57),Z3595,Z5216⟩,⟨(R Z1044 u23 23),Z2579,Z3879,Z6050⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6801 u104 104),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1490,(R u62 (R u57 Z2971 57) 62),(R (R (R Z4930 u14 14) u78 78) u112 112)⟩,⟨⟨(R u65 Z424 65),(R Z7586 u116 116),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1819,Z3384,(R (R (R (R Z5019 u14 14) u78 78) u106 106) u124 124)⟩,⟨(R (R (R Z779 u8 8) u12 12) u14 14),Z2318,Z3665,(R (R (R Z5345 u90 90) u96 96) u112 112)⟩,⟨Z1103,Z2659,(R (R (R Z4074 u14 14) u78 78) u100 100),Z6170⟩⟩,⟨⟨⟨(R u76 Z178 76),Z6863,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1591,(R (R Z3092 u44 44) u64 64),(R (R Z4952 u14 14) u78 78)⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R (R Z7749 u28 28) u104 104),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,(R u117 Z1903 117),Z3469,(R Z5058 u84 84)⟩,⟨Z873,Z2403,Z3759,(R (R Z5544 u106 106) u112 112)⟩,⟨(R u71 Z1165 71),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R Z4115 u14 14) u78 78) u124 124),Z6314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6538 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u121 Z1276 121),(R u120 Z2913 120),Z4391⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),(R Z7200 u116 116),(R (R (R u7 Z317 7) u8 8) u23 23),(R (R (R u7 Z317 7) u8 8) u23 23)⟩,(R u65 Z1692 65),(R Z3235 u64 64),(R (R (R (R Z4979 u14 14) u78 78) u96 96) u100 100)⟩,⟨(R Z621 u14 14),(R u7 Z1997 7),Z3564,(R (R (R Z5150 u84 84) u106 106) u112 112)⟩,⟨Z973,(R u121 Z2541 121),Z3861,(R Z5990 u28 28)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6746 u116 116),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1391,(R u121 Z2949 121),(R (R (R Z4915 u14 14) u78 78) u84 84)⟩,⟨⟨(R u71 Z361 71),(R (R Z7481 u104 104) u116 116),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1744,Z3341,(R (R (R Z5001 u14 14) u78 78) u100 100)⟩,⟨(R u7 Z723 7),(R u121 Z2126 121),Z3614,(R Z5241 u96 96)⟩,⟨(R u117 Z1058 117),Z2586,Z3883,Z6070⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6813 u104 104),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1498 u125 125),(R u57 Z3019 57),(R (R Z4936 u14 14) u78 78)⟩,⟨⟨Z440,(R Z7616 u116 116),Z440,Z440⟩,Z1825,Z3412,(R (R (R Z5034 u14 14) u78 78) u124 124)⟩,⟨(R u1 Z814 1),(R Z2342 u125 125),Z3692,(R (R (R Z5380 u90 90) u106 106) u124 124)⟩,⟨Z1108,Z2668,(R (R (R Z4084 u14 14) u78 78) u106 106),Z6186⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6869 u104 104),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1597,(R u62 (R u57 Z3125 57) 62),(R (R (R Z4956 u14 14) u78 78) u106 106)⟩,⟨⟨(R u107 Z538 107),(R (R Z7768 u28 28) u116 116),(R u107 Z538 107),(R u107 Z538 107)⟩,Z1924,Z3489,(R (R Z5071 u84 84) u124 124)⟩,⟨Z882,(R Z2423 u43 43),Z3776,(R Z5586 u124 124)⟩,⟨(R u71 Z1172 71),(R u62 Z2789 62),(R Z4131 u84 84),Z6354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6562 u28 28) u116 116),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1296,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z4567 u106 106)⟩,⟨⟨(R u71 Z321 71),(R Z7254 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u65 Z1701 65),(R Z3259 u125 125),(R (R (R (R Z4984 u14 14) u78 78) u96 96) u112 112)⟩,⟨(R Z647 u78 78),(R u71 Z2022 71),Z3570,(R (R (R Z5176 u84 84) u112 112) u124 124)⟩,⟨Z980,(R u121 (R u117 Z2550 117) 121),Z3866,(R Z6010 u104 104)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6772,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1447,(R u121 Z2955 121),(R (R (R Z4921 u14 14) u78 78) u90 90)⟩,⟨⟨(R u71 Z366 71),(R Z7499 u116 116),(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1761 u100 100),Z3355,(R (R Z5006 u14 14) u78 78)⟩,⟨(R u71 Z740 71),Z2161,Z3619,(R (R Z5317 u90 90) u106 106)⟩,⟨Z1077,(R Z2611 u118 118),(R (R Z4053 u14 14) u78 78),Z6090⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z6840 u28 28),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1553,(R u57 Z3031 57),(R (R (R (R Z4940 u14 14) u78 78) u90 90) u100 100)⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R (R Z7695 u28 28) u116 116),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,Z1834,Z3425,(R (R (R (R Z5040 u14 14) u78 78) u112 112) u124 124)⟩,⟨(R u65 Z840 65),Z2348,Z3713,(R (R Z5397 u90 90) u112 112)⟩,⟨(R Z1124 u118 118),Z2675,(R (R (R Z4096 u14 14) u78 78) u112 112),Z6210⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z6954 u104 104),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R Z1602 u96 96),(R u62 Z3191 62),(R (R Z4961 u14 14) u78 78)⟩,⟨⟨(R u76 Z584 76),(R (R Z7810 u104 104) u116 116),(R u76 Z584 76),(R u76 Z584 76)⟩,Z1957,Z3512,(R (R (R Z5076 u84 84) u90 90) u100 100)⟩,⟨(R (R Z911 u84 84) u90 90),(R u107 Z2444 107),Z3789,(R (R (R Z5610 u96 96) u106 106) u112 112)⟩,⟨Z1193,Z2825,Z4199,Z6374⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15017 ok15017)
