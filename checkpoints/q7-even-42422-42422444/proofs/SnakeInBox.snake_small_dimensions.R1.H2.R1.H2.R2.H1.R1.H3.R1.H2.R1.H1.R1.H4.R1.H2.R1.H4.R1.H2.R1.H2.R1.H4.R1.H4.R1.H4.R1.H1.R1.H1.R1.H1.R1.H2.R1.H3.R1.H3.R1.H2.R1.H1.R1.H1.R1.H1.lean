import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s40833 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440993) (lf 882780299124572168) (lf 90117)) (node (lf 15235063971) (lf 83569997676568) (lf 15235063971) (lf 15235063971)) (node (lf 8412634141899923931268) (lf 109963377180726) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500738601) (lf 1130512368053829652) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 79791760605869320014209030) (lf 83572212711448) (lf 882793497827508244) (lf 79791760605869320014209030)) (node (lf 783720904639398026) (lf 918828887084204072) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121509793800333) (lf 1117002666804314176) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007219) (lf 138004682506350) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 136348502523956) (lf 792724804620124198) (lf 11879456909)) (node (lf 97318457409680) (lf 15301640232) (lf 97318457409680) (lf 97318457409680)) (node (lf 14967005383) (lf 1026932872340865100) (lf 14967005383) (lf 14967005383)) (node (lf 3227907) (lf 138001460625470) (lf 3227907) (lf 3227907))) (node (node (lf 12416393367) (lf 13691347020) (lf 1071961177267748926) (lf 12416393367)) (node (lf 12685107373) (lf 12214255668) (lf 12685107373) (lf 12685107373)) (node (lf 14967070879) (lf 1103475376321282056) (lf 14967070879) (lf 14967070879)) (node (lf 3457325) (lf 6051225685288554807304) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1138823) (lf 3342701) (lf 6124985642184786214924) (lf 1138823)) (node (lf 125905692565667) (lf 8043618169236979400728) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 126456051843126) (lf 1646665) (lf 1646665)) (node (lf 109412288167125515646877738) (lf 1130512368188047382) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1155085) (lf 125351036780555) (lf 891813891221798932) (lf 1155085)) (node (lf 11068532859376786292772) (lf 918834384642424872) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449731143) (lf 1117012562409111616) (lf 7449731143) (lf 7449731143)) (node (lf 2040053) (lf 134701181108260) (lf 2040053) (lf 2040053))) (node (node (lf 12013756563) (lf 981884783653765174) (lf 12349341800) (lf 12013756563)) (node (lf 11363716796102272647188) (lf 7527091331768779194412) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16711950549) (lf 9150611997831264501844) (lf 16711950549) (lf 16711950549)) (node (lf 3195149) (lf 134703462809670) (lf 3195149) (lf 3195149))) (node (node (lf 6107389979) (lf 119856096428122) (lf 891820485338775620) (lf 6107389979)) (node (lf 105015844126878) (lf 954873077803057204) (lf 105015844126878) (lf 105015844126878)) (node (lf 15369789635) (lf 1103503963624030216) (lf 15369789635) (lf 15369789635)) (node (lf 3440955) (lf 891800696276959240) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 792721504743063564) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 900803495471939608) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 9150485882748046737466) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 1103489671180615706) (lf 1957999) (lf 1957999))) (node (node (lf 253969) (lf 954857688062918700) (lf 87970997207062) (lf 253969)) (node (lf 8707655931444491223180) (lf 119852807749672) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396644407632368042000) (lf 112163608428616) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 206716307161204) (lf 134702523826218) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 954846693886673028) (lf 109960223064128) (lf 7453277329477995986980) (lf 954846693886673028)) (node (lf 135802102669479) (lf 7822338316140471222316) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765696388194831515674) (lf 9150612004428334268512) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3408153) (lf 5682227753418909384712) (lf 3408153) (lf 3408153))) (node (node (lf 19059081228) (lf 136348502524010) (lf 19059081228) (lf 19059081228)) (node (lf 15235326147) (lf 1117009263874179124) (lf 15235326147) (lf 15235326147)) (node (lf 130307497435301) (lf 1103473177566429196) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211591) (lf 7010510420318724866056) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7231862348606289805445) (lf 83571943833624) (lf 101164465651724) (lf 7231862348606289805445)) (node (lf 57727112224777) (lf 8486484142194890063896) (lf 57727112224777) (lf 57727112224777)) (node (lf 981897982089117834) (lf 8486484160886587736122) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 958547) (lf 16443179168) (lf 958547) (lf 958547))) (node (node (lf 1302663) (lf 109960223064116) (lf 891800697484918810) (lf 1302663)) (node (lf 11879702695) (lf 1117004865827602472) (lf 11879702695) (lf 11879702695)) (node (lf 1531287650685190164) (lf 125357748158536) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 2105589) (lf 1130525564072607792) (lf 2105589) (lf 2105589))) (node (node (lf 12282159251) (lf 1035937874518523976) (lf 999900283486847014) (lf 12282159251)) (node (lf 136351858475160) (lf 125355869110316) (lf 136351858475160) (lf 136351858475160)) (node (lf 14832853197) (lf 138003608412254) (lf 14832853197) (lf 14832853197)) (node (lf 3309861) (lf 7305577260705321746440) (lf 3309861) (lf 3309861))) (node (node (lf 14966579351) (lf 774702702281457688) (lf 14966579351) (lf 14966579351)) (node (lf 112713432342723) (lf 868404) (lf 112713432342723) (lf 112713432342723)) (node (lf 135805726941351) (lf 137998105378828) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375445) (lf 7305703361494888349704) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 155659) (lf 3391845) (lf 8191246156226359771144) (lf 155659)) (node (lf 12013887651) (lf 819738699360550936) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 9150503894947532996662) (lf 1630279) (lf 1630279)) (node (lf 13282128667113555558440) (lf 1130488178931875862) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 900799099506311300) (lf 9060122664) (lf 999887088139354132) (lf 900799099506311300)) (node (lf 1417261) (lf 11543085096) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464460) (lf 1008918473160097856) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023603) (lf 134702523777060) (lf 2023603) (lf 2023603))) (node (node (lf 792721505079361672) (lf 425995) (lf 1071947981517602854) (lf 792721505079361672)) (node (lf 3557187619) (lf 868392) (lf 3557187619) (lf 3557187619)) (node (lf 1108007568218308758) (lf 1117004865827848268) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3318163) (lf 1130534361105285182) (lf 3318163) (lf 3318163))) (node (node (lf 101715094446217) (lf 1035944471856726100) (lf 999906881764573252) (lf 101715094446217)) (node (lf 35738356244527) (lf 1008908577555300404) (lf 35738356244527) (lf 35738356244527)) (node (lf 23623114832) (lf 138001058430984) (lf 23623114832) (lf 23623114832)) (node (lf 3211569) (lf 7231817306008113594376) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204363) (lf 3342703) (lf 7010429357724455305228) (lf 1204363)) (node (lf 1026915284114751620) (lf 900803493190172696) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874311) (lf 954865381221597242) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315742797) (lf 1130525562327777302) (lf 7315742797) (lf 7315742797))) (node (node (lf 5167751181) (lf 9329000488) (lf 7453367392674450538516) (lf 5167751181)) (node (lf 97318390292645) (lf 1116992771199516712) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 15033172032) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 1130496976098770982) (lf 8121147495) (lf 8121147495))) (node (node (lf 3556941843) (lf 12214255627) (lf 108862389223494) (lf 3556941843)) (node (lf 34638307680279) (lf 7527109346167288709164) (lf 34638307680279) (lf 34638307680279)) (node (lf 16711852185) (lf 126458065109076) (lf 16711852185) (lf 16711852185)) (node (lf 3162383) (lf 138002265931850) (lf 3162383) (lf 3162383))) (node (node (lf 120409073901723) (lf 14630871130) (lf 8781560015069509140550) (lf 120409073901723)) (node (lf 21475369022) (lf 1117002666804314164) (lf 21475369022) (lf 21475369022)) (node (lf 1035953273856082082) (lf 1130534357481406472) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3350935) (lf 6125057697579801018376) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3416479) (lf 909815095054909452) (lf 4630683653)) (node (lf 1035923583015338118) (lf 8412634115505134338072) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979607107) (lf 918836585679126586) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040911055) (lf 1130514567479771162) (lf 16040911055) (lf 16040911055))) (node (node (lf 385031) (lf 1035922481624170540) (lf 855785094336987158) (lf 385031)) (node (lf 1433647) (lf 524328) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 954873079279550536) (lf 14698586323) (lf 14698586323)) (node (lf 2056315) (lf 1103490771766001706) (lf 2056315) (lf 2056315))) (node (node (lf 30238247673875) (lf 125353386082368) (lf 909828290805055524) (lf 30238247673875)) (node (lf 135802505322663) (lf 9150503889449974857772) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510733373595) (lf 15033253984) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195163) (lf 7010393326728413020168) (lf 3195163) (lf 3195163))) (node (node (lf 6375596059) (lf 16643981323) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 1035947767908483124) (lf 14161633475) (lf 14161633475)) (node (lf 9003074083391570215076) (lf 1103486371706159116) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342663) (lf 747672311913824264) (lf 3342663) (lf 3342663)))) (node (node (node (lf 581639) (lf 83572212367384) (lf 828744804740546580) (lf 581639)) (node (lf 1400875) (lf 9150593950447406153752) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 8486511182484352008250) (lf 44535388921869) (lf 44535388921869)) (node (lf 974899) (lf 138001461280830) (lf 974899) (lf 974899))) (node (node (lf 1695903) (lf 116557292929076) (lf 828753601236353050) (lf 1695903)) (node (lf 12819226795) (lf 116555346772008) (lf 12819226795) (lf 12819226795)) (node (lf 14832803989) (lf 13422641224) (lf 14832803989) (lf 14832803989)) (node (lf 2007277) (lf 138001461477438) (lf 2007277) (lf 2007277))) (node (node (lf 13745439023113) (lf 1117002667811340360) (lf 7453376409769309945894) (lf 13745439023113)) (node (lf 34638576050203) (lf 136350985551916) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008927827197329612) (lf 1130484879457419272) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3260711) (lf 666607518621007880) (lf 3260711) (lf 3260711))) (node (node (lf 1008894837821472912) (lf 7822194189957278826520) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125908377182403) (lf 7822257256844736544822) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720846502) (lf 1130488178797658132) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490133) (lf 891813890416492552) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548883) (lf 3457383) (lf 909801898499457032) (lf 548883)) (node (lf 29139809902627) (lf 8043600154838469885976) (lf 29139809902627) (lf 29139809902627)) (node (lf 12027736546106338197510) (lf 8412670160794827784246) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 59930565173291) (lf 1130494776001740822) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 106507) (lf 102263909990440) (lf 738671708118220820) (lf 106507)) (node (lf 24741897609229) (lf 109955995041832) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 981901273039798336) (lf 5436465227) (lf 5436465227)) (node (lf 1859795) (lf 1103490771363348516) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 100059853537291) (lf 101166882226224) (lf 1812127763)) (node (lf 12550856883) (lf 94562295382060) (lf 12550856883) (lf 12550856883)) (node (lf 1745049) (lf 8486484175180238897236) (lf 1745049) (lf 1745049)) (node (lf 3383707) (lf 1130525565414785092) (lf 3383707) (lf 3383707))) (node (node (lf 10805780617) (lf 1117009264881107028) (lf 1071965575314260038) (lf 10805780617)) (node (lf 34638576148527) (lf 109955995140148) (lf 34638576148527) (lf 34638576148527)) (node (lf 17248821409) (lf 1130511267736879112) (lf 17248821409) (lf 17248821409)) (node (lf 3424565) (lf 8191047997842755108872) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597587) (lf 3252619) (lf 666609716033650700) (lf 1597587)) (node (lf 1368103) (lf 83569997774872) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 102261695447098) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315497005) (lf 1103472078994309146) (lf 7315497005) (lf 7315497005))) (node (node (lf 112711552868493) (lf 94561490010123) (lf 891794097059708948) (lf 112711552868493)) (node (lf 95119232770189) (lf 954865381221548072) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071978770998051014) (lf 126450951569472) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2040055) (lf 1130511269750145062) (lf 2040055) (lf 2040055))) (node (node (lf 46732801155093) (lf 954865384912748602) (lf 122056528953438) (lf 46732801155093)) (node (lf 11437512784544503578662) (lf 102266124582956) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1117015867118911640) (lf 8486511200076538052698) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3293455) (lf 138003608223824) (lf 3293455) (lf 3293455))) (node (node (lf 981886983952621706) (lf 1117018061242564708) (lf 130849266532432) (lf 981886983952621706)) (node (lf 4765294659) (lf 112157300195380) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 1130484879725854732) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473729) (lf 7010501413119470108680) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074084997) (lf 3539325) (lf 828752500785184780) (lf 11074084997)) (node (lf 26940786663461) (lf 8043735262827291246616) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233317385788735498) (lf 8265096210403906191418) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17248936113) (lf 1130534358689366042) (lf 17248936113) (lf 17248936113))) (node (node (lf 1187979) (lf 11543085063) (lf 891795196571336726) (lf 1187979)) (node (lf 7449485359) (lf 1026930672914726952) (lf 7449485359) (lf 7449485359)) (node (lf 1728707) (lf 8412697192288196706376) (lf 1728707) (lf 1728707)) (node (lf 2056411) (lf 1130525563669954602) (lf 2056411) (lf 2056411))) (node (node (lf 10256632912558071889926) (lf 136348770959424) (lf 765703203097755686) (lf 10256632912558071889926)) (node (lf 9076653869361651925142) (lf 9150539918246993887276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 1117018059967381604) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375389) (lf 5682263782215928414216) (lf 3375389) (lf 3375389))) (node (node (lf 10805829787) (lf 837753097467265048) (lf 10805829787) (lf 10805829787)) (node (lf 46734143692867) (lf 15033172020) (lf 46734143692867) (lf 46734143692867)) (node (lf 61029942616103) (lf 1130512367516958732) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342667) (lf 7231889363602151653384) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1630343) (lf 954846692946640920) (lf 7453178241490100633620) (lf 1630343)) (node (lf 58827831861283) (lf 1035911484293300248) (lf 58827831861283) (lf 58827831861283)) (node (lf 44535388872717) (lf 126456320278586) (lf 44535388872717) (lf 44535388872717)) (node (lf 811091) (lf 134703731703882) (lf 811091) (lf 811091))) (node (node (lf 1140957193) (lf 119856096297012) (lf 891813891624452122) (lf 1140957193)) (node (lf 16040583343) (lf 1117012562409111592) (lf 16040583343) (lf 16040583343)) (node (lf 1728711) (lf 954875278302806092) (lf 1728711) (lf 1728711)) (node (lf 1941693) (lf 16443179088) (lf 1941693) (lf 1941693))) (node (node (lf 84122774184073) (lf 13422911560) (lf 101166479114282) (lf 84122774184073)) (node (lf 105015911276715) (lf 918834384642424884) (lf 105015911276715) (lf 105015911276715)) (node (lf 12913153249393756454942) (lf 1130488177992351752) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3457321) (lf 7010438362724686807048) (lf 3457321) (lf 3457321))) (node (node (lf 123156108083344) (lf 837753097467363352) (lf 123156108083344) (lf 123156108083344)) (node (lf 125908377215173) (lf 102266795671606) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870067985174806694) (lf 1103472078591655956) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473755) (lf 7231979435594699227144) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1138821) (lf 3391851) (lf 5534689831825006821388) (lf 1138821)) (node (lf 55528894308389) (lf 100065759117336) (lf 55528894308389) (lf 55528894308389)) (node (lf 15503794375) (lf 119858981978166) (lf 15503794375) (lf 15503794375)) (node (lf 58830516477995) (lf 138001058545686) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1155211) (lf 109960491499560) (lf 747678908983590932) (lf 1155211)) (node (lf 59926672416805) (lf 7113965608) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302214727) (lf 1117009263874179136) (lf 5302214727) (lf 5302214727)) (node (lf 991349) (lf 134701180911652) (lf 991349) (lf 991349))) (node (node (lf 14161191059) (lf 918834384642424843) (lf 108864000491590) (lf 14161191059)) (node (lf 12550824083) (lf 94565113954348) (lf 12550824083) (lf 12550824083)) (node (lf 2040009) (lf 1008922871877861460) (lf 2040009) (lf 2040009)) (node (lf 3260681) (lf 1130514570432561222) (lf 3260681) (lf 3260681))) (node (node (lf 1269787) (lf 14228217940) (lf 130854232637544) (lf 1269787)) (node (lf 105015911309471) (lf 125351036977204) (lf 105015911309471) (lf 105015911309471)) (node (lf 7181475939) (lf 1103492968507588616) (lf 7181475939) (lf 7181475939)) (node (lf 3359031) (lf 792721504474628104) (lf 3359031) (lf 3359031)))) (node (node (node (lf 872488965) (lf 3449251) (lf 6051225687487578062860) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 7822320290746845429784) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 110514274869385) (lf 8043681238323460374586) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941677) (lf 1130500273828397082) (lf 1941677) (lf 1941677))) (node (node (lf 7527046280383705464964) (lf 837764098019508268) (lf 7010456384819777716246) (lf 7527046280383705464964)) (node (lf 103915460010125) (lf 102261695397928) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553310987325458780586000) (lf 16643981376) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023607) (lf 1130525563401519142) (lf 2023607) (lf 2023607))) (node (node (lf 117108257235077) (lf 102263910383674) (lf 6494019616045590200356) (lf 117108257235077)) (node (lf 101717107957911) (lf 11543248940) (lf 101717107957911) (lf 101717107957911)) (node (lf 50033349713947) (lf 126458467762266) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227927) (lf 138003608305758) (lf 3227927) (lf 3227927))) (node (node (lf 156132396138508) (lf 126453166194790) (lf 156132396138508) (lf 156132396138508)) (node (lf 97322144410151951708749891) (lf 1008922871206674484) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 107598678058756990325784612) (lf 134700912967692) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3359043) (lf 738665112659066888) (lf 3359043) (lf 3359043)))) (node (node (node (lf 13221601413) (lf 83565568262155) (lf 7305676342096147333132) (lf 13221601413)) (node (lf 57727649128487) (lf 954846691000483864) (lf 57727649128487) (lf 57727649128487)) (node (lf 8043708269824413548682) (lf 9150539925943575281722) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140753462198448) (lf 137999850668070) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 1695889) (lf 102258474123275) (lf 765699907918315546) (lf 1695889)) (node (lf 4228243495) (lf 954875276826345512) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 123158724870216) (lf 1744981) (lf 1744981)) (node (lf 2105595) (lf 1130507971886301232) (lf 2105595) (lf 2105595))) (node (node (lf 10268893331) (lf 954873081225707592) (lf 882806693175001126) (lf 10268893331)) (node (lf 136901614297241) (lf 9150593961442522431532) (lf 136901614297241) (lf 136901614297241)) (node (lf 9224362949183415074970) (lf 136354877866086) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522845) (lf 6493920521460625080328) (lf 3522845) (lf 3522845))) (node (node (lf 10671579287) (lf 981868287690604568) (lf 10671579287) (lf 10671579287)) (node (lf 46734143692805) (lf 15301640244) (lf 46734143692805) (lf 46734143692805)) (node (lf 131407143526599) (lf 137998105182220) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178833) (lf 8191120055436793167880) (lf 3178833) (lf 3178833)))) (node (node (node (lf 79790579942186610048679940) (lf 1026904284635267083) (lf 765699907515662356) (lf 79790579942186610048679940)) (node (lf 90068884532267569981440010) (lf 94561490010152) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12249124496039062568972) (lf 954873077803057216) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2023669) (lf 134705073881182) (lf 2023669) (lf 2023669))) (node (node (lf 5435957257) (lf 126453166161972) (lf 101166076919844) (lf 5435957257)) (node (lf 11215841098488869093392) (lf 15033172008) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1826967) (lf 9150566957436944203852) (lf 1826967) (lf 1826967)) (node (lf 2105569) (lf 138004682702958) (lf 2105569) (lf 2105569))) (node (node (lf 101715631349911) (lf 1035940073810214988) (lf 891817192172601406) (lf 101715631349911)) (node (lf 9224227824150620029082) (lf 1026920777309929524) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025195679) (lf 1130493675550572552) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260715) (lf 675614716265152520) (lf 3260715) (lf 3260715))) (node (node (lf 2886000675) (lf 981868287690702872) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311429) (lf 100062672191542) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500755017) (lf 1130507970007253012) (lf 66527500755017) (lf 66527500755017)) (node (lf 3277151) (lf 8191210127429340741640) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 882780300735184904) (lf 155653)) (node (lf 11476983971) (lf 1116976278525083672) (lf 11476983971) (lf 11476983971)) (node (lf 8412670170696942895236) (lf 7822338321638029361206) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731139051561) (lf 1130514567077117972) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 110510650499205) (lf 1116976279532273688) (lf 891800697082265620) (lf 110510650499205)) (node (lf 837765199746654346) (lf 1026915279751708712) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1062970472097464516) (lf 13422362688) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2056439) (lf 1103473179177041956) (lf 2056439) (lf 2056439))) (node (node (lf 10805715081) (lf 136348770959412) (lf 101166211137574) (lf 10805715081)) (node (lf 1466419) (lf 1117019159478976552) (lf 1466419) (lf 1466419)) (node (lf 14161600663) (lf 9150611993433217990732) (lf 14161600663) (lf 14161600663)) (node (lf 3252619) (lf 1130525565012131902) (lf 3252619) (lf 3252619))) (node (node (lf 88520954912905) (lf 981901276328181844) (lf 891820490707484740) (lf 88520954912905)) (node (lf 12685099180) (lf 102258876825652) (lf 12685099180) (lf 12685099180)) (node (lf 1008928926708908190) (lf 1130496974085505032) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3506477) (lf 6125012661583527231496) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1204359) (lf 3260783) (lf 6272559594774731063308) (lf 1204359)) (node (lf 125905692565637) (lf 8486340027006813945880) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453701) (lf 1116992771199942710) (lf 44535120453701) (lf 44535120453701)) (node (lf 109412288176132714901618730) (lf 1130514567211335702) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 24740152582149) (lf 125353654517800) (lf 909828289731313684) (lf 24740152582149)) (node (lf 90673421184014633310388236) (lf 954863182198259752) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7449862223) (lf 14630469696) (lf 7449862223) (lf 7449862223)) (node (lf 2007269) (lf 137999715991588) (lf 2007269) (lf 2007269))) (node (node (lf 14161240211) (lf 1035927979182309430) (lf 130854233047150) (lf 14161240211)) (node (lf 1387172460461588500) (lf 7822239236948668891180) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101239449) (lf 125358553464916) (lf 15101239449) (lf 15101239449)) (node (lf 3244301) (lf 138001997692998) (lf 3244301) (lf 3244301))) (node (node (lf 85232590957989897410068490) (lf 1117012563684425818) (lf 107759119499332) (lf 85232590957989897410068490)) (node (lf 105015575691422) (lf 981894675969933364) (lf 105015575691422) (lf 105015575691422)) (node (lf 15369789603) (lf 1130525561388253192) (lf 15369789603) (lf 15369789603)) (node (lf 3506491) (lf 87970057682952) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 101165808320524) (lf 2483134469)) (node (lf 127005875298467) (lf 9150485864056349065240) (lf 127005875298467) (lf 127005875298467)) (node (lf 50032947060803) (lf 109963645616186) (lf 50032947060803) (lf 50032947060803)) (node (lf 13503516619794991923246) (lf 1130511268944838682) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 647185) (lf 954857684640038923) (lf 87970997403670) (lf 647185)) (node (lf 8707709976289488486540) (lf 125351036977192) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728595) (lf 8043735289215570313288) (lf 1728595) (lf 1728595)) (node (lf 206716307144808) (lf 138001058709546) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 116558232961156) (lf 109955995140107) (lf 792723701350400036) (lf 116558232961156)) (node (lf 105015642841255) (lf 8412634126500250615852) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610379350227) (lf 125359358771296) (lf 122610379350227) (lf 122610379350227)) (node (lf 3424537) (lf 720652915320127496) (lf 3424537) (lf 3424537))) (node (node (lf 1302559) (lf 136348770959466) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 14227767348) (lf 13624729795) (lf 13624729795)) (node (lf 1099008066820260036) (lf 1130494775330652172) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3227975) (lf 7305658325498614562824) (lf 3227975) (lf 3227975)))) (node (node (node (lf 73735) (lf 83572212269080) (lf 101164465848332) (lf 73735)) (node (lf 57727649128457) (lf 981868288764755992) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679437) (lf 981886980462428218) (lf 1679437) (lf 1679437)) (node (lf 1007735) (lf 12349341819) (lf 1007735) (lf 1007735))) (node (node (lf 1433735) (lf 109955995041803) (lf 909815095994433562) (lf 1433735)) (node (lf 12819243183) (lf 981901273039798312) (lf 12819243183) (lf 12819243183)) (node (lf 14832804051) (lf 9150620998433449492552) (lf 14832804051) (lf 14832804051)) (node (lf 2105581) (lf 1130534360165761072) (lf 2105581) (lf 2105581))) (node (node (lf 12282224791) (lf 1035937874786959432) (lf 101166210678822) (lf 12282224791)) (node (lf 136351858475160) (lf 126455380754476) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101305045) (lf 1103458883646619656) (lf 15101305045) (lf 15101305045)) (node (lf 3162407) (lf 7453151213295266594824) (lf 3162407) (lf 3162407))) (node (node (lf 14966841503) (lf 6715389545532692463640) (lf 14966841503) (lf 14966841503)) (node (lf 125907571876035) (lf 16643981364) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143297191) (lf 1103512759985618956) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391829) (lf 792708308187611144) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 286731) (lf 3424613) (lf 891787499989942280) (lf 286731)) (node (lf 15235113123) (lf 7379517368183718068248) (lf 15235113123) (lf 15235113123)) (node (lf 12027628456416746422278) (lf 112162400469046) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13282196222757233557544) (lf 134700913049622) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 900803497552822404) (lf 3489988619) (lf 87970863185940) (lf 900803497552822404)) (node (lf 26941055131685) (lf 100059182432296) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854107422429315212) (lf 1026932871938015296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056419) (lf 101166076616740) (lf 2056419) (lf 2056419))) (node (node (lf 1204243) (lf 1138740) (lf 101166479573034) (lf 1204243)) (node (lf 3557187603) (lf 16643981352) (lf 3557187603) (lf 3557187603)) (node (lf 1843413) (lf 13691076684) (lf 1843413) (lf 1843413)) (node (lf 3350935) (lf 1130512371275055172) (lf 3350935) (lf 3350935))) (node (node (lf 10268876937) (lf 116557293109332) (lf 107764488405060) (lf 10268876937)) (node (lf 35738356244511) (lf 1035930175722176564) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101321437) (lf 855758703843328008) (lf 15101321437) (lf 15101321437)) (node (lf 3309873) (lf 7305604282303086018568) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335435) (lf 3482023) (lf 7231790286609372577804) (lf 1335435)) (node (lf 125355399856260) (lf 954846689523925016) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535120453641) (lf 981886979388473402) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742765) (lf 137998776467478) (lf 7315742765) (lf 7315742765))) (node (node (lf 81000834017446539126980612) (lf 136348502523944) (lf 882786896194338836) (lf 81000834017446539126980612)) (node (lf 103915728511147) (lf 12214255656) (lf 103915728511147) (lf 103915728511147)) (node (lf 14966972615) (lf 125351439925312) (lf 14966972615) (lf 14966972615)) (node (lf 8121147447) (lf 134702523793446) (lf 8121147447) (lf 8121147447))) (node (node (lf 5704425491) (lf 12214951990) (lf 108862389420102) (lf 5704425491)) (node (lf 34638307581975) (lf 7822257251347178405932) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711950537) (lf 1117009263874359380) (lf 16711950537) (lf 16711950537)) (node (lf 3211535) (lf 1130525565817438282) (lf 3211535) (lf 3211535))) (node (node (lf 120409073868947) (lf 125351439925259) (lf 108858631127110) (lf 120409073868947)) (node (lf 175926223028272) (lf 13422362676) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 666609718516678668) (lf 1876069) (lf 1876069)) (node (lf 3375425) (lf 6272631650169745866760) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630814725) (lf 3441021) (lf 87970326118412) (lf 4630814725)) (node (lf 1035927981061849222) (lf 8486421091800106762264) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 9150503897146556252218) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911023) (lf 137999044706330) (lf 16040911023) (lf 16040911023))) (node (node (lf 647199) (lf 94565113888775) (lf 101165136936982) (lf 647199)) (node (lf 3288719403) (lf 918844280247222312) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 9150539933640156676168) (lf 14295916739) (lf 14295916739)) (node (lf 1007723) (lf 1130512369530224682) (lf 1007723) (lf 1007723))) (node (node (lf 30238650343447) (lf 125353654517824) (lf 101166076461092) (lf 30238650343447)) (node (lf 135801968320663) (lf 112161729380396) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245066955) (lf 136354475212896) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244315) (lf 7305541231908302716936) (lf 3244315) (lf 3244315))) (node (node (lf 4228112407) (lf 16644137080) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 119853881704500) (lf 15235375299) (lf 15235375299)) (node (lf 1099008066820014244) (lf 1130507969470382092) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3162443) (lf 8781397851398063046664) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122439) (lf 900803497418096664) (lf 720660612706942996) (lf 1122439)) (node (lf 58826892337187) (lf 123155503644696) (lf 58826892337187) (lf 58826892337187)) (node (lf 59928551710789) (lf 123157785346106) (lf 59928551710789) (lf 59928551710789)) (node (lf 1007715) (lf 134703329050692) (lf 1007715) (lf 1007715))) (node (node (lf 1695919) (lf 116553870114827) (lf 765696606027989018) (lf 1695919)) (node (lf 16040452267) (lf 1117009263874179112) (lf 16040452267) (lf 16040452267)) (node (lf 14295802005) (lf 136352864600136) (lf 14295802005) (lf 14295802005)) (node (lf 2007261) (lf 134703329247300) (lf 2007261) (lf 2007261))) (node (node (lf 153933305790484) (lf 1117002668079775816) (lf 8781559997477323096102) (lf 153933305790484)) (node (lf 11585104751532957909018) (lf 837769590141796404) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1826911) (lf 1103464381204840456) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 5682272789415183171592) (lf 3309863) (lf 3309863))) (node (node (lf 123156108132504) (lf 8412490000317058220056) (lf 123156108132504) (lf 123156108132504)) (node (lf 117111747322053) (lf 8043618185729653817398) (lf 117111747322053) (lf 117111747322053)) (node (lf 1071983720075411622) (lf 134700913033236) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3539285) (lf 909828288926007304) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548899) (lf 3309929) (lf 74773770665992) (lf 548899)) (node (lf 55528894275619) (lf 8412535036313332006936) (lf 55528894275619) (lf 55528894275619)) (node (lf 113812943986883) (lf 954863183674900534) (lf 113812943986883) (lf 113812943986883)) (node (lf 59930564976683) (lf 1130496975025029142) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 221195) (lf 4295294987) (lf 6494001592850987663380) (lf 221195)) (node (lf 59926403964965) (lf 116553870114856) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436465223) (lf 1008922871206674496) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 1130512369127571492) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 100064886784054) (lf 96767761514544) (lf 10134659219)) (node (lf 12282388643) (lf 918828887084269612) (lf 12282388643) (lf 12282388643)) (node (lf 1843401) (lf 9150566961834990714964) (lf 1843401) (lf 1843401)) (node (lf 3178761) (lf 134703328591940) (lf 3178761) (lf 3178761))) (node (node (lf 12416458905) (lf 1117009265149542484) (lf 111063023091786) (lf 12416458905)) (node (lf 96111964126363120197550110) (lf 112155286831156) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1153045214564941984) (lf 891787500862357512) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3473717) (lf 738678308946083848) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597603) (lf 3375481) (lf 8191020978444014092300) (lf 1597603)) (node (lf 56627600613411) (lf 1116976278525181976) (lf 56627600613411) (lf 56627600613411)) (node (lf 57729259970569) (lf 1116994970222854202) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429720636300764741676) (lf 1130493676758532122) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 112711552835717) (lf 94567328546860) (lf 909808493958610964) (lf 112711552835717)) (node (lf 103915728511141) (lf 981886979388424232) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750412361) (lf 15435874368) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712130743) (lf 1130512369261789222) (lf 16712130743) (lf 16712130743))) (node (node (lf 3556941829) (lf 981886982677020730) (lf 6494001601647080685604) (lf 3556941829)) (node (lf 11437512784544503578646) (lf 1026915279751872556) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794139) (lf 123159932829786) (lf 1794139) (lf 1794139)) (node (lf 3326223) (lf 16442523728) (lf 3326223) (lf 3326223))) (node (node (lf 981886983751221386) (lf 15301927012) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5033730115) (lf 1117004865827602484) (lf 5033730115) (lf 5033730115)) (node (lf 59930162274341) (lf 1103464381473275916) (lf 59930162274341) (lf 59930162274341)) (node (lf 3506497) (lf 7305649318299359805448) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221568645) (lf 3383707) (lf 7453223273088327909388) (lf 13221568645)) (node (lf 22542605918217) (lf 8265096191712208519192) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813212455107) (lf 8412670162993851039802) (lf 113813212455107) (lf 113813212455107)) (node (lf 17181819116) (lf 134701181567012) (lf 17181819116) (lf 17181819116))) (node (node (lf 1187975) (lf 100059182432263) (lf 82470352060438) (lf 1187975)) (node (lf 3154468903) (lf 1035937872303685672) (lf 3154468903) (lf 3154468903)) (node (lf 1728659) (lf 9150566955237920948296) (lf 1728659) (lf 1728659)) (node (lf 2056379) (lf 134701583761450) (lf 2056379) (lf 2056379))) (node (node (lf 10256632915856606773254) (lf 1105984) (lf 828759099599880230) (lf 10256632915856606773254)) (node (lf 9076626847213796245654) (lf 116559775957036) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956933029675210) (lf 15301689444) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3391773) (lf 720657313366704136) (lf 3391773) (lf 3391773))) (node (node (lf 10805829783) (lf 83567179005976) (lf 10805829783) (lf 10805829783)) (node (lf 46734412161093) (lf 1035953265466703924) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273252903) (lf 1103492968776024076) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391821) (lf 7305676339897124077576) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1122313) (lf 954846693215076376) (lf 693635711844433940) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 126454038577176) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59928820162573) (lf 1116994970223198266) (lf 59928820162573) (lf 59928820162573)) (node (lf 811059) (lf 138002266587210) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 125353386082356) (lf 101165405372442) (lf 3288473613)) (node (lf 1450033) (lf 14630469672) (lf 1450033) (lf 1450033)) (node (lf 1728663) (lf 9150539935839179931724) (lf 1728663) (lf 1728663)) (node (lf 1810621) (lf 16845832272) (lf 1810621) (lf 1810621))) (node (node (lf 101715094462613) (lf 954875276826345483) (lf 909820590197129258) (lf 101715094462613)) (node (lf 105015911211163) (lf 954863182198259764) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913153249393756454942) (lf 134700912934920) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162411) (lf 7231799291609604079624) (lf 3162411) (lf 3162411))) (node (node (lf 1335331) (lf 83567179104280) (lf 1335331) (lf 1335331)) (node (lf 125907571875973) (lf 918834384642506806) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500755045) (lf 1130496974890811412) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490139) (lf 7305766411889671651336) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3441003) (lf 5682263784414951669772) (lf 1204357)) (node (lf 55528894341157) (lf 837753097870065688) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503777987) (lf 123157516910646) (lf 15503777987) (lf 15503777987)) (node (lf 109412288176133265261609034) (lf 1130507970141470742) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1269899) (lf 116553870016523) (lf 792714903646765076) (lf 1269899)) (node (lf 59926672416781) (lf 136347495333928) (lf 59926672416781) (lf 59926672416781)) (node (lf 6375989323) (lf 14227767360) (lf 6375989323) (lf 6375989323)) (node (lf 958565) (lf 137999715794980) (lf 958565) (lf 958565))) (node (node (lf 10403111059) (lf 918834388870463542) (lf 111063023747146) (lf 10403111059)) (node (lf 837769598262853778) (lf 1116987273641361452) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1646745) (lf 123159530176596) (lf 1646745) (lf 1646745)) (node (lf 3293449) (lf 134703462613062) (lf 3293449) (lf 3293449))) (node (node (lf 3959676955) (lf 1026940571136852058) (lf 891817186803892286) (lf 3959676955)) (node (lf 860289795624386718) (lf 7114063924) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7181492323) (lf 1130514566271811592) (lf 7181492323) (lf 7181492323)) (node (lf 3424567) (lf 101165808287752) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409359877) (lf 3473785) (lf 738678309214519308) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 8043681219631762702360) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512009) (lf 8265042167208377647162) (lf 13490512009) (lf 13490512009)) (node (lf 15906676941) (lf 134702523695130) (lf 15906676941) (lf 15906676941))) (node (node (lf 918828891648401546) (lf 94562295316491) (lf 8191048005539336503318) (lf 918828891648401546)) (node (lf 130303739076749) (lf 1116994970222805032) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396576851988690042896) (lf 8412634141893413404744) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2039929) (lf 137999850209318) (lf 2039929) (lf 2039929))) (node (node (lf 83572884127876) (lf 1116994971498381370) (lf 828759099465662500) (lf 83572884127876)) (node (lf 105015777091751) (lf 7527172396562072010796) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765696389844703002698) (lf 1117012562409242714) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3277079) (lf 1130534363252768862) (lf 3277079) (lf 3277079))) (node (node (lf 19059130388) (lf 1117019160754192486) (lf 19059130388) (lf 19059130388)) (node (lf 13356277955) (lf 1026937269984591924) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 137999447851020) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178821) (lf 6272640657369000624136) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074183301) (lf 83572212170776) (lf 882806691430170636) (lf 11074183301)) (node (lf 57727112241161) (lf 9150539907251877609496) (lf 57727112241161) (lf 57727112241161)) (node (lf 927853687049044106) (lf 116560715481146) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17181819056) (lf 134701584220202) (lf 17181819056) (lf 17181819056))) (node (node (lf 1302667) (lf 102263909990452) (lf 792721505682587674) (lf 1302667)) (node (lf 7449468967) (lf 981896874993221672) (lf 7449468967) (lf 7449468967)) (node (lf 1531287650685304900) (lf 8486529204579442917448) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2056429) (lf 1130512369932877872) (lf 2056429) (lf 2056429))) (node (node (lf 10671562903) (lf 954873077803057163) (lf 891813892429758502) (lf 10671562903)) (node (lf 12416630936) (lf 123156845821996) (lf 12416630936) (lf 12416630936)) (node (lf 9224371956382669815962) (lf 16643981418) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178789) (lf 828743704423596040) (lf 3178789) (lf 3178789))) (node (node (lf 12819095707) (lf 1026904284635398168) (lf 12819095707) (lf 12819095707)) (node (lf 55531042086981) (lf 1117019159478976564) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526567) (lf 1103503963892465676) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211601) (lf 765686710423339016) (lf 3211601) (lf 3211601)))) (node (node (node (lf 79791760533807327459983364) (lf 1026904287253135384) (lf 792721505279934484) (lf 79791760533807327459983364)) (node (lf 102816082665643) (lf 819749693805658152) (lf 102816082665643) (lf 102816082665643)) (node (lf 12249124497688531337228) (lf 981894675969933376) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2056437) (lf 138003608764510) (lf 2056437) (lf 2056437))) (node (node (lf 5436219409) (lf 9060565044) (lf 882795697656070180) (lf 5436219409)) (node (lf 11215908654132681310224) (lf 1035953265466703912) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 2023623) (lf 119860458373196) (lf 2023623) (lf 2023623)) (node (lf 3162371) (lf 1103490773108179006) (lf 3162371) (lf 3162371))) (node (node (lf 10805780631) (lf 112157300195339) (lf 909831590682116158) (lf 10805780631)) (node (lf 9224227824150619963546) (lf 1035927976698888244) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101321423) (lf 747672312786239496) (lf 15101321423) (lf 15101321423)) (node (lf 3309867) (lf 8191029983444245594120) (lf 3309867) (lf 3309867))) (node (node (lf 11208532131) (lf 1008889885857579032) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182341) (lf 1116992771199598646) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500754985) (lf 1103489670777962516) (lf 66527500754985) (lf 66527500754985)) (node (lf 3318163) (lf 855758702970912776) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 7453376393276635529224) (lf 286725)) (node (lf 12013854883) (lf 10200973336) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172895966150788) (lf 8043699250522946633782) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500509225) (lf 134700107169812) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 684626317392527492) (lf 94560953106443) (lf 909815095591780372) (lf 684626317392527492)) (node (lf 837764100167843978) (lf 94565113888808) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 990904631520952460) (lf 954875276826345536) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023651) (lf 1103475378200330276) (lf 2023651) (lf 2023651))) (node (node (lf 11879456905) (lf 425991) (lf 999890387479543846) (lf 11879456905)) (node (lf 3691421747) (lf 15435874344) (lf 3691421747) (lf 3691421747)) (node (lf 16577716423) (lf 125358016593996) (lf 16577716423) (lf 16577716423)) (node (lf 3260675) (lf 134702925938750) (lf 3260675) (lf 3260675))) (node (node (lf 101715631349909) (lf 1026937272333533268) (lf 909834889216999492) (lf 101715631349909)) (node (lf 1564735) (lf 900822184887795764) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1130500272620437512) (lf 1843297) (lf 1843297)) (node (lf 3522861) (lf 6272586614173472079880) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335431) (lf 3285391) (lf 6493920523659648335884) (lf 1335431)) (node (lf 94569074278532) (lf 9150422813661565763608) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729259987013) (lf 12214681654) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941613) (lf 134700241387542) (lf 1941613) (lf 1941613))) (node (node (lf 5167521805) (lf 126452897726504) (lf 101165002719252) (lf 5167521805)) (node (lf 11068532857727317475340) (lf 1026920777309929512) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13893198023) (lf 1026943867054456896) (lf 13893198023) (lf 13893198023)) (node (lf 2007253) (lf 1103512761596231716) (lf 2007253) (lf 2007253))) (node (node (lf 7748434236364146507923) (lf 100064887128118) (lf 107762877595716) (lf 7748434236364146507923)) (node (lf 1499191) (lf 8412535047308448284716) (lf 1499191) (lf 1499191)) (node (lf 16711852233) (lf 1035944469642133588) (lf 16711852233) (lf 16711852233)) (node (lf 3293453) (lf 1130534361642156102) (lf 3293453) (lf 3293453))) (node (node (lf 102815008776339) (lf 14630838362) (lf 999906876395864132) (lf 102815008776339)) (node (lf 860289795624386718) (lf 1026930672914726964) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15504007363) (lf 134699302060040) (lf 15504007363) (lf 15504007363)) (node (lf 3277119) (lf 999887087334047752) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630618117) (lf 3375485) (lf 855771899526365196) (lf 4630618117)) (node (lf 127005875364007) (lf 109961363914776) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979623499) (lf 7822338323837052616762) (lf 58829979623499) (lf 58829979623499)) (node (lf 1648378493627121710) (lf 1103490770692259866) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 253963) (lf 1026915279751708683) (lf 6493992586751244533782) (lf 253963)) (node (lf 8707709974640019669132) (lf 7114063912) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107603027) (lf 8412670170690432434248) (lf 6107603027) (lf 6107603027)) (node (lf 17249018041) (lf 1130507971483648042) (lf 17249018041) (lf 17249018041))) (node (node (lf 116558434312324) (lf 116553870213131) (lf 882806693040783396) (lf 116558434312324)) (node (lf 100617327796375) (lf 8486421102795223040044) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610379350219) (lf 126458870415456) (lf 122610379350219) (lf 122610379350219)) (node (lf 3490073) (lf 6272523563778688778248) (lf 3490073) (lf 3490073))) (node (node (lf 2080595991) (lf 868363) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 1008926169741606964) (lf 14161600707) (lf 14161600707)) (node (lf 1099008066820260004) (lf 1130496974353940492) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3260743) (lf 7453232278088559411208) (lf 3260743) (lf 3260743)))) (node (node (node (lf 188423) (lf 837753102903230488) (lf 909804097522712588) (lf 188423)) (node (lf 10920688686960707141640) (lf 9150566928849641881624) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 44535388921925) (lf 9150566947541339553850) (lf 44535388921925) (lf 44535388921925)) (node (lf 974947) (lf 16845832352) (lf 974947) (lf 974947))) (node (node (lf 1695879) (lf 112155286732811) (lf 87971265839130) (lf 1695879)) (node (lf 16040468655) (lf 1008922871206674472) (lf 16040468655) (lf 16040468655)) (node (lf 14295916741) (lf 126457259802696) (lf 14295916741) (lf 14295916741)) (node (lf 2105565) (lf 134702926594110) (lf 2105565) (lf 2105565))) (node (node (lf 6715326495144419672198) (lf 109960223342664) (lf 1071957877524906022) (lf 6715326495144419672198)) (node (lf 16644513944) (lf 1116987273641803820) (lf 16644513944) (lf 16644513944)) (node (lf 15101305037) (lf 1130480481410842632) (lf 15101305037) (lf 15101305037)) (node (lf 3211559) (lf 666607517010395144) (lf 3211559) (lf 3211559))) (node (node (lf 8191210140627843104918) (lf 774702703086764056) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747289283) (lf 837769590544482358) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805189808295) (lf 1130534357749841932) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424597) (lf 855785093397463048) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548875) (lf 3457381) (lf 8781541966586139164680) (lf 548875)) (node (lf 8338730055520019054755) (lf 7527091320773662916632) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 8043735279319965663286) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030211084331) (lf 137999447932950) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 900803498022609030) (lf 9328558120) (lf 1071944682177413140) (lf 900803498022609030)) (node (lf 26941055131661) (lf 102258474123304) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970472097415308) (lf 1117004865827602496) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056403) (lf 138001058660388) (lf 2056403) (lf 2056403))) (node (node (lf 1543675923) (lf 837769590141796359) (lf 909820593955225642) (lf 1543675923)) (node (lf 3959873587) (lf 819749693805723692) (lf 3959873587) (lf 3959873587)) (node (lf 1745097) (lf 136353133035596) (lf 1745097) (lf 1745097)) (node (lf 3449251) (lf 134703328395332) (lf 3449251) (lf 3449251))) (node (node (lf 12416393365) (lf 116555346771979) (lf 108863999836230) (lf 12416393365)) (node (lf 35738356211759) (lf 102261695397940) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101321377) (lf 1130507969201946632) (lf 15101321377) (lf 15101321377)) (node (lf 3375413) (lf 7453178234893030866952) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597579) (lf 3359091) (lf 7305577262904345001996) (lf 1597579)) (node (lf 1026915284114751620) (lf 981868287690801176) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259986953) (lf 1008908577555349562) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693645) (lf 1130534358420930582) (lf 7315693645) (lf 7315693645))) (node (node (lf 95117487743109) (lf 136348770959400) (lf 882786897804951572) (lf 95117487743109)) (node (lf 97318390292621) (lf 102258876825640) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714439) (lf 1117018059967332416) (lf 16040714439) (lf 16040714439)) (node (lf 7986798647) (lf 138001058676774) (lf 7986798647) (lf 7986798647))) (node (node (lf 3556974613) (lf 900822189384204346) (lf 111061412479050) (lf 3556974613)) (node (lf 65425170161703) (lf 837764095804915756) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101141145) (lf 14227947604) (lf 15101141145) (lf 15101141145)) (node (lf 3244303) (lf 138002266128458) (lf 3244303) (lf 3244303))) (node (node (lf 837756402512576650) (lf 125353654567012) (lf 1071965570348154950) (lf 837756402512576650)) (node (lf 21475369008) (lf 954875276826345524) (lf 21475369008) (lf 21475369008)) (node (lf 59930430971973) (lf 1103463281961631756) (lf 59930430971973) (lf 59930430971973)) (node (lf 3408193) (lf 6493992579054663139336) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9463472261) (lf 3473789) (lf 6272631652368769122316) (lf 9463472261)) (node (lf 1035927981531652230) (lf 9150503878454858579992) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291179273090748661770) (lf 112162668904506) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407076245678) (lf 1130525562596212762) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 647215) (lf 94565113888779) (lf 8191210135125922136086) (lf 647215)) (node (lf 3288719399) (lf 954873077803057192) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 116561655005256) (lf 14295916691) (lf 14295916691)) (node (lf 1007707) (lf 1130514568553513002) (lf 1007707) (lf 1007707))) (node (node (lf 84022336846697872777953286) (lf 126453166161984) (lf 891802893152731172) (lf 84022336846697872777953286)) (node (lf 7010591510958326464662) (lf 8412670155297269645356) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066907) (lf 9150621013826612281444) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277083) (lf 7453115184498247565320) (lf 3277083) (lf 3277083))) (node (node (lf 6375596055) (lf 83566373699608) (lf 6375596055) (lf 6375596055)) (node (lf 8338874188302428700867) (lf 1117012562409111604) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 1103489670241091596) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 828755799051681800) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1237127) (lf 900803497686532120) (lf 7010456383720266088468) (lf 1237127)) (node (lf 58827831877675) (lf 9150611964845915668504) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336231399437) (lf 9150611983537613340730) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007699) (lf 138001863934020) (lf 1007699) (lf 1007699))) (node (node (lf 7600842271574581133446) (lf 116557561364532) (lf 855785094605422618) (lf 7600842271574581133446)) (node (lf 12819226791) (lf 14227767336) (lf 12819226791) (lf 12819226791)) (node (lf 9003002017000365523092) (lf 8412670172889455689804) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007229) (lf 134703731900490) (lf 2007229) (lf 2007229))) (node (node (lf 153933305790472) (lf 13422878792) (lf 7453277332776530870314) (lf 153933305790472)) (node (lf 11585104749883086422042) (lf 100059853537332) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332690034767) (lf 1130485978969063432) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326247) (lf 720658412878348296) (lf 3326247) (lf 3326247))) (node (node (lf 123156108132496) (lf 94568200896536) (lf 123156108132496) (lf 123156108132496)) (node (lf 125907840344261) (lf 837769593363054646) (lf 125907840344261) (lf 125907840344261)) (node (lf 1108012517094375590) (lf 87970863341588) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3359067) (lf 101164197216264) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342697) (lf 999873891047030792) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 8486322012608304431128) (lf 29140078370853) (lf 29140078370853)) (node (lf 13893181639) (lf 116560447045686) (lf 13893181639) (lf 13893181639)) (node (lf 61030076801067) (lf 1130500273559961622) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 352267) (lf 9328656424) (lf 828753600833699860) (lf 352267)) (node (lf 59926403964941) (lf 119852807651368) (lf 59926403964941) (lf 59926403964941)) (node (lf 6376005711) (lf 1026937269984591936) (lf 6376005711) (lf 6376005711)) (node (lf 1728691) (lf 1103492970386636836) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 900819990092513334) (lf 104465953980478) (lf 10403094675)) (node (lf 12282388627) (lf 954857684640104492) (lf 12282388627) (lf 12282388627)) (node (lf 2040033) (lf 119860995244116) (lf 2040033) (lf 2040033)) (node (lf 3211529) (lf 1130534361507938372) (lf 3211529) (lf 3211529))) (node (node (lf 12416393353) (lf 14227767303) (lf 111063023288394) (lf 12416393353)) (node (lf 11732412989545260630046) (lf 116553870213172) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1859683) (lf 1103490769484300296) (lf 1859683) (lf 1859683)) (node (lf 3506485) (lf 747685508200841224) (lf 3506485) (lf 3506485)))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 666609717644263436) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 10201071640) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729796874249) (lf 12482773050) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941733) (lf 1130494776270176282) (lf 1941733) (lf 1941733))) (node (node (lf 774698310208405636) (lf 819749693805658123) (lf 909808495569223700) (lf 774698310208405636)) (node (lf 97318390243469) (lf 1008908577555300392) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395977) (lf 136347495776320) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023655) (lf 1130514568285077542) (lf 2023655) (lf 2023655))) (node (node (lf 5704687637) (lf 1035930178205564986) (lf 828753601907441700) (lf 5704687637)) (node (lf 11437512780695877238806) (lf 94565114052652) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909905947) (lf 9150612001129799385178) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162391) (lf 16845176912) (lf 3162391) (lf 3162391))) (node (node (lf 8043618172539877081226) (lf 15301640203) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5033746499) (lf 13690830900) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076773038304280644) (lf 1130485979237498892) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522881) (lf 7453223270889304653832) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000375941) (lf 102263909990407) (lf 828753600296828940) (lf 10000375941)) (node (lf 57727112241189) (lf 8412670144302153367576) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410416455883) (lf 8486457139288823463994) (lf 120410416455883) (lf 120410416455883)) (node (lf 140753462198448) (lf 137999716450340) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 1302673) (lf 100059182432267) (lf 738678310154043418) (lf 1302673)) (node (lf 4228243499) (lf 1117002666804314152) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 119860189937736) (lf 14698569923) (lf 14698569923)) (node (lf 1007725) (lf 138000118644778) (lf 1007725) (lf 1007725))) (node (node (lf 87421443301523) (lf 1138752) (lf 792724800862027814) (lf 87421443301523)) (node (lf 9076653869361651826838) (lf 119858310889516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675162) (lf 136354743648356) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3440925) (lf 6124985639985762959368) (lf 3440925) (lf 3440925))) (node (node (lf 12819112095) (lf 918817891967893528) (lf 12819112095) (lf 12819112095)) (node (lf 55530505183301) (lf 125351439925300) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808136231) (lf 1130514566540247052) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457357) (lf 7453250292487068925960) (lf 3457357) (lf 3457357)))) (node (node (node (lf 22541666230281) (lf 981868287690473479) (lf 738678309751390228) (lf 22541666230281)) (node (lf 90068884478223274941366282) (lf 10201415704) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551661581) (lf 12483117114) (lf 59928551661581) (lf 59928551661581)) (node (lf 679987) (lf 16442982480) (lf 679987) (lf 679987))) (node (node (lf 5435957261) (lf 125351036878859) (lf 8191210137324945391642) (lf 5435957261)) (node (lf 35737416605737) (lf 1026943867054456872) (lf 35737416605737) (lf 35737416605737)) (node (lf 1827015) (lf 116561923440716) (lf 1827015) (lf 1827015)) (node (lf 9445858999802391134396) (lf 134705074077790) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 10268893333) (lf 981896878281670732) (lf 855785096081817648) (lf 10268893333)) (node (lf 102816351084699) (lf 981884780365135924) (lf 102816351084699) (lf 102816351084699)) (node (lf 1576312102422429726) (lf 137999447818248) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3195179) (lf 7305586267904576503816) (lf 3195179) (lf 3195179))) (node (node (lf 2617548835) (lf 900803493190074392) (lf 2617548835) (lf 2617548835)) (node (lf 125908377247941) (lf 954863182198341686) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273498697) (lf 134702523645972) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539291) (lf 7453340364479616499720) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 720657313635139596) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 7379535382582227583000) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15503843527) (lf 1026920777712959542) (lf 15503843527) (lf 15503843527)) (node (lf 109412288176133265261609002) (lf 1130511268676403222) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1400971) (lf 116557561364520) (lf 792714905257377812) (lf 1400971)) (node (lf 59926403915789) (lf 426024) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449731147) (lf 1008926169741606976) (lf 7449731147) (lf 7449731147)) (node (lf 958549) (lf 1103503965503078436) (lf 958549) (lf 958549))) (node (node (lf 12013723795) (lf 954863182198259719) (lf 12349341776) (lf 12013723795)) (node (lf 1387172460461703204) (lf 11543150636) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 2039961) (lf 8486529211176512684116) (lf 2039961) (lf 2039961)) (node (lf 3326217) (lf 138001997496390) (lf 3326217) (lf 3326217))) (node (node (lf 6107160603) (lf 1035947770391609434) (lf 104460584615998) (lf 6107160603)) (node (lf 105015844192430) (lf 136347495432244) (lf 105015844192430) (lf 105015844192430)) (node (lf 7181459491) (lf 134699301863432) (lf 7181459491) (lf 7181459491)) (node (lf 3359035) (lf 855771899257929736) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483101701) (lf 3506553) (lf 747685508469276684) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 8412616101106624823320) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490495625) (lf 8412616119798322495546) (lf 13490495625) (lf 13490495625)) (node (lf 15906676909) (lf 138001058578458) (lf 15906676909) (lf 15906676909))) (node (node (lf 918828891447050372) (lf 900814492802809900) (lf 747685509140365334) (lf 918828891447050372)) (node (lf 6936768500368374268044) (lf 12482723880) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396644407632502292496) (lf 918844282260521032) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1693419988264583272) (lf 1130534359494672422) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 954846693886673028) (lf 12482723851) (lf 7010555471708161441828) (lf 954846693886673028)) (node (lf 105015777091735) (lf 900814490588217388) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765696389844703002650) (lf 14630600794) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3293463) (lf 5460866824533992112136) (lf 3293463) (lf 3293463))) (node (node (lf 19059130380) (lf 15435874315) (lf 19059130380) (lf 19059130380)) (node (lf 13624713411) (lf 1035944469373550644) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304034852) (lf 1103472078054785036) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3195205) (lf 6494001586253917896712) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221666949) (lf 774702701744422923) (lf 891813890684928012) (lf 13221666949)) (node (lf 26940786647049) (lf 116558433779736) (lf 26940786647049) (lf 26940786647049)) (node (lf 981897982156300426) (lf 8265123232001670463546) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 17181802672) (lf 138000119103530) (lf 17181802672) (lf 17181802672))) (node (node (lf 1433739) (lf 4295393291) (lf 101165808435226) (lf 1433739)) (node (lf 7449600047) (lf 1026932871938015272) (lf 7449600047) (lf 7449600047)) (node (lf 1531287650685304852) (lf 1026930673317609544) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2056413) (lf 1130514568956166192) (lf 2056413) (lf 2056413))) (node (node (lf 12282175639) (lf 981894679258415176) (lf 909828290939273254) (lf 12282175639)) (node (lf 16644513974) (lf 1026915280154820652) (lf 16644513974) (lf 16644513974)) (node (lf 15101305051) (lf 138001460928574) (lf 15101305051) (lf 15101305051)) (node (lf 3195173) (lf 7010429355525432049672) (lf 3195173) (lf 3195173))) (node (node (lf 14966579355) (lf 1116976278524985368) (lf 14966579355) (lf 14966579355)) (node (lf 97926090784102505085681668) (lf 15435874356) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 127008828350631) (lf 1130525561656688652) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244369) (lf 828759097586614280) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79791760605864921497911300) (lf 1035911486507892760) (lf 101165808386068) (lf 79791760605864921497911300)) (node (lf 102815948431523) (lf 837764092583575592) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713566560397) (lf 1008916274136809536) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 16442982504) (lf 2007267) (lf 2007267))) (node (node (lf 9731940489) (lf 7113965579) (lf 90170691747876) (lf 9731940489)) (node (lf 11879702701) (lf 125351439925288) (lf 11879702701) (lf 11879702701)) (node (lf 1630359) (lf 9150593979034708475980) (lf 1630359) (lf 1630359)) (node (lf 3187075) (lf 1130512370872401982) (lf 3187075) (lf 3187075))) (node (node (lf 101715094462601) (lf 1117004867103031372) (lf 999903583229689918) (lf 101715094462601)) (node (lf 9224218816401005428890) (lf 100062672109620) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101321375) (lf 1103473177297993736) (lf 15101321375) (lf 15101321375)) (node (lf 3326251) (lf 675614717875765256) (lf 3326251) (lf 3326251))) (node (node (lf 11476967587) (lf 1026904284635496472) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172896167502018) (lf 12214337590) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57731273269289) (lf 882786899080019988) (lf 57731273269289) (lf 57731273269289)) (node (lf 3342687) (lf 7305793433487435923464) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 548869) (lf 3539297) (lf 891787498379329544) (lf 548869)) (node (lf 15235080355) (lf 6863008534118911098904) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172896167501956) (lf 8265060179407863906358) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13282196222757368004680) (lf 137998642053140) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 7379382255801213173892) (lf 94567328481320) (lf 87970862989332) (lf 7379382255801213173892)) (node (lf 837765199679471754) (lf 1116987273641295912) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1062962225558880396) (lf 981896874993221696) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023635) (lf 1130500274499485732) (lf 2023635) (lf 2023635))) (node (node (lf 11879587985) (lf 1105972) (lf 91270203375654) (lf 11879587985)) (node (lf 3959857203) (lf 136347495776296) (lf 3959857203) (lf 3959857203)) (node (lf 14966907031) (lf 126457528238156) (lf 14966907031) (lf 14966907031)) (node (lf 3293443) (lf 138001460822078) (lf 3293443) (lf 3293443))) (node (node (lf 10805780629) (lf 1026937272601968724) (lf 107764488208452) (lf 10805780629)) (node (lf 35738356244535) (lf 954865381221548084) (lf 35738356244535) (lf 35738356244535)) (node (lf 23623114846) (lf 134702523547656) (lf 23623114846) (lf 23623114846)) (node (lf 3178801) (lf 7010456377123196321800) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597575) (lf 3309935) (lf 828743704692031500) (lf 1597575)) (node (lf 125355869642914) (lf 102264782405656) (lf 125355869642914) (lf 125355869642914)) (node (lf 40136939708425) (lf 136351656640566) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742821) (lf 137998776270870) (lf 7315742821) (lf 7315742821))) (node (node (lf 5167489029) (lf 126453166161960) (lf 7305793440084505690132) (lf 5167489029)) (node (lf 11068532859376786243596) (lf 100062672109608) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14966972619) (lf 1117015860944044096) (lf 14966972619) (lf 14966972619)) (node (lf 2023543) (lf 1130534359360454692) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 1116992772475125814) (lf 107762877792324) (lf 1220629)) (node (lf 34638307680295) (lf 9150404810258172526636) (lf 34638307680295) (lf 34638307680295)) (node (lf 14295834777) (lf 9150621005030519259220) (lf 14295834777) (lf 14295834777)) (node (lf 3326221) (lf 134703731048522) (lf 3326221) (lf 3326221))) (node (node (lf 120407194820755) (lf 14630469643) (lf 1071964470836527172) (lf 120407194820755)) (node (lf 175926223028272) (lf 1035937872303685684) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007331) (lf 137997836943368) (lf 15504007331) (lf 15504007331)) (node (lf 3309887) (lf 87970057879560) (lf 3309887) (lf 3309887)))) (node (node (node (lf 2483200005) (lf 3391869) (lf 891800696545394700) (lf 2483200005)) (node (lf 819750800901554310) (lf 7822338305145354944536) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979639883) (lf 8043699252721969889338) (lf 58829979639883) (lf 58829979639883)) (node (lf 1648378493358686254) (lf 1130512368456482842) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 385035) (lf 1026915282369413164) (lf 828753600967917590) (lf 385035)) (node (lf 8707709976289488437388) (lf 136347495432232) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1745107) (lf 8486457146985404858440) (lf 1745107) (lf 1745107)) (node (lf 1153058410315284664) (lf 1130511270018580522) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1237015) (lf 119856096297024) (lf 891813892295540772) (lf 1237015)) (node (lf 105015642742935) (lf 918828889097732140) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510733439179) (lf 1117015860944126048) (lf 121510733439179) (lf 121510733439179)) (node (lf 3522841) (lf 828739306377019400) (lf 3522841) (lf 3522841))) (node (node (lf 4228112411) (lf 1138794) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 1026940568519524404) (lf 15235342531) (lf 15235342531)) (node (lf 1099004218327990436) (lf 134702523580428) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3293511) (lf 8191102041038283653128) (lf 3293511) (lf 3293511)))) (node (node (node (lf 319495) (lf 83567178874891) (lf 5682272796012252938260) (lf 319495)) (node (lf 10920940892388331929636) (lf 119856968712216) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 59928820162635) (lf 119859250413626) (lf 59928820162635) (lf 59928820162635)) (node (lf 974931) (lf 134702926397502) (lf 974931) (lf 974931))) (node (node (lf 1433759) (lf 112159514787892) (lf 6493992588950267789338) (lf 1433759)) (node (lf 11745452199) (lf 1026937269984591912) (lf 11745452199) (lf 11745452199)) (node (lf 14832804037) (lf 1117002666804592712) (lf 14832804037) (lf 14832804037)) (node (lf 2105533) (lf 104465953677374) (lf 2105533) (lf 2105533))) (node (node (lf 1253401) (lf 109958276907019) (lf 882796793409601574) (lf 1253401)) (node (lf 1531963) (lf 11543593004) (lf 1531963) (lf 1531963)) (node (lf 14832804045) (lf 1103463281693196296) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 8191020976244990836744) (lf 3227943) (lf 3227943))) (node (node (lf 88521290481808) (lf 7527046284777389129752) (lf 88521290481808) (lf 88521290481808)) (node (lf 125907840311491) (lf 7527109351664846848054) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108016365720846534) (lf 1130485979774369812) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3473749) (lf 882806691161735176) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 286739) (lf 3506533) (lf 8191264170624869285896) (lf 286739)) (node (lf 1351717) (lf 7822239225953552613400) (lf 1351717) (lf 1351717)) (node (lf 12027736546106405347334) (lf 8265096208204882935862) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 59930565173323) (lf 1130493676490096662) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 1138699) (lf 100059182333963) (lf 6493992585651732906004) (lf 1138699)) (node (lf 59926672416811) (lf 4295393320) (lf 59926672416811) (lf 59926672416811)) (node (lf 1695823) (lf 13690830912) (lf 1695823) (lf 1695823)) (node (lf 2056371) (lf 1103489671851704356) (lf 2056371) (lf 2056371))) (node (node (lf 1812111379) (lf 837769595577647158) (lf 93469226631210) (lf 1812111379)) (node (lf 3691405347) (lf 837764092583641132) (lf 3691405347) (lf 3691405347)) (node (lf 2040021) (lf 8265123246295321624660) (lf 2040021) (lf 2040021)) (node (lf 3514795) (lf 138001863278660) (lf 3514795) (lf 3514795))) (node (node (lf 101715631349897) (lf 116557561544788) (lf 108864000032838) (lf 101715631349897)) (node (lf 35738356211743) (lf 12482723892) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101304993) (lf 1103489669972656136) (lf 15101304993) (lf 15101304993)) (node (lf 3391797) (lf 693629114774667272) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335443) (lf 3391859) (lf 7453151215494289850380) (lf 1335443)) (node (lf 125355869642884) (lf 1026904284635594776) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729796874309) (lf 1026922976333267002) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693613) (lf 137999447965722) (lf 7315693613) (lf 7315693613))) (node (node (lf 112709673787525) (lf 1138728) (lf 891794095449096212) (lf 112709673787525)) (node (lf 103915460059301) (lf 918836583665713192) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040845519) (lf 15301640256) (lf 16040845519) (lf 16040845519)) (node (lf 16712130791) (lf 1130507971215212582) (lf 16712130791) (lf 16712130791))) (node (node (lf 5704458261) (lf 918836587893719098) (lf 10738270288) (lf 5704458261)) (node (lf 65425170161687) (lf 9150422824656682041388) (lf 65425170161687) (lf 65425170161687)) (node (lf 16711753881) (lf 136353669906516) (lf 16711753881) (lf 16711753881)) (node (lf 3260687) (lf 1130534361910591562) (lf 3260687) (lf 3260687))) (node (node (lf 981871590588432522) (lf 1117018060974129252) (lf 122052770775120) (lf 981871590588432522)) (node (lf 1597507) (lf 1026932871938015284) (lf 1597507) (lf 1597507)) (node (lf 59930430971941) (lf 666609718919331852) (lf 59930430971941) (lf 59930430971941)) (node (lf 3440961) (lf 828752500516749320) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000343173) (lf 3506557) (lf 6493992581253686394892) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 112160387203096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385855918090) (lf 8043735281518988918842) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16040960177) (lf 137999044902938) (lf 16040960177) (lf 16040960177))) (node (node (lf 81605370723245044590002182) (lf 1116987274916986924) (lf 882787997316579350) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 981894675969933352) (lf 4228259887) (lf 4228259887)) (node (lf 1794259) (lf 8265123239698251857992) (lf 1794259) (lf 1794259)) (node (lf 1007675) (lf 138000118448170) (lf 1007675) (lf 1007675))) (node (node (lf 10256524826167014998022) (lf 136348502523968) (lf 828755801064947750) (lf 10256524826167014998022)) (node (lf 9076653869361651925158) (lf 954857686116761644) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245001371) (lf 126459138850916) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293467) (lf 8190984947447971807240) (lf 3293467) (lf 3293467))) (node (node (lf 6375858207) (lf 819738698689347608) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 14630469684) (lf 1613893) (lf 1613893)) (node (lf 61029942616135) (lf 1103490769752735756) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244363) (lf 7010528434717234380808) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1368199) (lf 918817896196046872) (lf 7305604288900155785236) (lf 1368199)) (node (lf 58827831894059) (lf 125354526933016) (lf 58827831894059) (lf 58827831894059)) (node (lf 59928551710733) (lf 125356808634426) (lf 59928551710733) (lf 59928551710733)) (node (lf 1007667) (lf 138001998151750) (lf 1007667) (lf 1007667))) (node (node (lf 1187857) (lf 119852807651339) (lf 882806692369694746) (lf 1187857)) (node (lf 16040452263) (lf 1008926169741606952) (lf 16040452263) (lf 16040452263)) (node (lf 1827027) (lf 8486457149184428113996) (lf 1827027) (lf 1827027)) (node (lf 1941725) (lf 138002266783818) (lf 1941725) (lf 1941725))) (node (node (lf 153933305774088) (lf 13422362635) (lf 891813892698193962) (lf 153933305774088)) (node (lf 105016045559979) (lf 900819985864507444) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690034719) (lf 1103466580228128776) (lf 53332690034719) (lf 53332690034719)) (node (lf 3408169) (lf 6272568599774962565128) (lf 3408169) (lf 3408169))) (node (node (lf 1008894837821472912) (lf 819738698689445912) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 112713432342661) (lf 9150422830154240180278) (lf 112713432342661) (lf 112713432342661)) (node (lf 1108016365720617126) (lf 137999447916564) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391835) (lf 101164197412872) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1106053) (lf 3359083) (lf 1071931485487693832) (lf 1106053)) (node (lf 55528357437477) (lf 819738702179123224) (lf 55528357437477) (lf 55528357437477)) (node (lf 127007486189767) (lf 8265123229802647207990) (lf 127007486189767) (lf 127007486189767)) (node (lf 61030076604459) (lf 134702523662358) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 614411) (lf 109960223064104) (lf 747678907372978196) (lf 614411)) (node (lf 26941055082509) (lf 125351036878888) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 116555346772032) (lf 7449747535) (lf 7449747535)) (node (lf 9224480056518695862450) (lf 1130514568150859812) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013707411) (lf 918834384642424839) (lf 107764488863812) (lf 12013707411)) (node (lf 12550824099) (lf 1026915279751774252) (lf 12550824099) (lf 12550824099)) (node (lf 1843353) (lf 8486511196778003169364) (lf 1843353) (lf 1843353)) (node (lf 3227913) (lf 1103492972668338246) (lf 3227913) (lf 3227913))) (node (node (lf 6789122479188201341064) (lf 14227767307) (lf 12348883024) (lf 6789122479188201341064)) (node (lf 105015911309487) (lf 119852807749684) (lf 105015911309487) (lf 105015911309487)) (node (lf 6913040483) (lf 1130512367248523272) (lf 6913040483) (lf 6913040483)) (node (lf 3522869) (lf 765699906710355976) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1089541) (lf 3424633) (lf 8781316788803793485836) (lf 1089541)) (node (lf 56628540203047) (lf 7527172385566955733016) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512069) (lf 7822320309438543102010) (lf 13490512069) (lf 13490512069)) (node (lf 1941709) (lf 1130496975293464602) (lf 1941709) (lf 1941709))) (node (node (lf 918813498284261508) (lf 819749699509993516) (lf 81370840432660) (lf 918813498284261508)) (node (lf 103915728511117) (lf 1026922976333217832) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750363153) (lf 868416) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577781943) (lf 137999850012710) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108257235091) (lf 102261695397899) (lf 747687705076613156) (lf 117108257235091)) (node (lf 101717107957927) (lf 1116987273641459756) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909840411) (lf 125358956118106) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211543) (lf 138004682096720) (lf 3211543) (lf 3211543))) (node (node (lf 1812111373) (lf 15301959780) (lf 1812111373) (lf 1812111373)) (node (lf 5570617411) (lf 981901273039798324) (lf 5570617411) (lf 5570617411)) (node (lf 107598678076773038304280612) (lf 1130488178260787212) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3547567) (lf 8191093033839028895752) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 136348770959367) (lf 828755799320117260) (lf 11074117765)) (node (lf 26940786663433) (lf 8486457120597125791768) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410282221763) (lf 954865382698156090) (lf 120410282221763) (lf 120410282221763)) (node (lf 15973843120) (lf 134701315784742) (lf 15973843120) (lf 15973843120))) (node (node (lf 1433745) (lf 100064886702132) (lf 747685509408800794) (lf 1433745)) (node (lf 7449468971) (lf 13422362664) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 9150593976835685220424) (lf 14698569875) (lf 14698569875)) (node (lf 208915397509228) (lf 1130534359763107882) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 100615582834835) (lf 918844284475113544) (lf 855785095410728998) (lf 100615582834835)) (node (lf 9076653868811560468630) (lf 1008900881645305900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029609626) (lf 15435907174) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3490077) (lf 6272559592575707807752) (lf 3490077) (lf 3490077))) (node (node (lf 14966595743) (lf 954846689523728408) (lf 14966595743) (lf 14966595743)) (node (lf 55531042054213) (lf 1117018059967332404) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214755541699262988326) (lf 134699570298892) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490125) (lf 765686708812726280) (lf 3490125) (lf 3490125)))) (node (node (node (lf 40134926082057) (lf 981868290979348504) (lf 747685509006147604) (lf 40134926082057)) (node (lf 90068884532267570048622602) (lf 136349643374616) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12249124497688531386436) (lf 136351925076026) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 111830139851395718072385586) (lf 16845635664) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3288473609) (lf 125353654517812) (lf 747687708834709540) (lf 3288473609)) (node (lf 35737416572945) (lf 1117015860944044072) (lf 35737416572945) (lf 35737416572945)) (node (lf 2023647) (lf 981896876067078220) (lf 2023647) (lf 2023647)) (node (lf 2105593) (lf 16443179112) (lf 2105593) (lf 2105593))) (node (node (lf 88520954929289) (lf 1026932871938015243) (lf 101166881767472) (lf 88520954929289)) (node (lf 9224227824150620029098) (lf 1008906378532012084) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101321435) (lf 1103472077786349576) (lf 15101321435) (lf 15101321435)) (node (lf 3244331) (lf 7453160220494521352200) (lf 3244331) (lf 3244331))) (node (node (lf 2885984291) (lf 918817891967991832) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289221) (lf 1026920777310011446) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273498665) (lf 138001058529300) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211615) (lf 855758701360300040) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 1597573) (lf 3506539) (lf 6051198665889813790732) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 7822257240352062128152) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486430125394151096454) (lf 125356540198966) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 109412288176133265261412394) (lf 1103490770423824406) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1663115) (lf 119856096297000) (lf 855785094202769428) (lf 1663115)) (node (lf 11068262641749675245580) (lf 100059853537320) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6375989319) (lf 1026940568519524416) (lf 6375989319) (lf 6375989319)) (node (lf 958517) (lf 1130525563267301412) (lf 958517) (lf 958517))) (node (node (lf 14161207443) (lf 954863182198259723) (lf 122058140024926) (lf 14161207443)) (node (lf 1387172460461703188) (lf 819749694476828716) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101239497) (lf 1026937270387376212) (lf 15101239497) (lf 15101239497)) (node (lf 3178765) (lf 1130525565549002822) (lf 3178765) (lf 3178765))) (node (node (lf 6107127827) (lf 119853881704459) (lf 891820483728162884) (lf 6107127827)) (node (lf 105015844192414) (lf 524340) (lf 105015844192414) (lf 105015844192414)) (node (lf 15504023779) (lf 137997836746760) (lf 15504023779) (lf 15504023779)) (node (lf 3391803) (lf 882793497022201864) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630585349) (lf 3539321) (lf 765699906978791436) (lf 4630585349)) (node (lf 88859811120685952419553286) (lf 8486403077401597247512) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 110514207752328) (lf 900822187169611834) (lf 110514207752328) (lf 110514207752328)) (node (lf 15906480301) (lf 1130507970409906202) (lf 15906480301) (lf 15906480301))) (node (node (lf 139275) (lf 918828887084204043) (lf 101165808402454) (lf 139275)) (node (lf 8707709976289488486564) (lf 116553870213160) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396644407632502259728) (lf 9150503904843137646664) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1693419988264583272) (lf 1130500274902138922) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 116558434312338) (lf 12483387450) (lf 7305703376888051138596) (lf 116558434312338)) (node (lf 101717107859607) (lf 109962706092076) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765696389844702937114) (lf 136354072559706) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3326231) (lf 5534653800828964536328) (lf 3326231) (lf 3326231))) (node (node (lf 156132396138508) (lf 15436177510) (lf 156132396138508) (lf 156132396138508)) (node (lf 14161584323) (lf 116555346772020) (lf 14161584323) (lf 14161584323)) (node (lf 125909316706469) (lf 1130493675819008012) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162439) (lf 828753600028393480) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221798021) (lf 774702708119928856) (lf 909828289194442764) (lf 13221798021)) (node (lf 57727649128485) (lf 8412697165899917639704) (lf 57727649128485) (lf 57727649128485)) (node (lf 981896882577490058) (lf 8412697184591615311930) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 958563) (lf 138000521756720) (lf 958563) (lf 958563))) (node (node (lf 1695883) (lf 9328656436) (lf 855771900465889306) (lf 1695883)) (node (lf 11879702699) (lf 112157300195368) (lf 11879702699) (lf 11879702699)) (node (lf 12544308434414017740820) (lf 9150611991234194735176) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056381) (lf 138000521101360) (lf 2056381) (lf 2056381))) (node (node (lf 10671546515) (lf 1026930675263766600) (lf 101166210482214) (lf 10671546515)) (node (lf 136351858475160) (lf 9150611975841031946284) (lf 136351858475160) (lf 136351858475160)) (node (lf 14832853205) (lf 138002266234954) (lf 14832853205) (lf 14832853205)) (node (lf 3227941) (lf 7231790284410349322248) (lf 3227941) (lf 3227941))) (node (node (lf 12819095703) (lf 10200875032) (lf 12819095703) (lf 12819095703)) (node (lf 97926681079912863791333380) (lf 136347495776308) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805726941383) (lf 134699570495500) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342673) (lf 7010555456314998652936) (lf 3342673) (lf 3342673)))) (node (node (node (lf 79791760605869319544422404) (lf 83569997447179) (lf 855771900063236116) (lf 79791760605869319544422404)) (node (lf 6862972516324592599178) (lf 94562295316520) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793849485) (lf 1026930672914726976) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007251) (lf 16845635688) (lf 2007251) (lf 2007251))) (node (node (lf 10805715085) (lf 9329000500) (lf 765703206855852070) (lf 10805715085)) (node (lf 11879686289) (lf 1117018059967332392) (lf 11879686289) (lf 11879686289)) (node (lf 2023575) (lf 123158993305676) (lf 2023575) (lf 2023575)) (node (lf 3195139) (lf 1130514569895690302) (lf 3195139) (lf 3195139))) (node (node (lf 10268893321) (lf 13690830859) (lf 104465953521726) (lf 10268893321)) (node (lf 9224227823600260169882) (lf 1116992771199516724) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14967070927) (lf 1130494775062216712) (lf 14967070927) (lf 14967070927)) (node (lf 3375405) (lf 720660611901636616) (lf 3375405) (lf 3375405))) (node (node (lf 12013838499) (lf 1035911484024455192) (lf 12013838499) (lf 12013838499)) (node (lf 7822338331541218279556) (lf 7822320307239519846454) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500738633) (lf 1103490770289606676) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408225) (lf 7453367386077380771848) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p40833 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1afc9a0c6d7106a2124423477190561dc2931c01b03650e7e99b839e8d831a643604d5d85c2498a3ced2190b0d0e7e3ce839f1c7e1b44369893903621eae0e88e688f3b1eac3ce8bf88fdf21243f7479d861a2f8434f8b090d920dac3ce88530f1a19ec34586db26811eae584867b0d161b2436d86d3073a35743d5830d06d61e74429878d26832f8418e820f043217146a947ab8da60e745848d5d0d922df4183836b0f3a214c3c687ab063a0e9c12f8f06a47b48f43ce4837907220da99fc731019d1b0636084c5106a13743f1c8490fc54cf634f8307063d4cee1438ec4a66f4cdc8ea53399c6a38fc34786830da638241ab832b17da4cde6128387196d1c46388879ca66b0c1c18e533383b60e92998c1d124f108be0ec822ea65f026c36886d3022a06ca996ce370c2e3922995c10302ee02128e7d1cf1ae14ca62578582a64f1b4c0ef833d07494c9607e92c0a6474a4c7175253822a494a990c1fb04494c7e1318e4ea4db035406d926ca63b0bcc98dc6d90db6197298cc06d03be0cf40b25301a602383298bc0cf25361dd23b9c8410ee54b5617992d4a62b03f404253138da23b349038ecaa62320c43b3530f9b7637bc0db8e2ea61b05f4042530b90621c5a984c6d11b36481c6cb530780ca053a964c06525914c16429879ca6071b449038f1c8f131a7c18e92450d7d1c863c48720a603071471752ff8eea1e263c482f8a5fb3ad42ea8f18a5f7210c3905271a4e20be297cc6d11c6a39242ea92071c8d472633b86d7239220b297bcf1d0a0e3cc297ac76525e7210c3ba52cda59a1d9a978c06725c14bbe39488410e3d4bb602c80b8a58f03cc14b82f8a5830264960470b893a128478c47098f92033c38587328dfb1d8c3b586fd0e121c4c3e392c6a5d71cb40674703819e1ca439686fd0e061c4c3e192c7a58e01f2974c0cf081a1cb4973c8310f854b9603380691d654b8e0f98286a5c307e411d52df8baa4b761da8410a5b700bc143422f813608ba96cd2071e3d4b5e03c800302994b5636d86d90cb14b4e390878990861e22968c1d51cc94b2e96580cea59f20c439c52cd90621cb2965c72f23f20532964c0cf0e5a1c0c39c81528f171c243c552c7800e1032962c093012a38da961c09924d91cd64208734a583013405a52bf80f249be067926f0e254af6176806f0676091a3a6c8250e994aee3698203050d4ae6369833b07394ade17483a0a5074a0c3b152b5838a0532959c2ed06a54ac64208762a55f01ac04252ad8da60e82955c8430e914aa6369925ca54f0b1c952c1fd050d4a8e42087bea543124c03481c9253f033c39687030f86102a94ec0cf0e924a6e421872aa533075494bc6d3252b0b8c1d052678d1e1a0c036806f06a6499a949c6d3252307541d0528f819e1cb43818739029d494e0ed9252a51b015c05a528b8e764a264128768a50f053403c92858e6a4a0e4208712a3df027c8f752818e121daa93fd2070a1149f602680849033212440c52738ed6033c3848730845f1b4c3689272844f089c00e822ea4f71b4c19e839ca4f31b4c3689277813606c293ac1f9047149ce08d81b4a4e3033c3c3926f90821ca2936c055016949ae368849f093649a679292071e5d499e36980e101c60e92932c06f05da498e0fd8246a4c301ac045525f80de0bb40fd8248a4bb035406b83a0a4b71b6c36c8652a4b3007c92bc0330449211642286d6a4ab040c04252538da61b4404d81b4873f1b4c1cec39f01ce0e72928c6d305e2193407483a0a49f08141038696a49b05741a9524b879e1232924c6a90bf21af2923c1a10375491641a878f90921e3a386c8370e1a1ebc1d3524385e60e9a920c7b3075148fe10080348e231c443d5523d8e221eac1d4433387520ccc91dc7ab0f33214c3cc52398f220ea438687aea46f0c7c8f8c6d723e21e4291ac6990d8148ce2b086f4a4631d543f2c8390fc91d160b7870f8e1e1d12917c05b04511e8e3f988050f451fb642987eca45b1fb44298832a457041c18052298e1a1e6c19952278da60de41bd8317050148963aa922390721e42910c02f006216a290fc20b05d60a0290ec2e904fd486e1738280a43320dc41c8800a42f006c01883fea42b07fc0fe91fea4270de48ff9211813a07f41748280a41f07f4157827ea41b141c2808124a41701ac0828084a413045c09d5207813e12941e18460a40b044c09d5203827600bc115520185f21d8c420878686fb1b4c1c0837ca3ff1b4c1be51fd81b203a40f451fb8f8a47e6412873aa3ef02741be8930a3eb037c0728034a3e71b5c40591f19072212a100c1ff04021a5a8f7c4a708c147b60c2813aa3d7040c0e991e982ee079a8f3c6530cba0b948f2c4af01d9478e2b28488a3c3124425e51df8206074c0bb81e8a3bb040c035818f0109476e081806b032210f404351d9830e14c20f8c565091907ae0f880d503d52cde59b83811865475e07381eca3ab1b4c63a51d380d6041404451d18f7e21043ec51cf9b3614dc6d151cd8dae0e9c42388490f59472e29d86d70fda47264298844a38f1a6435f85b7106a20264248808a38b1b5c3c0882b1099470e2b286f4a383178c8d951bf824606ba8dec6910d0e17b42f382ef048d46ee34c86050d8546e634c86ab0d8146de26584cd006946d634c86c10cd20c728d9c20305ce093a35ec6990d79) (ReplayFast.packedGroup 6 0x127425093829d1b3b0c9ae8e8c85f70b6c03180f705f52b6e1438e5c9253022c07389291cbe2b6c9918e3e9cbf075c0f18e6895b724a493f80e715b6096c78392931cfd2b6e0738147125249ac93f80e901b61b74368868f0d061b6c3698e5f06ae4a2497182cd05a64dc4762828726d600cc6e584611e02122477f84690a6e2b6a971d33b0222024c0e180e901ce038403186d11e0203e424a80cf0e521cac3968841108620c438986ff0f9a1d9c11d85cd0c9a3c242ea8efd240e3bfc29b92e3075e001c9d2c41f084201f2971c0d501b6018c00a844b006e00e423180b71b9520be424882f0ced4a2699d81110386018c944939b04714a2607480e701b61b7436886db0da60b341698ed91d8a0a1c9b580331b96118478084891dfe11a45504e5f822249fc07380630dba1b4436d86d325260e7419292891ce614dc97182cd05a6397c72e936b1b7639dc244846915b54b8e031811103864b8c9cdc76b0ff61cf40a95289838603a407380db0da21b4c2308033050e054c72e873b05a64a2493a526b9e064a4c73d4929a4fe051c045868f0d060e141958357125249ac9cd8aab04b63ce29cdc32b05b24e6a9d1c1f906d24e861448272a737075c08881c300c6054c39d88250ed24b8c9c2c25b1cfd49ae72681d71c5d24a699b832b270a0b649cd89290ad6051c04581c300c61b7436886830db61a3428492071c92126c2228c0b2742033c964872d001e20c43b3823924d612229d0c08b01f2392a9cdd38503421b4c5f8527f828e022c07386d10d1e1a0c3468e351cb24a4c0eb83571d5e3ae49cd927f273f1b443699385070e319a9cdce5903ae3ae4073808b1c6a03a406d86d10da64e6c75482870066118475a8537273b1b44651539b9cb2075c75c80e7028e4a4c757808b1c6a1b4434186d30d1a0da4615927f8a6e49fc75a539980b64e3e0c6813aa6e7018c129803d00f14cee07380db0da607cc0fc933aa69f13d477e4ea79dae4d74753526b8116039c12b82530f574d3c71c408ba6e607440ee822f01d2039c9b093990f56022c251849f24d64de69c7864c8f571b44341868d012a025c93f8ecc81174d840e88e5d03a208bc045939b0f564de40ed81c301d2039c07080db00c61b4436981b3005e00c40858461029a1cec412872f0f8a033c16a82d704923bfc78485cd0bc64b7477e539b83a24e4a9ccc1d103ba39ea3d5c1d103ba1eac73d539781d2039c24c849d1e3e3cec9c8c5e30c991eae3d59373a6e6074472c538980c600fc219807a8f5703a407380db0da21b4c3d5849b0946127c935864d0bc64e2478c47ab8f564d840e893911cb94e5616e8ed6a7234e443e188310e5a07440e18063012a0b54067939381f239da9c8d391064a074407480e701c2036c3688247006611847395391a6c206640ba81d12722185c72e539183a203a40738e810c9a018c2e692dd271f178c737538d884e10329c5c5cd04914e26230803103654b8e07380db0da649d411c92d7a5c63972943c06325ae1fec3b58239001e001494352d780c61c6c39e92d6a70f128c9355373a70e4dcc11781db0d1e1a0c118835715554b36966823ea70f096c0e88e7ea70b1b4460c53839ce6481c7375381a6ba3b529bfc8250f494df672e935d1ca94dce9b9937885f7033c39488410f0e0bea9bdc28906014de611781d11c194dde9b58db4a6eb1b4424d849f1c46481c710537383a2076c1958e688f57076c3d553719db20cac70a529b802a033c94d86fe8ef71fec3bd4e878da63a1c75f92a5813a4a929b7c2e50c994d760fe935ca3db016c8f6536d8f521f229b5c0990da60ab414152efa5de033a9b4c05705624d9e0fe8224a6cb1cac067536385ca194a9b0c09d0f214d7e9a583aca6bb1b4c04e82a905094af60fd92bca6b706dc6e55359a6161c8a9a9c36904e54d263699338a68f01bc6ae533983b64a5298fc09504e54aee324925a8363026c36886d305c20c0406a81b0a4c70bd41d6525581361b44369926282eb01d499881749bd30b7c14347918da64d1a0bac39f02ea01d40398de906b22c243698c75196e2f846ad869f060e1e4418e825d04c20eb43da86c30f6e20fa3c8cb09073e01d403981751bd232dc5f083591ab61a7c3cb87910f6e20e441f87af075a098c3614de9845e1a3c341819724a60d423cfc8490f3d05d603a8a75045e022e7068169265e37ba03ace2f02ea022c6f480751ae201ac027925480eb01d471c931f161105d6584808b1bd201d471c8175263e35c20bac1891c7901d60458de900ea01ac02781050316021203acd71161201d49a4839f067e38f203acb0926a605d403a81671c7e018c99c82e11c5e041c18082892576079a9abc7df26ab1ea439352bb9c12072c341868d01b6075c95d8e4d1c6e4b1416a8509073e0c9436892071c92126c067872b0e5a210c41887750e7209d40078152a6a74a647174175811637a41cf868f0d0629d40c6817506a11c963bd87fb0e494d4601c803d1b6e4d3e719934d82020ad4180408b811638f40c98e2ea51b026408082b525194d2e41b87ae81172f8471e83652696022c6b8534b873e2c2453a81691c120cfc9a4ce3504b6393a045c1270dba19ec346806b14b213b4292805301154d1e10182e7050d280652c8a01025e2efa52cc12d026a29629a2c12d17c14d0e17082468d7f)) (q (ReplayFast.packedGroup 6 0x70c03192d7019e4a4c8e4876aa52730f41c88185011603a407380e101b61b4497c846125260ef47214e6d88c611723b5c76b011606149b092c5187a070c031839125ae033c39588430eea1d246f783690346003c99d4def830a18569b08e5c8653183430a83288ed706149b0808b258a0e4496b8c3d0386018c067872b10861dd40d0872d10624dc4736819f0e721dac0f093231c1a37bc0a7c169029d4c8e045818526c24b146dd8e5d1caa49b40fb93a09cdb397472a81f7052209ca3b5c1a1030a4d841c892d7070a30f498d808b258a070c07480d501ce038406d86d11d02397473d93230ed639b41de8460a6e3061420480e701c21a2c34181fb26e14cee139828926754dc62f38248a6774c6c996c0d501ce0c02991c063019e1cb441887c30e56210c3ba8427076210342e6824903e64dec13952f9830a4d84045817525c74cb472852d98c2e114296bc2d527294a4e39688310f860ebc0198063084e4e2c2064c3d8722128424f8f3b03ae3a021c8c409263606149b0808b01d2036c03986dd0cf61b4434586db0da60e4424f849909263cc47678e4b1e6a3ca40f1842d08ba118478083bd06d210fc2e18f0f091a30f42d8928d1d350e4607480e70c9a17340c2808b26c24b140e180db00c61b4494983911daa3cd416a842b019e4b5c39684bb1062118c3e1845d081a0ed47964391a52603a4073864d0b9a022c0c29361258a070c06d8063085a4b5c96c840f258a070c07480db0da21b4c3e187c510622094396873b019e0b5472e8e371d9e074c25d8e1308c6044422e81531d9a0e4429b8c66a5b3018c07481c3030a4d8404592c501ce19342e69293085a4b8c0eb92d91da14b8e03180e9038606149b0808b258a039c32685cd252610b472e92d985aa033c399936d00c6103a96bc6d10fba1f7c41887a90f861ccc20680cf075e0ed416a84611d994a4e0c2808b252638fc95c8e3ca5274a4c78381d51cfd4a4e07480e70c9a17340e18063085a4a4c7348f0103a6386c088840f0f7e1f1442088250fb21cec25f814f0b0a4b460b381eaa527061495c92d0a5134c2c3ee527f8c2e31d2939c2d506d2004400981a3089209e2935c033048d472620486830d1a3a1e0e981d70a111c0e03187029c571274368926b094638aa194c32f06524722715c4a103ae384270ad2071e551c2e3858f2509323cba17dc729019d06160c281d31cb206140e9928905f639ea56dc0e901ce1934368868b0d0617b4798920709223caa17dc18503a6022c17d8e2e92534b1471b81f90e610bee70a892901d2039c17d864d0b9a06140e981c300c61b440498adb27261cc424d849f27052b6e07380db0da607cc0fc8ada9c2b06140e993849bcf10ac25f4929830a074c0ef892905b239a2494c18503a6396217dc18503be0bec196c32d05b60b74757432d9d7a0b6478442fb830a074c7408929030a077c944808b0da20bec75c8f031c9a0cb476883691bce12742508e11a5b23caa6f3c32d1da207e40458e4d0126070c07480db00c61b44067872b0e5a210c41887750f8609e430b8f2b240e118478f83af077a17549c68f10865b022c7268093038603a407380e101b6018c36886d3050e00cc0f981fd08c23a7c7958253007a127439880cf0b9a17543948f1f1082385217dc929030a074c0e18063094638446f38e2b0126033c39688310f860cb472c80e724e60bec12b82531d0d49ce0e980e701b61b4c96b4ed98a6e328a17dc4a30386018c04980cf0e5a20c43b3872910821e1c0ef81d304720c9476c82fb1ce614dc9cf4ed981ce036c3698ec51db20a0c14482f885f7024c25186d119460bec29b8edc9c5706140e9808b1c5d379e0c281d30116379c7174e11894624a404581c301d2036c03186d11c2205d471a8e2b258a38dc99680cf0c2e481c230872d25f2391c1d783bd1062390c3e1938c9c57022c0e180e901ce038406d80630da60a1c9b5935d006607cc6db8e33012200e412980cf0e621ca42e685d51082391c70ac713274938462518929030a074c0e180630126033c396872f106220943e187f91bce0cb47398e0f8a6e15d2196c0e901ce036c03186d10da611042308033075e0ef41438ec71d520cb49894de7894624a40e180630126033c39688310f8606140e981df01d2036c368876b240e11841d783bd00c639647378e6d065b17549c64327865a0c9c8e4476b8da21b4c3b58e68925306140e993928ed739cc1b486170a6e318a0c2d2891252022c0e180e701b6018c3698e091c2238a4049927f26ea0614709828703fa383c129876b1c5a0b6c6f3873101ee03c49bb8e149bcf1744715476b9252022c70492891c52036c07486d301ce061470982871c2207f4707825326ea49fc04981c300c619342e692930e620b646f34731a4e608ea0c2c929251238a49ba8e1124fe022c7048093038603a4073806305a60614716864d0b9a4b8c11d876b0ff61cc4067929381f2389a0c2c9291c224a2471493750116382436881851c4614dc70ec6171a79379e70d92931c19061693f808b1c12024c07480db00c61b44903845d08c238842318031003e0ebc1de85d51c3a00fc213840d0f7e1f0442088430f761bfc1ee801509b2043c6f38e0d1c32061409e52e384b638aa944c92903c2075c706527f81ce036c36981f303f20a1c709526b8da2) (q (ReplayFast.packedGroup 6 0x191a147d2991ce5067692d86d10a6a067404f9207095211742308f1f08c60ebc1de8f11007e109c798809300c603e4249828f05920b9417782f11dc23ae47818257038e0612147c49301f219342e684bb23a239b20cec5351e5614e46b081a10126018c3648f3101f212440ce82c905ca0bbc17882eb1dc23ae47818ed104ae07e40e380cf0e561cb442188310eea1d9c938827924ea0a3c30c8326833b14d47958f310922022c3698329033a3b446ea81c707423c0a6eac64d0b9a14d4795849101f2024c03192a11e0637547158f1f27223ae479c82d303f24b5e12d87309c57124403183b51c554a8632685cd092203e4049806305aa033c395872d108620c43a487750f861d9c9398e6d1e3e4e4475c92e11e7139b60318e2b885610320cec5351e6203e4049808b00c61b4c04e879105060a1c75c8289004a07f40768e9f05fe094c77082cd033a49c2194c5351e563cc41948f031bdf1b4c04583a09bab3cac24880f90126018c3e188310e5a033c1658ee1253239ea0cfc19f00290ca629a84ad1e3e10ac06c80df092203e40d0809300c6071c1948ed105aa033c394872b1082210c3ec87750976118c222846508d209dc7888ddd05124bb2194c0630da61e441438eb903fa0b641948e9e8a6b375417882c901d6037429b86d10a6a4a4c77f8f0108c20ebc71545359baa0bbc17282c901d6037429a85370392068404980630da237bc736920708ba118423183af077a4a8475b8edf1e3a3c3c12b80f7093e00fc2138185830a033a950c1c90126018c07c84951c56033c78587290862472642087d9097539b603186c91abe3ca476e8eb501f212540fc8257019e1cc4394872b0e5a210442188310f0e1dd43b382f904f208e4315859b064d37be6ea82eb01c614dc0e48dee9bab022c36e86d10db21b6c8e48dd5013e39b26eacdd50a6e022c36983a11dfd47266ea85370d061a3425684a9254214226eac08b0dba1b4436c86db1baa027c2548e6d88ba118401393709bab39b416a92d70a6e07240d0809300c649ac79480f9092a033c395872d108620c43ba87c30ece375432685cd26463c649c88eb5065607e41204dd59e52125406f80e51ba939b629b81c901261b448e48e6d013e12a40138460a5af01b40d0808b0dba1b4436c86db1cda0b5496b809f09521174230937181da0ef424693278202197296bc5370392024c0318f2901f21254067872d10621f0c3b392d70c9a17349918f1927223ad479692e184b64b82991c49525f3018c215840ea5af024c29b8f2901f207240318495019e1cb441887c30e56210c3ba806d01be375606c84ad1e3210ac96b8dd504e54b66008840aa5af018c0f9801303f210349c58eb49bab1b7436d82891baa02d405d80590905375636e86db0da612246ea80a9189939b629b81c9012647248ea8defa62637bc73651c98da63ca47668495013a1e44143839103e607f48e452a19dfe0bc49938eeea3ab1b4c04e82eb050e00cc36884a908c147260318f191e523ad474b84ad01f2125416c82530c9a17343984def893e14dc049808b0dba1b4436d8391013e12a422e846100660ebc1de848d1bde03fc71580ed1e130bac767439180c61b4c7668f29013a1e4417580f907213afe1758e818bda1932736c53701161b7436886db0da639cc04f84a908ba118401983af077a12346f78e2b1d9e0bac1434e2b812603e421592a09bdf1b4c16482cf01da0a1c0808ebe87230a1c2158eb503fa0b6474b8329819e094c01e81858e5a4c2c03e408b81160ca407c8e4b1bde1b443698c670722075419480f9030a0da47804185830a0ca407c93611d9d37be6f7832901f24c0c79483910a6e0ca407c81d71e6138769c88f1c9bdf47241c8d3930653061404580e901ce1b441c883291c8e481c9c892f886530e44045818526c24b140e180e901ce018c1948e2b03a607540eb8def26e2033c395872f108620943a487750f9a1fe48ea93910da2475490392d71d0239b408881a306d2387477f4e819c5a3a0478452d7a626383c76851d59c423b2c77e8e8182220da40d14e6d9c36388c93992d89c57061419493610ed639747348c3d8da21b4c3d2c36918cd1cce39980ce86530e44045818526c24b140e180e901ce038406d80630da230f40e981d503ae4a4c6f78e8726e2033c39788250f4a38ac73692071d0249ac1b486c924fe3cac6af853523aa0ca41ca527f86d21b4c93f526b9c5214dc7114e819e7614dc9344e6da6c23a1c1b486d11e3e14dc78c839508c20c949354e2b811606149b092c501ce03a41c88c3d03aa37bc0e1806303ae4dc4067872910821f6406d86d127223c8c78f8f1d086a14dc25d8e6d1e3137be6f782d505ae3bf49c88f089bdf4d847628ecb27224b5a61ecc3d264638ac7404c3da6ea078c0c29361264637bc96b8c3c9bdf4dd499181a10722022c0c29361258a070c06a80db00c61b44067872b10861d243ba87cd1bde39bc9038e811cbe39cc9398617089a09dc23180a9051202ec6dd53759cf60e44368853727054dc607480e70da24cec9c38f1f272e385299dd3911e3e125478e52698da249a2991c391030a03a40739378a5271b4477e8f03240e14dc77f4e87a62614dc7684c3d9d8a0b5c784439188121a0c3468e87072206143b5d2b91cc90e4673481850722022c9b092c5187a) (ReplayFast.packedGroup 6 0x6743c392e126350a3e147931a9d030bbc740428f833e3c941478ee09de7066436993011cd23b6e1a383a4851f3c9404586d1033a1e1c2c18de7033e3b6c1478efe9db7018c3c3819d0da2022c2c185850856124c76d4e81892619342e68ef29ac3128420480631ac20ebc1da91e125fa3a0420751e18da2472e04f84609ac312840318d6108213c963c384091e1f130492d4ef38f7e103a76dc3b508161efe3df88410fb212fa3c8c42b00c60ed42054787833a1d8e257925a8e2f0cac30b8bec888712ac78e419f833a067c07c808b0da2110c3c346fb80de0b840764443833a129c22146c99bb23c5476744c18d161a0c3c84443833e03e407880f7033a14e47948edf1bb23c5493f8ece833f067404586d10d92129c2c18443033e13046f3931a8983027c368819d094e11841de92071e16022c2c1858508ba118c75986fb25c23b6c78e8257007e018c218807d0e2e20c43ee84c08df71b44903844124d2125c78e419f88861b440ce808b0d92129c2c1819f0db21b6c25084931e6e1bec6f3865c8df7027c36884a708c20ef41d78031004e4b8416a80930116018c75b8edf1e1e07e412b803f084e01f438988410df61d8c00a9275021e04441928e071c4e05940b98ef288871b440ce808b0d92129c2c18585013e11841de83af08ba118c903819f05aa071c0498063019e1ca4396884110621f643e184431e164c0c784c4310971379e04f86d108c20ef4013845d0db60b84076810103e1110e03184430816109c78746c9833a1b249b88de71e113c8e17793909bcf06743649371091e127424884471bce3cdc1778e1c9bcf0e1434786831e3a141c1ab93368d93067c0ce86c91bce49fc784c4f51e31379e364819f05aa024c0e38063019e1ca442087d9033a1c2c6f38f231dba3c247588f190a0e388a791c6d10116160c2c2931b05c238749c884bf086a3c8a784c6d1033a022c38585830b0a067c16a8093038e018c067872b10861dd439488410fb20da42b58edd03f209e42228eb123c23b8e97b8e269d63071c04992a09bcf13d47924d5f80c619342e692d71e691c2e25584af1e491b260cf82d50126071c03180cf0e5a20c43e1872b10860da40ce856b0d921c2c93f8d5f1d02379c2054e8188563ca26f3c7750126004c1db82790c1a472a6dfc0d901d60c02385c6d90db61c2c32e47878b06163473b470b833e0b5404981c700c6033c39488410fb2067404586d10f0e0b843858f2f095e160c79485851bcd1c2e0cf82d50126071c03180cf0e5a20c43e1872b10861dd43a4819d24e6110c38547878812067434586830f0e3cbc257879185ca3a023c3c19f05aa024c0e38063019e1cb441887c30e56210c3ba8749033a49cc221870b05ca3cda385c0630a7210442e6864d1e6d14e62578f368887018c221419f838e0674049819f088214e438591d50f0e49a424b93028f0f12842498f368e17110498984931d9d14e636884a7013e11841de83af004e00cc903838500c61b4c385879123aa0a1c19682df019e1ca4396884110621c4c3e185391b7e1e1c7594dbf80c6102c20884270baa3ac2385c6d10116129c2c18585013e11841de83af08ba118c22093131d8e36fc21387bf10821f6425c8ece833f0674784819f09ea1c2a0cfd2ed05ba071c0ce809300c6033c39688310f86067c9b08ecd1dc613d47654ee3a6c20ed46dfc0631d9e110e215840a833f4bb416e81c7033a4b7c0cf8443033a071c0498dbf1dbb13d47594dbf85ba018c0678dbf01c613d43c3c09d0e5a20c43b3872910821e1c38982dd0116018c3698edb04ae3b741448285005e07cc0fe82391d260c9419593731c42059c0b24edd85ba0be26dfc09d0da60a0c14484f50e5221043c382dd1db6095c17c444385ba024c0e38063019e1cb441887670f8610242218eb525fa3b7412b823b00261042221c09300c6033c39688310f860ed4221840b08563ada221c3b500c6033c39688310f863b8a0cfc09d0126018c067819d0da60b7c9ae8f1505060a1c14481f3033e13d478c872b10861bfc39488410e3e024c0318e931ba200f4221419f8126018c067872b10861bfc6df803d26d63ad41da819ea6d7018c2ea82530e6136fe39588430dfe024c0318e971b7e0ed401c819ea5bf0b7404981c700c6033c39688310f863b3475492df1d96141c9b552df80c64b7a976c19d1e120e1434786830da63b5c797809d0f223af4976870b088e141c1ab8e2d065606845f652ed9dae02743c88ebd070a0cb40e3809300c6033c39688310f864bb47928507254238b2976c3b525da10ac79b52ed80c6102a753c72d10621d9c39488410e263b5c04e87911d7a0e14196808b00c61b4c75382df04a607d49b982870472059c012802f064a0cac0b28e2c9e13071c049808b0da212bc2c1858525da4d8417793911d964ddc7848ed50f7e10b442087d9097e3b3a9bcc32b250d4dde9b88f1926eb124478e53718932124c79452eda5da4c6a9b5d2a11c253c26257806307220ed4208840b0b9a10ac784864ca5db12bc970c68b0d060b9432684f50bd94a8608891d186564b2278ac2df26d53c4604592969dc7175420844438652110c0cf4ee19e02375695c8ef29ac3175475b461987423bf229cc0631d7a3c947718f1504ae00fc213807c8a6b118c25d4329807202aa193c7fb104e)))) (q (q (ReplayFast.packedGroup 6 0x14e472e80cf06d2067c4998c3908ba11841f0843e8e170cb438592990ed51c2e92d832d26c2067436886d3095e12b43ad870b1dfa1e94765475b838e0724781470b8126018c3ad80cf0e161d8c16a8ee88ec70cb49b0870b1d851d6e38584a908561e1c774470b895a12bc19682e100de1a0c3468649049a186619f85088a7339a416a8e5c833f1cb441887c30e56210c3a48e2b1cda067c77f432d81161b4c94a832c88874b34067439185a649d2196c3911e020e440ce808b065a123c22192e10c32128479b4443891e1b4422193871e76128424e8e151349110e24786d10982481c798849b1e510cb60e383910126018c385844325c20cb4067872d10621f0c79b8d611dba1c2c1c88443038e024c03192e1065a033c39688310f863cdc6b0856b1d623b8a221c19d0da21a2c34184ab095e14e42218eb70be21d8a385c1c70126018c1c8870b0eb60cb4067872f104a1fe479881c7033a15d23adc08b09820b9403892971d6e3b3c16c81f91abd1c2e0e38391033a024c03186d10da6037c075870b065a033c39488410e261d6c75b8c6706d23b3c364935d050e0a0c01c8e9b003a00bc0f9828904a64dcc10e8167025a04ec70347638baa34e2385c1c70722024c03184a9095a3ca475b8f1d076a0b64067872d10621f0c208844f8ba63cd21c8c3910f92113c1c8808b0da21d8c2c192e10b0a4d3c21587bf0e1537be3e08dd190861f32227c391089e1f262478493092e12449709268889f0e4422792e1065a13d43e44dc3813a0b7c07647c9a5c2024c0e38063019e1cb441887c30e163acc75884f91c411e4604f845c8e17018c21587c88ae70da4499444f838e0e440498063095612bc253832d019e1cb441887c3089e3acc3c88eb4889f024c0e38063019e1cac42187cd0eea1ca4420871f094e12ac07580df033a1b4c2b9842b0e163c646f7844f0896185c0038dd08ae7024c0e38063019e1cac42187cd0eea1d2439488410e2612bc25584a7033a15cc78c8def1b86112a2b9c093038e018c067872d10621f0c39588430e9206742b9836925b2068a2b9c093038e018c067872d10621f0c75392df0baa4d743818e2b04a63a5a1c8c0930da20e447498de10ae63c0c7578efd039201c4903925b01160b9432692970b9a3c1c762843505a63a8a6f0c6d1092a124470845739d260e440ce808b0da21b4c6f0832d134a01c42b98c6713520da47548e5905be3a3608380ec8ae71b449038093038e018c067819d0da63aec74687a50e5e20943fc872b10861f340e3819d012615ca746c42100e2024c0e38063019e1cbc41287f90e56210c3a4819d0da20ebc0088013083e068c2e683690e623ac403b82530aea299c74681811c513aee368819d0da64a843d286d100e21cac42187cd033a024c0458cd51d764c4c225843708ca3b1a950c72b10861d2439488410e26071c0ce80930116018c003801100f601f40d1816704a60da49be8ee1820e079a4d2c6d10da6319c4d283691d963aee16f92969bc3067404586d10da61304172864d00e2481c2e692971dc2378475d8ea9086a0da420c8c389bc3071c0ce80930116018c36886d305b2033c39588430f9a3a8c21a8f2d1daa112c23483691bc224cc08080ec9d47018c067872910821f6425d8f2f04b6094c7968ea308d24d346f04f2f80c6033c39488410e2601f400287309dc3071c0498063000e3b8475d84351d523cbc16a80cea52f1b4c04e828324e70bfc0764f2f8116018c39488410e261f6403d84bf02ce161472c8f0b820e07a2770c013038e024c03182d9019e1cc4395825b04a6210c7968ea30e921dd493993809d270e447498efd095a496a2b9c6dd0da21b6c7708573096a112c67d93131e2a1222770cf2b1da2112c78a84691bb93a4e1c88063033a3b842478093038e0cb40678e930e5e20943fc8f0b038e123c758857509fa38a2785c1c7091e15d475c4e93833a1b443698eb318ce0da4765935d1d26094c5794ee1838e123c07580df01261b4c25484ad1e323acc16c80cf0e521cac42088430e3e1d243ba87cd1bde112c00392731ba33b2c78a82831ba20a240554def85b2036406f809308c611942348f0b1ba23c5402c8ecb274602e26e1c1c70126018c003927300fa3b2c129935d1d250e4604980630812124c215839109820cb46f78f030392370a6f7c40907221304196842b0926024c03181c71b87033c39688310f861f26204840b081e0ebc1da91e125fa3cba1c8c3911e063abc0e4925b09260674049806309523bfc1da87c91c56174c78347c98f821f0c42188310f9a1cb422580cf08d20b4c6e58f151d890e4624984090126018c0e38391065a12c4067872d10621f0c39588430e921ca442087d90e26071c06c80df0856124c0ce80930116018c368840b081e0ebc003801108be01ec0d1846302ce0da425c8ea70b0a17540f48e58872312a40e380eb01be10ac249809300c61b4c3c380cf05aa0b641c88ea9076a3c54141840b1b860a243e4846926aa0ca23c3c0630e561cb442188310e921f0c205819f838e06740498011076a068c1b48390833b022c369819f033a03dc07c8f01252a3b7a30cc4f51e390a3e92d82f11bdd06760cf8787051e067492d808b0da60bbc7918618833b022c36c86db1dc2067494b86589e4b13e41a9419d851e06740cf934e9dc3) (q (ReplayFast.packedGroup 6 0x1ce22b9c08b0da21b4c8e785731b1911764d4808b08ba47ac6b845718f4a059222ec4af1352022c2b8845d23d6368a2b8c08b23d6366a22ec4ad25ca123c4d4844f051e4b1429b845d10861cac3e087f7019e1d8c2b8858523bd1e9600d932a8ec714dc25692e5091e022c6cf8d97076a1f242b8445d8a6e12b4247806d0f9a1e940bb87631e023bf41da844b08d211746e547a58a6e022c36886d30f4a36324d4ce2f135213f426049a9889e12bc7348e730ec639ea3e4c4b708151d8e29b8c3c8d93022c6ba444f80da0a3c962808b1b063b347548067089e3b5c24e8e5d02ee1d8c36480ce8ec73b3476b849d1d52019c396872f106220943e187f90f921d8c76847c99d9a3b5c24e8e0f1c6d1b263648ece8f5705c404247638a0e3b2c1da814f0821113e0458d83020a01b41728e5d02ee113c260864d01da006439cc419010d113e7668ecf09223aa4033808b1b060a3c96284af095a113c06786c981ea371422ec04d2629113e7668ecb076a38dc76885370922022c6c192c50e56210c3e6844b08ca11a47638dc500a64c52147c28f05aa0b4c757428f8ec63b120d8c4af0981022e147808a82eb05d4716408b81164c6a0cec4ad0a11066e04a92c88117022c92d41758c2e384a0a7ced70baa3aa2045c19b0116113c0cd808b1c06053c0ba819b036a06740d884c108ba13d46f041b18336022c79186fb1c8e0bfc0d8445d85ca053c32685cd02ea38540cd808b00c61a3c34184c100e213d494b89a5065a0d5c1178e351c9e0b6412d8928833b10240ce84c0836b1b7436886db0136026404f8db709121184724419d8336022c37d810705fe06c4717414f83361a0c34684af095a06d40a7819d1c9506d60cd84af134a12b424780e501be3854172808b00c61b443698d5f1c8e025416a822f036a033c710810b022a1cb4700883102d21ce40a68e1106563aca0a7c19b095e12b425486830d1a053c724819d845e14220a7c45d26c2066c25789a5091e039406f8e1505ca022c03186d10da61b2411781b5005e042c08a82490b9a38ac0ce87c505aa20947098df30e76053a364c09708ba4d84215819b095e26942478e1505ca0bcc0318e3705aa1f2406784690e5236dc42087131c9e4d443d5826100f911760cd84af134a12a424780df1c2a0b9404586d10da6117475a8d611c920b6404a8de688bb066c25789a5091e037c172808b0da21b4c22e81b5005e0a1c36482d50ec70b6475446c9876a025c2158e1500c64a7a22ec19b095e26942478e151c6a0b640ce85d31c9d05d60cd808b02ea113e93c8e3e82eb066c0458e031c2a113c0cd808b08ba05d479192791c8d05d670a844f033605d436e86d10db6130490386c9013602647248489088a2602364c6d11c2a113c260920700e21174172864d0b9a1b2416a80950336022c03192e101da26946f08107019e1ca442087d90ec63ad479684351d451d8e70a819b02ea111425d84351cfd11761728e15089e19342e686c905aa02540cd80630da21024249842b09821d8c4d280cf13521ca4396884110621f643e193230976393479584630136117270ac19b011603e4701d2791c95113e0cd84af134a12b4254848f01ca037c36482d5012a022c03186d10da6033c39688310e72113c7088e031c9608bc0da8e27021604540a78e069c23066c04580630da21b4c723822f036a3884017810b022a38040b4814d064a4d0a701c19b0116018c36886d31352392411781b51c46042c08a814f1c05113e364809505aa066c25789a5091e018c067872b10861bfc25684a901be38547088eb7089e3ca270ac095033605d404580630da21b4c7238eb31e3206d40fc84490216045400a803b1c0138460cd84af134a12a424780df01161b4436989a91c923ad46f3c22f036a388c08591d08d93066c04586c926c249e471b4dd5a5461c4a364c6c905ca066c04586d11baa130432680710812481c2e6929726263b3c7548ed5012e124416c843509ea26947514dd58d920b940cd80df095212bc2568dd51abe35844d282d9089d1b2607880f90d91113e04b848f00c6033c39688310f8626a422792dc9abf066c04586d10da6391c6af8eca9bab066c04586d10da638d46af8ea89ac3066c04586d10da639247668d5fa5b606d24d4c19b02ea11143e449a58396073c714822f1c991f2604b842b00c61efe06791c90e511e1e766935d1d2d067603180970e1238aa0cdc19b01ee03e476f8f1103391dae3db87b5075906760ce819b01ee03c407c86d10da63b7c78087a50d911c2e17883a0865b4e7c9ce419f86d20cac5f5419ba636022c19682e10336123c385819f0e16123c24c849f0da23cc47948de70b051c2e24786d10926125c2488de124d2160c7918de71e31067e70e925a8337066c1968dd503360cb49b0819d0da21b4c78087a51d9d066e19682e100de067404586d10da61c2c0cf81c71de6041c076819b1265067e0cf832d01160b84956419f833e496c385832d05c24d84037819d01161b443698f231dfa3b2c1b48e6f12663a323b1c42b0116018c36885830b0a3a020cfd25b0e160cb4170806f033a022c36e86d10db6067c734810701da026404f8dcb09123bfc230c46912e9067e19682e10e1619342e6936100de067404586d1033e041c4d480ec833f10ac204819d0126018c03986d10da6) (ReplayFast.packedGroup 6 0x14e608382e100de1a3c3418539003a00649a1824906a24aec2b9c1d301d914e6083806f03220212227c06f0d1e1a0c0288d5d26560d42223c36904e6111c0458d97089e0ed4139808b1b2e367c6d3842900d20da416a810705c24d84962867b0da21a2c36d86d306024d341448d790b8a07dc9a9877710621f0c20685cd0c9a12bc8e78ab30bee317a227c08b1b3e041c36e86d10db61b4c6b2848908d224bc62391cf03ae12bc37d444980ea033c9b0808b1b061124027804d1be606dc6e2444981164d846c1810700de02140c78ec2851f07ec115427782ae0492067d31b24b639a4739807505c20a3c257864d0b9a09cc9b092c50d92041422383010512185416a83690892033c73b8e6f1cfe03d41da84291b7610349a687c11caa210c0fb877526a5033e1b482d50512111c0e380cf0e521cac42088430fb21d243ba827726a6003c00281f7034611140a7844f097639bc2148e7e889f3a6c15a8dd8889309cc25786d300ca01a442a8e2103c21bea223c49926e9110e21492e8851f39a4739925b00ea4d8496286c904e6111c73282e1020a0c0414493610a720a3c3ad8443019e1ca4395884110861f643a4877508923cc4767853706d24d4c00781a288931d6c9b084491da23ce478f836926a610a413b800f097611140d144498d061a3429b86190659111e170848f09324cea221ce77020a01bc07a8dbb032a49f2147c0691cdd09ce2568f22836b0bac32641b180d60144044419f813a1b7c36d86d3254e0a0a03ac075263505d60c78eee82b71cbc06740a380a2477203ac6d300ea036c07381c3014638fc7248e35012e019c16c815b08ba39449ae8f15050612747198db70512010c0ba814f01ea392a0bac4691c95056e71a82d900ce392404b81c301d2039c06d86d30c9a393c72585cd0922056c9ae8f15050e38cc6db81f304aa05d20adce491c96124407380e90c9a173472784c1012e38d40458d710386067c07a815b1b6d067e71b81f905b2019c0458d711252033c12a872d1c7a38cc418805124161d9c0be8241065638220bac0f50e61028e05180750d1e1a0c0d883571cbe022c6c681e51dd2063c1ad415b809a035407080db0dba1b6c0da40a3a4b6112403a81c301d2039c34786830c9a17340518eb51e5a13f41ab8e230656056c3c382551555056e195811105b2019c0fc8174814701d407480e70c9a112406a80e101b6022c36e868f0d061b6c369815b06ae067c9ae8f15050e122400e832d04e6075c14780a30e7235fa147c32d0342113a139c53701ce03a432685cd0126070c74f828f1bba09cc56d8eb91e623ce412a806505b203d4221419f8d1e1a0c0ad835700ea112406a80e101b6022c36e86db088e075c0cf857306d21c5c6bf804d036b06d405b471783ae039c074864d01aa03840458717065635b402687398832022238bc6dd0db6113c24180590d9210e48e9457383ae39720cfc6dd0db6122472e8369033e113a223c68f0d06056c1ab8449081201d404586dd0db60794223832d239e3a1c139804d06d2113c8ed8482888f1b7436d828f091215cc1b48447089d15ce3688ecf1d5237147438469065630120adc0750892074c07480e70c9a035407086c902b61064046444f8da21b4c5f68beb088a2f9a224c07501d23c3a0d8c1d31cd1067e72c80a38656383203ad25b0da601d404e82df050e022c341868d033e036425784ad014606c46b840a380ea067c25684af01b21b4c04e82df050e022c341868d014636340d8c1b10a11067e369809d05be0a1c01292968147024c0518075013a0b7c369828305120a1c78a935d25ca13049bb80d9033e06c42b9428f8db61b7424486d124d6389c6da846919f5067e045819f1b3506c601780250d1e1a0c0d8834f02fe05920d8c025003a4c320cfc08b1afe367c6bc8d6505b2010c23480f5029f4bbc055407580ea496c051c14f1c7e072c4d280a31c11053e0e381c50eb6386c051c507036101d6962808b089e01d422e814f014636347748e69020a063c0f340a38d1e1a0c1ab86d306d2028c75a8e2306562fc20bad39b0481028e347868306ae0a3c1b4819f020a028c38b832b02ea4cda223c32d04e714dc935832b1d71028e1b486d10da624344878beb17da111c0ba86170892044475e81f91d62054c39d88250e0a1de400a8273006e028c14480b51bc91c5e75e84618c2e4cda0cfc08b0da635fc6b687171b51053e03a845d0d1e1a0c2278357051e3b147668ea91c263b5c195849d029e3ac40458d83020a01ac36e86db1d9e03d46e2804d033e06d624184390111067e0268099020a02da0a7c68b0d063b2c2f8814f184101d63478683089e0d5c04586dd0db60b940cf80751c7e39246b88e351c12392c0358105065615cc25680ed01321ce40da419f889e1d8c2b98071081212b427a82e50d1e1a0c1ab86dd0da21b6c0cf810501da026424487a51dfe4a4c78084611b951e9636886d306d2243c4998939125e49ac222832b1d69067e347868306ae022c36886d31afe35b46c691cf033d1d8e172868f0d060d5c04586dd0da21b6c6c18ec51d9a3aa4709806b020a0cac2b984ad01da026449289210e731224222891a8ae71a0c34681b10a1111769718074889f496c227806d01160b944d4810708ba130432680ed0a0e006439c85731ae11ce6083806d02ee))) (q (ReplayFast.packedGroup 6 0x2b6e8f985ba95670d9c1cd49a98776100a4d2c2cb03ee24a697f827492371b5c3da83a890a70f041df869690a30bc41d1484f8f321e3210ec21d109b1d7c3bb47698ed247e40a9484b8d720d5a424c6b9069d0d569678152869b0d343448354908f04440a948438946191a0a7c091029d1cc603387308dfb01a437e4841812a4d4a41cc0f91e1120c6251857490570b64758482989364b72413c09b23ed208602d9202903b1b4c909480b892639b2194c091065101f6031807c80f3018c03c407f80c601fa03dc06300f5020603180808c471b2c311461f8d96187a310c6cb0c411876365861c8c371b2c30d453f8d9a14fa29dc6cd0a7516e634d85b88b771a6c2dd423980ce08e2055c091015509d604a82748347024c0d1440d80d21032226c0970899102e034840a882301a4208440f80d2103a11ec0670479090603382408477019c11d423f80ce08fa0a9c06502a505460328150829b01940a6444b812e112a190c69f06410c7e34f831e86471a7c19144e18d3a138226fc69d09bd137634e84dc863b1a7c18e4279812a09e2228c09708a1150636685408a7b1b3429e436d8d9e0db21b5c6cf06d51b0e34c86c289b71a7426d45bd8d3616f22dac69b0b6916de34d85b6888f05e4223479b90721e6a3a1c8390e85201641c880a8fa7212441047cb90921f4a3a9c8490ea51c0641887008ebf20c43af42fb90820bea3dbc8410f951ed63db87b48f2f1edc3cb47858f6e1e123acc7b70eb11d1e3db87469007201440147f3900a1fca3f4c8050fd11f5e40287d68eaf20143ab481790562072408c82b10211f5641587d4901b20ac406467790a619da1dcc85307711ea642988168c671ea431948258f5220a240ac7a910291ff63d487fc8fbf1ea43ef47fb8ff6209a409c7fb10251d863fd87608ff320943fc46ff90861bfa3dec8430f791d76421875c8daf214436b482d909e1b5a410c8470dad1ee642686d68e0f212c36b4677905a19da319c8210c650ee63dc83b8802b1c1c00a47058e0a0052380c70100291bfe37f801487270da40e382d507250e460338390921f044403292b4921b03f402692ae90ab01bc9a147f78d3e4cd23e8c09d243d1f3604e921a8f93027490e47c380b648223d5c09d241d116604f8458817b026405e40b9813202e22e2c6a30b891e9e03791c0848f01bc123445b813e116a22fc09f08bd093e037824e849701bc125424980de0922126c06f04990a1e04e828684ff027413f4281813a0a02141c09d05050a1604e828486f31b4c1bc45558da215522abc6d10aad156636885588aa71b442a9441f80e2107a0b2c06d02c9021e0358086811b01ac04640b7813202da05ac099016902ee04c80ba8b871a8c2e145cb8d46172a2e3c6a30b8d172635185c889db1a94276408980d60222363c6a10d8d0dfe369837e86f71b4c1bd43778da60dda3d2c09b237d06be04d81ae835b026c0d641b3813606ca2adc6d10ab50216220808484e70274139478781164c223c0c05123a51de602991da8eeb01bc8d947678116366a3b1c08b1b2d1d6e0458d908e93022c6c2473b8116360a39cc08b1afd1cbe0458d788e5b022c6b6472b811635a2394c08b1ae11c5e0458da68d9301b40e9817902c918667b181b71e99185641587808ae3074c0f3453980da074c0bb816488c318fc15f445da09206dc842441380da074c0bb8570873f033c1ca422f8b06133c2ac40cf8ff61e9a042c075269201d4369839d00ea1a3c34180cf24ce0d4c1178105073e0274139801d02ba02121cfc22f00ea1a0c34780cf06a6104c94c8105073d104e08280750d061a3c1a99267258201d40ef82e3020a0264076804d0d1e1a2c34682b5262a02241068157006a02dc20983e107990e7e933839e889f1ea43e8439f873e4c3a224c05124150e7e02787aa845f05d4067c07525320b8c36983a101b6038406a80cf0da601d417183a101aa038406d927b0dba1a3c34586db0d1a0e7c117804d24fa4d340448189041a049401a80b707c2120a117c6d300ea0b8c1d080d506024a64117439f80ea4a6436440cf9e2a09cc00e86c9019e0212117c6df0db60b14028920b019f06249874075889e3bbc2278ee900ea113c0ba845d03321a3c341822f06a20e7c04d86d10da6033c0d9925500d61a2c341802f048e092c06b82ef0892022222ec07524aa01ac36e86db08ba0354044843d0905113e03a9331089d117693c8074889f01d4364819524aa01ac04280d524f10cb6018840484e71b4c6f4417581163622067c32d088a3864605832b1d5901d603a9361019e392422e82731c8e01a424c81751c5e38e471f8e3d011635c408193611c6e0b54962806f031e028c0428e33003600dc02680530516111c6db8e431c1203cc23681cb029d05d60678075011635c403781051c5e14e40268085031e38f2067c1751dd205d403a80cf01163634081806f031e0214027804d26b637e2224c43b0bcd111e03781d3067e05920bad31b019e01d49b0806f0dbe1a3c34186db020e05d4224844f088e1854162804d265602140c783511df211847774615820e0b84180444f8116366c93f8da8888f028c2274175819e041c03a806f0116111c6cd8539009a05d4042444780ea033c083806f0892111c29c804d010a06440674539820e0b849b086df0db614e405182c50601) (q (ReplayFast.packedGroup 6 0x4bf602c80bca5ef1a7c8f852ef9f7e4564213915aa5db453c8ae861722c94ba611a9162a5cb167c971c4190bd936de6db807ca5c31a6472a52df8d621b1a96ec02b048d4b6e17982a6a5b33cb42c352998aca4a6296bc7e909b54b3641a878f26794a6631b9298a58b0c7c961c797107e48d2960c09900320274015822b05894aee04c809d05860af431e88b6a56b20343c952ad860a04b418f52a7860a0c7a950d1dd1aca251a76aced50dad47c68f887f6a1bf251c1b490dea533027c04c8488a07f16642db4947813a251c81f81b720f140fe04c809d207d4a5e34c8e8d905a1c1c3f48e8ca52718f4115528f898a137286cc09f0136157c86c4873a51e218c09a8872a51f04bc09688eca50b41dc7a9825b21154a0e26e9267863e48a63cb87eaa1b313242ac5045803200ac112417382e600a406d81650a3a272a70cc09b21ad379e70482c492ab1ee440685b4928f027404d90d89257205c30e417382e624fc495838712a9249624c8e189227167c34b48d7858a22de00c802b04550cce736861c82e7251c49f817312261a64367891b0de61bbc04c809d124a22dc16182c505e6083c1d387ad0f1e1fdc46b417381b603741cd893f00520594068809f208a0ccc6f381ed21be05cc88a50df8132026c490c92121bd4116355830d028e48a24a3c93f0052036c0b28181128e05ec9334947a4fa0cca490d07f036e4112199c93f1242051c1998946a4cf0684933522983420dac91487a0924b18ac492527f860e48da93ec09f013649ee2678558a4f300e403d935906510cce355830d070e0cca93ac13511b549ce74b8706a4d73b1426d52698052036c0c08164a4cf026c86e525b85ce080c1245255886609842d88ad0a43f4a140a6521d85c2479290dcae715b20f5456652138d3e1e3c3e9829d0645483e37086d9241308241058696a4071a5c10591fea3ef1ffc2c351eb812a0b2c99f51e583f609226f7c499076a10446f78450a3b7175420751d388b6472c8e8c5611cfd473e1319162a3930b640e792eaa383076c1b981aca37f041c8d9c1d501d943d608381d701d909fe16f82a903fa09fa6aec1031ab943360288086878f134428283c70d2d42ee2cc85ba9e773cec1b150b98d3241269a091b89e77075428a81ee9e7303fc8184e139c26103a79bc32503260d6a4d2c61713491df6412877c9e6b016c0a04f31a51212ea796c8031059191630b86449e57027417480ec9e530bb41234f23821a044480d4f1f8dfe1c5278ec065251d3c6602f80349e2b07dc148931e9e23040c0c880869e1f169435b86969e1302c41614f078942173c20647218e4202aa76bc4a51dad3c0e1b987c88173040405c4f01a4461eba77fc0b705853bf62cb85b69df3180435e4ef38ac61bd2777c6b31dd31bdc3634145822a06b209fc145003604fa771c7530ffd3b7e1e784da9dbb0ba41d14ed78786107a76ac759037d3b46402881a9d9f18d432e44078c6a1bd21fec3fd003e101a766c6f70de93b2e1de83fe9d8f0c143cb831c9d8b1fa44164ec38c4e390a75ec7e3101216d433884da9d7713242764eb987ea13b23e5c7cb0ffd1ea6315861f908a1ea430f4eb782ba3ad635c85089d671ae41a84eb18f72205c31043bf8d2217142e1805f077e0ffa3bfc7a90efd3abe1fa85c89d5b1ae40ae83509d5315ac2aa4ea78eae20b2751c5a300693a7e37886e70ca53a6e3f4883d24693a5e3f284dc9d2720d43a981be9d1b20dc26e866724693a1e2d185a100693a0626485529cff133c2aa4e7b85fa49ca73bc3810de939ce9a583a89cdf04d40df4e6d902e1ee2734c36d260a1d42732c6d70cc648d272fc845060e4c141b64e5d860e0db272cc1fd0501390e04b80951c8539569a092349c97392c3aa4e4f812602440de4e4d86da1e84725c8372469390e2cc86209c7f13142a04e3d85d20dcc9994e3980ce1f1c973928125d6002c11d4e33813203fc0764e2f80360892716c6f10de6120a714c5610ab1389e02c80b69c470da41ca4e218f22472c1de81f09c3b016c1154e1b9c3a071470d4e1d9c3a42e40e690f49c3b072c0e381cf2175386e0e481c7219938661da842d1c2b1034709cdd500f93846032882923f6054a706c7350e3d3826351822a9c0700fc07b8263086601f2700c0f308da01140a74df9807e109c2068dd500f537ce02680b68a73046c29c4de98afe133c2a947a583b2046c0d6454d8a9a1e92116c697040200d42d0822c9bcf133c2ae85770aa5379608a8de183a206b26eec0f5008a11c405549a5851626926ecc64f0de9177e2ec85df0d2d372e2d48696988f041c6234dc581ce079a1e2c3c7078a1a5a6ddd36d081536de941823a9b6b214c1ff4da982024b0a6d3c06d03be03b26d1c2e3060135960278d649b3f05f4224457380da15ca6cdc3a3062247fa6c2c1e31b0921360fb8275109a087a6cbc3b10815364602f83fe9b1b214c2014d89859a17443214d8585e247926c1c5bf0d2d35fe21e92608e0b1e3c3d683a6857747e438242b985760ae437a4d7987760ffa6bac033080135c6003840a9adb1bc4373865c9ad30b342e89201047535960c492ae8eef1ddc0e2811106a9358694183909abf12b41dd841e9abb01449574c4782ce079a61ec3b108192fae0e28111260d2f9e17882c1895a03b215ec2c10de20af2494c2cb1251) (ReplayFast.packedGroup 6 0xa04019845aa87312bc17580ec9cdb228410d88849c8717542f889bc92ef18e446648fd84360a92475c1fb048d239634f8e6c917f18d445f863712ed22fe31b86390c4a024404a88bf043625ec152877f1c85238e188834e903f189447e863511ea390c40f87d7012e024431b88e508f20f5447183db0a1a23aaa1bc02f003608aa3e8c37906fe0e043e84e1583f6092a11ece15047950d634985eca86703dc37ece150df950c6257942f83c6160a9aec1f926b950b61c3907ea857016c0a1542987b642eaa13c42b233d37ce35b859f0bcd20768ff82a9103933165d2813519892b2e1ed83d7159503f607e8df2a84b13242aa542383ba0512a10c0f5092e053aa0fc69710a650762d380348f9b080c3e6541ba4120a1aa0cc04b085e16c41ef5417894e153c2c154158c720c02a09c01f0275504635a85e6a81f077c1d1540d85c20922a05c2ad2813016405a5407812604440e2929aa80b0ec42498ddd0e464b9c20553f38c5a16d299dc6a90b2e4cec35e53878baa4e1a3afc7230ebe087a9f6c56709d94fae26184daa343131426d50a78fc61ffc2c44f5ba14e46841b290a70a1e4a147ad53db83ea4fca9dfc70d0d853cb67968588a14f429c8d0819300d63e8c85391a103264efa3d5c6790a110dbe1b787aaa78b08942e453c3864a38f2853d0a72342064c215842d225d468603591a1278a3fb29d6c761043d4686853842d0856465a895c10d260d42c60e69306a14f42c403890a7231e10d48c650a7a14e44aa8cfd19f086210cc8d5519fa33e10d48d0512ba16201c4895843522514eae2b08488a71f01c400b80251c123a42858c06b00e23fa47d090a783263e7e07080d303cd3d7e34884ec9eb701c40358f5b214e4f0c9d693ab00d64e3c7af90b11f3d4e3e0358023002e10949c78f68a7b3159c26384eca75b429c7ad807100d64fac7f453aba7b63d82800c429200142c60c693aaa14f429c21993ad1eb601c49ec807127b642c29f3c6b50a11460e14b80aaa14f01c47ad93ad23064f6c85353d390761b0a9d6cf5b00e24f647ad8427085a4eb40c690aca75b3d6c213842d27a642b27adcf5b0046005c9f693aca7cb1ed41d353ada7ce4eb49f2806b1ec94f9e9d6806b085610a47b453ad80e24eb49f344bd88c612f2a01c1f504714eb69d68f5aa7ab01c40368691214b1a1428450a18f2e0c8a7adc07100d6428427590a51eb5428603590a127aa3fb42169196a7ab4284035842b27aa3d6a850c07127aa4282a00c6890a114ffe35e9245a48a0c7a03cc0f704ae0b3417d8f1d0e26000c03c53fd83f21cc29fdc2d31e294bc616992f0a7f30c941d153f788da112a9fac39b1fe54fce1289394a7df009c00b86a50d46100a3b3c0850ecd4f0e9f793c2a5874b0c99e53f1a23a10ac88c53ad89d64eb29f7c50b27a94eb60c693aca7db13ac0c6813ca7d73fbc2128fe6a7d319a418f53c3a78601c49f3c06b1ec242bc21a90b0a7874f0c21593e5885a42da9e1c06b27863d92800c42520014f8e9738410a7c3166431385b6a7bf167c2e24fe39fc63f229eec18d06c94f6e0c693d2a6f30b649bc45ef8f1e0c8a2f5c5ef0d0a17aa852d0a1085a42929ecd3d90866109c8c753d9a30610b48c553d7884e461a9eac023002e050a823d0e1036e411a203c6a3080d3ae626385671d711e763ce86c2a7a7008c00b813aa7a30ed422553cf906a4f363c7831ca59b4b3436153cb9ea64f267a181b71efd4ec607080d302ce4ec29e3d3b71fd14f16038806b1fd210a47f753c380e201ac7b484291ec1385600980051c294f06215912aa77f01c40358fa708523e829dec6f725bd4eee31a85c2a7730f7c3de8714a76307a49d841498296052494d53b7885610c48c153b58c7a1bd29b9c13109c108de9b98713046e0bea6fcc3b11bf14ece95a831ca76301b49d7806b1f354ebe83e8169217d1da63b48240a75b008c00b8140a757038406981ee9fc709447f153a98f1e0c7a9d3d22310014e962e98f549f5b09647d64f999f2a09647cc534980de01ac9a491131f4d4d26037806b22023e5412a8f92a203096c1319100a20b44147d2825b22614d0e1548300a50b4d0c9a4509d80de01ac9424f59a13a3d6412d9092a74748a499e53a184ae094c89d539f802610429cec59f0bd9379e3768de6a7374abc00e8246a72f1c643e2842b0816001c03d5395859a1cc237ec6fd047548ee91d83a8a7270a1c140939186224e361c08378a71707d49c3c2db04754e1602680fd010d35fe0298d7ea70747d420f5381895a107a889d11304ae441a76dc2ed1db54df69278246a6f714dc0d15377839e0b741ca4847838a211a9bac065039a4cfa9b8c0ff01694dae26883cb0d2d4d7616982408cb70b8415682030501195e32b86e30cb54d6e0e58152a6b3158422a8de8a6ab03f404453539ce61b0a9a8c4a90796116a9a7c7b9102e186a3f8c8170fe127f64fe812d026a29524fec9fd025e2eea9a4c871026a21829a1c12f025a23a299dc835101216d299bc6a90d794cd626393338d721a5a987c62d261d4cc60279260a65716642da532382ba1ae428d9312a62b199c3349282a627133c2a98ed70a114c3e1ea85ff0b694c360ea8f2aa6130f5c75e53038b3e170a980c7d7101d3b2e2e285c300be3b2a23dc7b90faa11ea97fc3e307e600d2196c01b0659))))) (q (q (q (ReplayFast.packedGroup 6 0xeb49a586bc9df31a9c5e5c13528ba06ec83a908b0b62525a5dfc3bd07960f24220945b091a1bac34b86a728f62efc5e58a9917aa2f7c71f922d1df123a68e583cb07921a84474447f8e22472c1de83cb04fa0e0423f82c70b861eac8e54ecd8d423b32360c12f0d811eae00f822a88ff1c448e58031035e07641ba83cb07920e04369920708fe1eaaa4bc7550ea220dc3f68e3f246a34d2a4ac6f90b251eae3d586e10d2e195c35a81b4a92719e437a47ab8f561bd2a48c02501c60a1a90cd2190b111c462b087111cfd523e0fe85c8a91b0a1ca44c0e30069492e34e882d0fd2492c26d49919322522469052459ab630941828135248a46e2a45c07100d625b49ea89b2a913521401a54879ce646e2a42c3f928c7088c2e453d587da10fa388c7110df24f52a24d223063d4f562b0845528924f52a2dc6990d3a2f02a2cc1d103cd4f56a33859303a206b40178023050e370c9ea544b83a203b2a24c5510ac2115422b86d1013e0e040d5827d0dea512473480350162164c24681071d63017c1634889826a0c7a388c8890e2251626c1c6cb1d61314ea388d2c91c33d6c47048e98d621a5a388c5510ac2115c368809f08821234474946928b6360ca3494670dce066413486f728c64d24179827f28ea512c34f948128aa314c18383ad0e220db2a40cd1f15d234ac10c860121f9516e4749469013e1584246855108ae1b44a2d8d839b061a14a40865704fe1712a40c6e70ca20bac95282c6a8f320d435e4d838dce1b84907828701c60b7c01a82c70242360aa2dd46928ca519c3d285510882100c9a4948128b61a7413486f728f25154a42947313fa41f2a3cd48528e651e2a42c6b906b9520e9128322a9031104134947f8d3a51f65f0947ba8aa2f62a2dd4690dce483ca2d547994b241f2a39c43d032d516e14382df28f1256609a947691f750dc16348e98ac2123422a845704d2027c0d5827d11f623a44ac947291f709f40d58561091a0f3c0cc8457013e23ec1f683f9006a3d6ca2e88e091f7158424686e708aa115c04f945b0d3a09f40d58561091a0f3c0cc845704d2027c22083ef006a517447d547984560b1aa3bc4e124520c8a4acc3f9006a3d6c4ac547597762efc4c2c69b28a923a604f844107da0fbc01a88e91316261434f9454a8e71b9c04f945b8806005c02f945b1cd1517609a81bb2462138247dc8f328aa23eaa2cd45d28ce51a4a2c5471a8aa348aa25c69f192a325ca258c28a8df04d42c48ee39dc606eaa36c20305ce0a1aa35c13520f951a600e801b050e039c0d6546781ae0354143802f0359519608a8142a8b31154444856128ba1b44231945905563942a31c2c703fa08aaa2cc09f0dea0a24a2c946185be1972a2cd4590f4a0a1c012802f040603b40a181c303a237ac6dc80411cea39e47338e0b1cae03d424a806528bf0b640a7545d911215442b0845508ae1b4404f8381035609f437a94491cd200d4246805f28b70bfc16354498cf25122444c45508ae11f405980b11111512e3138e5ea7ab0bac32c4e6984f606a407648898562028444493d50b960664134844128ae1a7ca2d86cb289639a4629545b98ae39a61838e690379516617491c103b6008c076545797762efca0b869b28954f56134809f088206ac13e8035131623a434f9455130a4f542e454558d96512e313944a911302840cc8889026a39bc3aa9453a4461f94a28c4dd289f19d418f4e5f8d9e397aa26c8370ea9512e2cc8eb09c9b0c1c7264ed58d3a04d476a544980da01c42845341a6821b0a444c2ad0aa21b44444802f0356511e143944585d6195aa1ec6ab0d4e0d5c5c04889855a222432b542997ae189c5ef54178d9e1b2c5c65397a3722e02444c2ad056222249a4c1d103d92226175809f0cba1b8432693972692222230fc6cb0c3d502e0ec8508a7371b2c5f05397806a1ad4904533b8be64cea6f3c6e91bcd444e07c9396a203440488952e98bf64ba28e4c067239138460e68e109c470b547114d6984b235a23e8c6930fa14dee08381eca6ab189ca1451838086460a99ac2e1273540062169000a3b707249bd51bf8d4a4cd285dc4a123b5414e17191be9db71be432e4e518c6e1972420c2d5108120c60e78830905301a44144e4983ba505a723c1012815390e31390ba9c6f077c76d4e3583c62142194c0f1065126ae04986d1012e39249038e47012a38dc9b08e3523aa394434586831c85231636886d3036600c493b80e92396076c03a436f85d20dba026c04d26a915360ee854c917f02dc02c943c903f26ac45f8091012e18e431a881f118a089c82948c58c6a18e4462510d8f22116c264904d877a13b245fc8bf1356024404a881f0c7218d411388c52099259e00e801f11cb0a04075845a917f207c31c87cd12ce22fc231910d01d60bac22d83c311c944363e688bf08c60a04019845b09521294472c6cb0c4a025c04a85eb137a23942cd86209cdb175437e49ab903e39b44d580ff01ae18e445f84632219510e3388540a21b025c04a80bd003a0a048864e6d903e22fc23189ab01b2116c00f8639017926ae45f84630c7202ea4bbc5550d2a47fa462ce6d043208544624967917e189404b8091012a25dc31a89ab04360a943c187d708f20f6c1ea898d0a1a259aa20d43d017950fe04980951cb950f600f80551d76117aa1dc0d701b2) (q (ReplayFast.packedGroup 6 0x3932826c09f006a04ec82654cb826e09da726c8fb1c9a159c13d827d299e508607292070a22532ca1054cf8ace0fdca66c0b30919508609d9420a997481c0188319248a472c9c680e90745508604f84ed077a00d418c8125248a503c9c64e4d84fa23ec072809f1c9a46dc47d8e4d06e6159c35286d307021bd413e827b01ca09a437c94c9284207440f6948d835e036401891caa843159c7668e4d2842523422089851c9a03949038567013e13b41de8035023651ec75a851106be41f40968a6ea8f72df4a3d54c984fa159c04f83f509da045401a94918796170aa10c5671d9a3934a1084ed291b0454a34c5110275508672680e5240e027c2318289077a11f48e580350952045408d8be10a123ad435a851106be093ca105467825a41f2a10d07d2206445488e91232086447c099806705b2073ca104e4d8036007c5c6c1af01d2472a5bec6990d362f5a4afc56707d6532408a84ec91f713242b3855512be1154a33949116fa00bc0d38115050e370c27682eb07ea11f432c86e711f52df62b386d10d4a13242aa895f013e51a40cc845704d21104a46820b03fa482475786a7171a1bdc726844116f92e3626485670aaa257ca34845708aa1a94368809f291a482435381fd04163abc0cc826908821bd41558b8d16fa3936a6589852886393463754cb9ab6393463a4b7d96fa26145ec4b7d97be1ae45be4b8d8d5e06d432a4b7d97362e345be8e69870e521a4afc45508ae09a404f8441035639a426480172992143c4af85ab29173d6ca4549699eb625a24a0cf5b1281257ea65896528aa3d6c4af49659eb62592a64c56707d65322a65c6990d3e2402a64c4ed0a4e04ea734c1ab04fa159c734803501620fdc24654a38d961a743838d8324461f942ca94a2a98f00bc018828701d6472aa62c0e701d252b2a61c1db07415306018801f028152fe093831e81cb009c07254bd85e60eb29afd35f2469510e34f94551aa91e8e3008b088e230d9474440e581ca472a089c71102261e8ca2154bb8d96166c354882f28f152d6367927f8d3e49fa3d1c69f04d21104a5a94bb28aa348ca5a94bb088209a434f94551a6e1104134869f28aa1e8c63754bb9a5a34f4134844118ea1e8e0d08e3f0f463972a5cd4570ca552de3f4880ea8af12a417594aca887044c38894b528ad1fc6a21865f0cc218843f88540a88721146c187ed288552d6a3f828701d652ce8e594b187960ef42e1547f841607f42e2545784d21104a3f9456a95f12a432954ad850e00cc8e554ab87da4c0aa54c1d9023606baa53d235294b20d43c787e328a1528e339832109be083c1e785c8a9434f3c361549f9c9606ea74bcd830e0e19c474b549d8fa61c1c41a922327d21af2a4dc4a926d6472aa4cc59f2695520628e813ea8fb3b1426f5471848e17aa9a5c6af0bcd4ba628e83c900621a8436986b10a124dac188816486eb166c6c141138e220dd4254811318a71b9432949918bde20d2474c035063222262698696822712a422980e901b2039408994950a2e079a089c657055a1234154827b240e09a422081ed111223a44c88c530d3e0f3ca2a81131a4526460f682ad091a0aa413d899118a752642e24991879e0aa436983811d9a09eca408113863251740cc811291d30aa436983811d9a09a447485c50d221a1413d947c91130ab424683cf05e61b4c1c08ecd04fa09ec9038269013e110401a81af07f20174629869f0ca61b84444899106e20e8ca3892e90d720e149a585eb0bce0d1c9f2c6910a114d2e2d493e50d2d4ba634f934a93231a7c13e827b04d2027c220938d27261a24349824706ba179ca3594551a3a264457392e91821222665b949b070a34b41d387ad0f1e1f8ca4e86751111527609a84dea93709f413d939306ba51ac6964c538da60e047668c52a7cb130c26d93e50fd55266348868528fb51f4a4bd245074551f618c938d02361422922c4d302c23ad2089d38d02260e8a77cc69102c20492089cebf0232044c75a4ebf82c22f2e2698124977f086458343758e2209a404f844108c6472c0138031003e0f2c1de814306ea2efc15682ff055239ec2e48ef90dca1bac75f947d0d3e2f2c1cc930d06ba4914a2a946b1a4549169228d2ca8bf19043294bcb8386472c018801f02860ef41e4802704fa09ec9038269013e11041449393048e525c5e5869f28aa517c691549784fa09ec9c982470386472c1de83c9004e481c04f82891796517c696547d84d211044744f01a54e3c041d6545f826a41fc83a9081203a4224843908320ee012c07a849500d2517a9a5d455195d3afe8e583c907961b4c9038ebf06e21a5c35781b50ca53afe13e827b271a4e4c34482471d7e194a77cd1cb077a0ab42464bbf8e22472c1de83cb0b8609f438891cb003e08ac5df4bcb84f62f2c0764bbf88821c4490391cb004e0f24018801f02860dd41c0847f058e027c13d80b101da0e0416380b1177e2f2e98681d328024e325dfc269179607941cc835d177e314ea2d826928f92f2e13e827b04d2077c9c9835d11d22efe34f946b18a523a6a2d947c88ff1bdc32e43758e22472c01883bd07960f243698269088206641ba81af03a211fc15682a90b9223a45df869f0b9209a424686eb0d2e3be4a3886a70062007c0a18bca9df31a9c1798031003e050c77c8d2b192e347c5748601245b) (ReplayFast.packedGroup 6 0xe0408985470d3a187c2ae947112ee1a04351819906ee0e146a38135294e540c99dc6d70eb206ea94bc6290c4e2eba6a3c6f9252d187e30f811317a204d4365869d19fe18a44e0c6d7105a1e5c3f494508c3f151c30f8cb71ab60e044e04d2781ae03ac17e845b0586007c05b461f8d96151c30f869d0226351c6938c8d173a18a409a86d7105a1e5c3f484e109ba0f3c33a8321041e172a693c6cb173e04d46938c8e9a8f1b2c34e838126762f8c09a8d0d0c521b5c3ac87972486070418180a11a8e0c8299dc38126761b2c34e8bb50c521b5c3e98f2d106a12d48dc9243062e0c4418c89072a0a2dba921c7590f6a0e041be837703320e140de83ab01420bcc16149f78eae06ec0978eb713ed429e33a84de8c3f151c1c0861f1ab632dc4e0d33b17c1187e2a381130882187ca8186cb0d3a0e048538cad13823232853d5030d961a741c090a70dae04d43da8759037607040cc80a106f60b0c1c29242aa0718a43138d02a14f1b2c34e8bd728522ecc4e0c82d0f720f6c3eb880d08f227047214d47841e0b1230fc5470226187c36590a7173e04d46a350a78702429c99dd51105e62eb4a8650a78d3a0e0422090a70a9239dc3408377070a4a5e365869d176a18a436b865d0f6a490a853c37b23fe0e14188948716f23376a2f94c68c3f151c08983810dc21b944bb85510c3e0e044bb819919b9351e6938d469e030f6c2704d478d96322c31392969a4f18a494b4cdd826a4c54a4f49c1841e0284162461f9382187a5d6c20f057d270634e89c10d962ed45c0862920912706a7683810da60c4435b83770d2e4d4435b8509068e17aa30fcbb517b22f74314933a8a8f3374089861f0a8e2eb4696827d2a1e187c13489c0975b044c13e8cdd0c3e151c351947104d21b94a809507138234ac6788d1913163494a828cc9096a486492449c18882270434f8bad19e60dd46934bad8d3e1b2c2208cf50c52360c33292e09383516c5d683751779187e37b865d055217149a886528a8f3374351947104fa044c30f8be12a06342409a8d471cee151c65a8135138253b432e82f31e02308c9228eb52a0a05742984d478d4651c46a389c10dca5404a828ce707a612d485384e0aa07187c5f095030cba0bcc65b9511826a4c549af550d826a4c54a6b55038226337430f950317c1541604f92ff0b86172c1e582230069540e13e86e52a02541c73f8199026a355c354949e8c3f3374089861f2a0a540c22082692a19543ea8393df00620aa476f845aaa07540c17982a927be343468386a926be323aa82c26908825414a86c6292a171a7409a8d830ce2528aa82c27d0dca5404a8395051a195426a6981baaa0f167c2e285c304460ef48fa845aaa0b341c3548135293e534e0cc8e7e8c3f110408994ed04d209ec13e8cdd0c3e534aa81cedf2962116aa69c113176951c637c855d1ced3b7e25486588c3f18a434e83750c3e534c76f864128e1534e314869d06ea187c3208df31dbf1b2c34e882d0fd2360c3388bdb1dbe534aa80c4d70356155277ec2191df953fe05082c6a6770f6c99d54f58f2a1e5c3f486d70cda137a6fecbaf17aa0dd45e94cdd84d2110466e8d23130a34b266ed4f504d2044c2208dfd19b9513ea2784de9bfb261434f94ff0a3214541fe851d027e07ac52c950107b618b46fe8ec4aa0332f41eb9080a9ff2614a7ec135294e356a66ed4f504d2044ca7684410d3e525c28c851507fa147409f81eb13fa53f474b8cdd07a6420274bc6cb1d2d53f60f58cbb2102420c212908aa92f53f4a4b94fb1aa1525e34f86cb0c52360c41686710fd2525aa7ecd0329f704d4a5354f98d3e39521bac62906e93a5e3148e969d8b3b1427054a7a62a529aa7bc4b51e5953d6220811304d251d434e94ed17c253cea0594e128aa19042ca859b28222f4aa78c6d306223c3aa05d40b0c3d53be1e4845aa9db0f0c252845aa9c3502c6c15497826a1372a05c629130a2ebaa00cbd7130a2f7a428c4a90c99044e08994e1240e0e04a05940102260e04a4b91ff062221441d182fd0cad53ae94685caa803044c1c094e1240e0ddc1bd8695063250040d74d9b835e366aa74c6270fa5502e07491cb07925006a00940aa9cf0c441cc8376a803076c0ef940123fd502e1bb837b0d12502aa4bc3810226538490381af00620c648e5837701d6525aa72c1db035d538e73d94d904420afaa70c1130ac20e044bb81a90aa25384036807101c6538c1bb8eb50745538e1c0856112ee01c403685512801538604f811308aa15841c08977035206ac22b8e7b1e12536415f81ff06ee0bc432b54df8d96166431394dda3e616da9e7c305279d536e1788658a9b339ec01a80b30585531e36585990c4e4d3a784ce7b1e1203b2a62c59f29731ad434b548da95e472aa3dc0d5291939de3698e76a41f23ec726947b298a159c90794ad8a46079ca4a547b81ae0364a564afb8c0a17e457d520f91f63934a6394cf01ca159c1348441098e1444826813b03fa4f6423e94b90dce483c16386a705e65364a3d8985195e4d7ca2154d991f639342b380e5298e1444a6784c7209a082c104850d19d207aca5c86d9237e0d7c6ad8b090c0a44825f6c30517d9535e4c89234a9ab20d43a981c0a9a71a646c185950b85534613e809f01ca533c8db856704f65082726c27d013e23ec07294cf236e))) (q (ReplayFast.packedGroup 6 0x193424686af07f200d426782008cbf1bdc68e865d0c820bcc1d687ad10321f4c32f861aa79f0eac64d83ab0a8e1104a2993ce8ed71dac36b4ea38b9617141fc8ea2a8a71a7c6968b531a5e1b2c31586d70f721c1c97087b50f2e205c41b8665075a188414591b4a79f0eac5e14bbb875608742b0854708822f0c6968b531a461a7c36586270436537c3dc880d279e34bc37b8bbaa79f18045765363a6c619729b7d36f0cb94c069808be2875708742b083ab292a1be49258e7f0a2e06a40f3524b820e19725cdc3110d6e0d4a1d5c547043a15849258135075632dca378b388757492c3698547043a15849e7809f2a020eac11684411735306e2fe908a973704d434e94531a922d6c365862b0dae1e5c9538c1b06222e6aa29d45d026a51bc6ad945319d151be34e86cb0c561b5c41687590fd251d40dd545d826a2da459f94539cfe066428e945d28de04fc0f593eb885e422a925c6d30a8e08742b093cf07561154220939b0d3a2c745f18be10dee3b3431587b9102e3a7c32e864105ca186c326867127be4a3492553cfa9f6027c3698547043a1584a8083ab045a4c069cd86a30d3a1b4c58e8be1175618ac416870717aa1fa441b831124922f742cf86b70b861a5c1e793ea845b0fb424685c3264a1a4c9ea80710459244e35c8912845b1a8c1f6848d0b86172c348868500ae08b26e2c1071b8a0c02935c69d24d541269e791b897ab1a748248b80977716643138e43079e1234329865d01421904179861b0efe0a9a54cc1010cad0eae2a3821d15320eaa5cdc6cb0d3a18ac36b87590e0e488c09a8323063e19cc6c1826905220a2c73791cd03320e141bf4a99826a514c2b087552a110eae9cd83ab16322f54317869d0dae1ed45cd926315310eae9cd83ab26022eec9cbc69d19bb110466e4bbb88822e645dd8bd8a6034e6c37b869d17b2189c3838977906e4e5c5f143aba73611041d5897717321a7466e4977888225dc5ddc6270d3a531c36b86410f6a52f432a49778d3a2c5c31586d70f6a498c54b43aba7362e7c34e844117b2189ca2a86d704d21ed43ac897703321b9c188826906ee0e1458e81bd051a0eaa472c6ad0d3617cc35f47a988f24c042dd432181520c8210ec21d1a5a08743d4854717764d2c22d86cb178633d45a9862901521a7c36b875925b623944bb4bbb843a151c5dd545f80ae02f25ddc4412a362eec34f94fc97772eec5e0869b298e1bdca2f551b8d322f0ca7ec6cb278a1b5c3c28cf516a6348c054821b298e50ee153864121430bcc32b4ed5860a0c724fbc3db0c521a74416870728aa1f5c402847905224d5210ec7a90a8e08744fb8ed52696116c2548d1d29f93b562a387a9043a3b544fb43218d3a086c1ed94f508f20c843ea866f0f713b565a38b671a1604d434e8d5304360f6ca7a832297bf428436b49f78d3a53b4220939b17622c6431895190dae20b43e9934b0f0a20d422d84a91a3a27dc5ef421d8f52151c10e943b2696116c2548d1d0d9653ec686862916d202a476a81990ca625de37286e712ed53ce9ef85eb0cae37cc9a354ef841e4f7aa1dc21d0a8e50eaa70c0d92a3d51d60cc855509861372a1dc1350d3a1b2c9e289c0a817086c19153c58c4e50ea10ec69d0f52151c10e934b08b64f1425489670d96314c06c86d725b6547c3ac86e717662c6c4bb80a911c94f169a5845b0952259c365869d29da2c7436b882d0fa61e1441a89f798a64b6c37389f6a69700cc00f93c4a5b703ac06c951c93ef1f5c2208977033215444fb80a908f20f3c2e185cb26a2083c96d865693ef46e44fb8b7092cf18ac3148b12843b110410e86e50d3a33745ec421d843a151c36992970d9611044b38e97a52e1b2c34e882d298e1f5c3208bb507b611e40548b1b1a3b1bdc32949678d3a2f5c5d78b171d9a02a436b8759037a066474f8555095253ba10ec36708824a5c5ec8bb50d3a51541ed85990d961a744168707298e1f5c40282d708f24d549f980a9014e07dc78a8601043923960cc81bc8f533a5c2a388e512ce3474696869f0f9a09a4a7684410f513476220854704d223944b38e9728e91ea6365898519da2d341ba87a91a3a19042f54ec79d8e1b5a6fec2f30cb92d76a0594e128aa19042ca8dfd26962f5a5a3cb5d0c5e18b45a34b5d96ba18c4680543b8c5618a45a14e978a8e53cca1d88e512ce09a4a7684412a363a5c6ad543ba8761bdca8f845b00665186a308280aa3f1bdc075951d86023b7a74bc44104d21a7409a8e9728aa3412a8dc69d27365004a8c9455281653846fe86410b2a4d2a152c0a9238a0a92a79c54711ca259c22094ed04d253caa8cc69d2a312396017803111c953cea7d939b0d3a53cca8ccb1917aa2ec431883db015220b43eb847892cf259ca8c8033278b0f2c1de93c4aa33116ca3f91f4a9e753ec34e94f28c3f015c05b454787021b4c08985470c3e3b342a4837b23fe1a4c18b83112a32349c1d1551981aa03a422d801f077a02dc16285c30455545e3548e548c3f187c69681130c3e151c5e18c9b0d3e1b2c67a86292a2b1b5c5d6c7970f6a0e0492183ad06060bcc5d6831caa27490c36b551184322b22a87c7952a0b1d5c0e053378be64cda30fc61f1a8f53f45f0461f8d960e0408985470d3a351c30f855d28e225dc3518199173e04d499d94518c52189c6454d478d96) (q (ReplayFast.packedGroup 6 0x4902480c3810c722df4a148901173a1b5ca6c83172485241e758845508ae18e4089855f099215540d49501241e241c4d983811292189c1c08639013e254ca738f0918ff0c441cb8376929318e40cc809f129239eca6c82c3003a028423e895f09da2b0c63f81271d2646ea4d9c45508ae027c4d95471860a52824d9c6990c72157c1c084c90aaa06a4a8086cb175a20fc36b86270c7226cca6c801d12be2c048dd8ce0920f241c5cf54519cf633d4a6349078d32115422b809f070218e4365890717b2536431383172a253ac631c81130abe1a94a3884c90aaa06644728eb11a964b6ea8186cb0d3e20b43ab81bb025a4b6c7964a6d8a2229b296dcd0d14ee12d42938cea9d6323940898eb125b65144a73c69f0d9632bc5fe8707060a488ca88831ca8bb12a432b52db8d3e18e4365844125b61c1c41b943b130a09a434f9514a87746e460f4eb19d621a7c65792e9aa22537c3008ac89d6318e42af84c90aaa0664a808eb0a52f1adca0f4eb1a5b60c4434f83810d96110438387d324461eb4758898504d20ddc1c283a705e60afc161820f117e0c8c06c812722193ac696d86a50d961a7c3e987ad105a1d5c36b831107021b4c04f844113662eb40dd81bd04d2049c05083ad287613b417986b71d62507a693c55f0992347602f805b09d9239694b8b7d29da0e0431c86cb08822f8c5cf8bd9298e261436b864104d2349c92186890d260c5c18894e7170223945ee422d8c6a4d2a10ec69f1d8d044e1168d2d043a044c974863729fa5174a8492e9022608b434f84411a3a1904a8d551d85ea4732a8dd4c71a45347631b8d1ca9fb53f497455178c6a3472974c21d0f22044c074845f240e4ba2a3ac6290c4e33b266ed47505011c3634485ec87571c3435e4113843a08b4a8483ab19ba044c697550b8c6a481c2cf94f30b8612a41f391ca82271a7c31a86cb045a0874903811326962d4c8e5862b095253cca8b8d2899bb18d4a58845e87570eac37c821d2a12542ca8d86370d3e3372a8dc6f90f2203ac06c84a90ca6505432b43ab845a542410e950b19360eac697453b86220dfa1d5cd15088214ec1d55519813e03ac0748453006a0e8c18c83768a771664313869f0d96360ca6382d71a360d9c34f882d0fe61f4c3d685cd1caa199ca8c853b0ada191aa8cc82326fe199c355853b26ee0ea2a85c22d1a450eae34f8d290c4e1b2c1d55509845a2f0aa82c62f0fa54b5e96b880e97ab18d45ea4a7f8436086453f54fd8c6e044aa51d1f3265508b610e822d0de218e431b94a2a9cf091c2f854a38f2203ac074845f006200cc1408320a91f04c426e54758b46523a76fc7971dbd51769a591cb0952347274bd1cb1d2e38829cbc05f08054b6e31486271a0949ce35494f89dbf19a418e4d478262529a116c21d045a3b7c939934b239612a468e8d46a4e708b410e8edf17c204d434e8d3d1aa62d9c366821b0c5e2f7a76fc22d043a1b4c1c081130f22117c07580e900620f2c1de832124e617241548edf0df24b6ca7d8be0a4e70874089822d24e54b6e2b48ecd1ab549ce34e8d3d1aa62f8468586cd098a04d431683db28f92f569a592db239508b65ea8113045a0874903844128ba49cc9a591cb01d603a4a7092db0dce04d4365869d1a7e2da4262862b29461c1c134922306424a9c9228c26a4e751745ea8113045a04d410e9207088251d49cb9272a92f086ca6f52738d961a7469b8b61098a18ac9395475826a1b2c34e86e70dee2da4a21862b04d21c1c91192a7184e51be9229454a8bb53ec1165455862247fca7381aea8a718ac5994bd5843a1e4422f80eb006600c45ea828101d20364075832126e31b9ca8e4bd5843a117c1de83cb00621e4407480eb045a481c2208381064209a45ea93711dbe0aa42e492e9288550ee4c28d0506ea353a9b8c4410dee510ca8593358c5234325eac79108be00c407480eb07020c841de83cb0882170c35d8269130a525a5aec12f140908b610e822d16ba044c5ea4bdba6c621425eac69d08822f545ec94c70c822f6c3294e97803e4dc25edc6f717c52f569a591cb29c22f8a5aec79108be00c407480eb0d3a11045ae85ab130a09a419083811d2d2d763c8845f17aa2d745da4bd5a69653845eb4b5d88be00c40198791095203a4075920708820e04190826916ba0dd468e950717b508b6365869d043a1104116862728aa531c42282690c821fb45ea53018d121a4c2f34bd5979e38fc32981990dce47fc1888bd4864306bc190422d8d96087499a8113279e2f649a591cb25b61b9435d92070da6027c9808bd5248a08b29e7c62b16394cd622f83bd0796170c5ec4d9b8c522ed2190cd9b06f50876190821d1a5933d632086568c2b0bd43b5421da66a0c8410e86cb0d3e18dc31a86250882348c9e7821b19ea02a43dc94c70c2a50ea9e7c63916a54cd61908bc28cef041499a4321843a110433b86370c6a18e43128d53279e2d9c685813506414f3e9cd95189777499c27049f7aa0a20b233bc677043a189409a86cb11831a744e0481984322a2233bc677043a18e458e46778882087431b86350d962ed44fb8bd88cbf0c1435686768a8f189c3158b1687571f4c41a9336843b0eac10e85611776151ca8086d3279e326c22088191a5a1b2c315865e9033027c22b845511823a8c37b86a30ac2347432e9363251a) (ReplayFast.packedGroup 6 0xafc66ec2212a32472c0189468974b0fd466e4b398c6e044ca6780e529925342472c11306ea009c3d48d548e4b01dc0b74375804e481c3928b390f2212a422f8031174a0e0407480eb0d320c841348639088223945da94f306ea2f725d2c02719662ce60138ba5005e00cc8e580eb01d22ce41c0827d0641335e3e68376974b044c04f802701ca18dc59c94cf236e159c1c087251c9a2e942d58cdd09da314ca8c91cb006233f2629c31128aa04548ff4ba58ace18dc5ec83f52a163ae42468bdd024e028435494d524692e368ff837905d20a0259cc1130e4a009c36587a90a8e2f6434c8707106e1b0c2ff850d17552cce34c8ba4935f314c66b495f8d2a13345c694e506f9253e35b83a28e4b1a64013844112be189c2cc87250f22117c07580e90062253c1c0832104d2360a4a7c0270e4a117c018879101d20ef41e48033022603ac4af8281129d1afe34c86be929f189c36583210de6335a392c02702261a9431b85670e4a1be473b894e8e4b044c4af80270ace166431385ab0d321b2c2208d83298e09a4320872519ba195c17989af0d324ba24d7c69919ae47341c28b8c8e4b1a644d787251672525c2868b328e4b110434c94c70c82189c36586d70f6a16646c182690ace18dc231836707520eb41c282f3171a1c940cc837b1c971b9c32c4b8d8d2a132c2668b8d06fd335e34c8707244613b409393e929f126be34c86270d961c1c41b9223135d257e01380e50226257c3c8845f19ae00c431c83c9003e00cc2548c5319fb14448264cd792be32ce22f80330f2203ac140803101d2036419086f126e1257e90381130c6e257c7268cb319ad33761c08637077a11f48e582c501d603a4a1b832099af0e046578bad107e46e4a378c1e996718dc2b394cf0702039404f83f5091a0284a7582bf041e08848db84ed024e543c191495f822611043d4895e97ab0c448df495f995e257c5b0494f8ace18dca4a8e9701d2253a4afc6990c561b2c36b87b50e0e20dc91186d3075a50ec18891bf0b2a46d41458d828f53159c31b8bd507ea4d2c373848d239603ac06c80e919ba02d400d83208efb01742004027822613242af85550332540401387a912be2f8c659869f0d961df43ac93350dad32ce34f86cb1a1a18a4416875716d22f4e05481bc92bf044c013855f0c6a0fd426484ed2a0223ee246805528d11ea601386cb0f5223ec4af4ba5a9f21c1c5b1c6692891257e08983f50992157c27681270aaa1a640cc933a91f7044c264855f0aaa1ea4483802707ea24042768127033223ec3158b3f16c606eca26924891f7044c264855f0aaa115422b86350b5606a4a80809f070223eca4594e2920318d498147a9822613242af95010aaa53b4013863503321b2c480895f0f524d2c22d84a929e62e923d4c7a9174925261108948974b1b2c34c8707106e32cc354923492bf1a6431a87d30f5a2e949a5845b0952257a5d2c699105a1d5c2af84c90ef9252613e82c4920318ac3148b4b0c52044c2af95010f521f5c264855f0aaa0664725877c8faf1aa468347a98c6a4f7c11095068efb18d40dd812709da44341fd83bd23ea11e62d182210b89009e08989010992157c2aa847912922e9401384410abe13242aa81a90efa118c0cc83670e4a2d6410d86270d3e157c26486cb0e0e488c40287d68e4b189c34f86cb0e0e20b4a638985100a1d5c16b81bd0376049c09984ed079e3cb472180f504363c5439280aa804f044c264855f2a0215540d48027174a1664313890108f225242208bd316b233f410d80a90f520f3c1ea944109da335c29381eb0276349c81d4bd38992157c2aa819925b52e9608989010992157c2aa847912922d7c315869f0992157c2aa81990d9620b43ab81bb025a29b24a4c1990882252458d477d8c6e1df24a4cbd728522df43658707105a50044028757037606f4093829109da0f3c72147d79c862524191477d8df25254291924b03cd11e648081130efa11e4264855f0aaa241c3eb8caf0d322ce4a4b8b338bfe320a4d9c12d145d23ce31394528faf1a6436584410fae1c1c911883711e646d4361821b0bfe2cfa479c4c90abe15540cc86cb0d321f4c3d6882d0eae53e45b08665037a360c14683ac8faf189c3158b6088f324043be844102261b2c264855f0aaa06649e288f308f2166434c8707100a1434647930f190511e634c8c8b166620b405487570fae11e2479d3c50d32044c36584410e0e20b43e99223106e1d5c3d688f3298e19044af49afa36a086c5ad495fa1420eb2479c4c90abe15540cc81bd075a46d414b8b608efb24042a381130992157c2aa836711e61df2483c63707d6257c2768055091923ce34c86cb105a1d5c3838805106e13242af855503325404352809f0376049c27683cf07ee0fac8dc88f3265617fc5d548f38da623cc5d28b7924920c4494b8bd28efb151c34c81990d961104383882d106e20143ab81bd0376241c09394c7130a13b488682d7079e123c99b8e430c8e1df478a4027929e116c0198027003e148c826494f81b252b223cc479037e25261e7812709d9241e5d780a9162d24064838eb108aa115c31c81130abe13242aa81a903325404365809f0882483c480869f129232b44a7945092931a7c31c86cb013e2524313951492930e0431c89af1cf65364161831701420ddc0de83850eae)))) (q (q (ReplayFast.packedGroup 6 0x13dc10055218d72222272ac69918423952a8dc3132a35537e03780e329bd0ce619c8696aa3f13fc2798696aa13035c06c864ca9771a64a5d4fddaa123f72a8dc315006954663268656aa2b0bbc1245251a4a201d203cc06700f1544e1b28174aa2317ec584550f896a1622a85ccff088a34ca3eac6290fa9542612e82511f7d541e7f794fda2ee095c8b154f98d72134c18a8696909750c42c181e11095493635c924ca9e7316c3fb8bc2a9df3adc2984e5f8d3e397aa75c387144d3f768a993a11fb9539e18d8852a9cb01740a054e382c63ad2a70c11702321a5aa6ad4d522a6096c7ee43cd89a20f32a6fc06d01c20e841a654d98afa058c28454d584b2098c7df4453a3c6388422991eea9a31ad42f454cf8bfe3002a64c0d701aa0e8aa5fc36506a552de2cc861aa95b1adc2f454ab8d9634b2a4fc3db293d528e1ad86c6a93f0f5c65f54979666307a072c0e50b6d525635a8697283b1694a0e43eb8c6e0fac241545587ca13b29e9c69b28a920169e985b68b7720149118323063a049c33985bb09d952461d182f105da17aaa45c637091951ee317862716c951be07d84baa8ab086c73247b78f6e1c7a9e9c80d27a5187613486410c39335e1888cd711c5206610d8818a8a70c645c6481990322c72a28c6f70d5e51361ac86c6a89304c44e0544382622f7a2ddc3cf0b75510631b8ecca4071b4c9018b8ca8771b2ca5153b387ae468281fd3b3207d24ae3dc8599125550a63c78740858301c416047cb89be52dc99544778f9611da9e2c10301192d1e9e28b46a6ab1a6ca6f51f38d961a748f99354a8430bbc9be54018b86017c11253e9894e1e429e6c4d10d2d33de36686cb19ed499e0989267251d4dc697f85c2a4af017c92b83fea6970cec1bb4edda3fe3b741bc53378d96356a99ac4cf0d2d4ba6253845aa483167c92052e382624a3a96dc6b525c54a5ea08926d85de091a925c3051d2d39360fe8e4ca4831064a0852378c6a4f7a3f3c6350b891f56262844507a612d426d84770faa1f9a74dc6ab1d3646825d8c63529dd2c6658c86310c522d3a58cccf10c562d024b3c96717622c62907c4c50a7947d60ae884aa377007401983fe92271a8c4894b638d962d8a732ce650f2e0c7433786691ca921ae7ad886aa36b3ac41bb4c218d561aa4610510d8d324d025d8c631176141361bc837b013a3ac2784c09b013a0dea758c317063200d274bc69f246d3a4e36686cb1a75399641f8e649c9b0b7c1404cfd877a116a66ec6a30da60c5c2d1869696973374314862b169533765b386311a1532de65b86290c562d2265bcb650c6234225dfc4c30cea2efa659c6351d99314e2d1859f27052f4e31d94aa977f52fc2764bad840208925d2c13503752d8e3668d3c9673085476a4b338d5653e24d7c7ad075926460968322930b143c6ad4965852e0c8a4afc3bd08bd25263558c24917f2ccc331866f258913368e388350ce64f32072c6692765009e0138be1117e0394013811312921334287869f08be0f2c6a88d3b1a1218b4366870724462f546118bbf1da913364a480e5099a009c45f8d3d004e22fc3c884a90c72117c1de83c902261b346858d530c5a26ba4a4c4cd117e039422f83bd0c7252423d4c9910d85133607288bf196503960138be1004e044c45f84cd1ab6044c45f87a90c6e533c4af8027070203942668567241e2e942768c53196e30945d6883f23710eae1c283aa8f531a7c0728027022622fc2668d5b1a7a354c4a48b670d9a1f4c383821b106a488c8da40e58c6e22fc089856707ea123407287a90702533ca75895f167213b415f8c5319b9257e072809f12be09f48db48bf930a22fa4a4cb670c5e354a45fc8bf004e2f8247dc6391ced22fe013811311f6157c26485550332540445f8d5b0abe13242aa8199129204b453a852719f925260dd949f16c61d52483c69f0eaa1d6491186d70cde0c7a45fc55f013e18d448383bd07e20fec22d8965006a036445f8bd3070225225e9c90707e225941de809f07f600d42d184c90da61a9418b86970d4e356c91a88350ea6342c5e98b669b5318d42e549078992157c27694690c6a349c2e548fb804e044c264855f0aaa241ca8088fb17c2157c2648555033233f66ad8d5319d217fc36188350ea606ec096851114e923ee264855f0c6e0fd447d84ec97ab1b4c5ea49858a1e044a266c0e50d4a18dc2b384cd239600cc018801f079214a482644cd8dee39dca7040278226143c013437585c21952013c37517c6009c2668791130a0e0422f803101d203ac1ba8441064209a4a218027099a1e44254898501d2117c01880eb07020c840d78639077a0f2c1e4801f0066044c2e482a90cb21b94a104985804e32cc266c375099a2f8a472c6b70b4e1a5a266c1130ace18dc1ba80270d96239431384cd1c9a257c5d284ed091a049c050869f13ed133634f86370882531c4c2864104d233f426584cd239603ac06c80e906421b9c180865899fb110434f94c70c821b2c3138707100a33f46d485670c6e027c276848d00aa49b405a80d728f604041d186590dce489a67ec441130a09a434f94c70c82189c3658707100a33f46d4c3cf1c86360e10d8219150d33f62b3863709da314c373848d1b521962472c02706ea044c31b88e51c9a257c6aa83810ace2e942768c530c6e1234a6780e529d6) (q (ReplayFast.packedGroup 6 0x5896b128bc0ac3f10cc21a842d1e1a587c78d56298d4a27bc09a8a0e8cf71bac33d822f013603b2b13c42b1e4158961ed8bb282a304340a8562386ba3bdab10c47d1c4d296e339831c9407296c09a8a029bab3754ae440e58c5e0392b0fc05f2c25587695187baac37072c89545978b2e2552b0cc0f9247d585e0fe9456ac1f1a84352960f199558560138552a877189ca1d4e738d5639cab09c6a30d4a26a2b08d1370ca52a4609a8a90ac1f04d45d4560d8a1214349c0560b8d9e47321e4c3c90a96472aad0c1272599508ea118552a8f3482414040e58436039275ecebd28f135d600e8d74ab2b0d0c1235563843203928aac63d0b89450eaca8034a26f12bcad04fe383ba558a7dcd1371fc63ee289bd13704ae094c8a15137a26e09748aa5609880a147c2004f7580c63dd2362c6c506c93dd603280691ee9581e0fd8e1ca997132418881ab2995581635286d10abe1bd2b01c6ef0de60b0ab00d547077a01d2afbd5f72085480614b80f3240157fe31d85ca8233045408c8554a2f345e42e99156a1d7025404990ea9cdb128473653b9807e0ecc23693b92bfb03c403e55fb85d60a1aad9c6ad046a56caafcd1a9229645dc1289162a35346a412f825522a546a689d8259226945ae34e87d2a2d346a48b485cf22d546a62e985d1235149d693a8930abef06dc86e55f595fe2a6c10d8a8697af085410b8bd68ebf1d7c5bc821516491d7e10c82171619010e02182970ebe460a96ed2dd01d957ce1318080abe300f403d55ef849a09241a0924eabdb00bc09d5009a01214dc80255eb876a126420655e9807201eaaf1c01b2bc5579e186836aabcb07740d655e380621002a73c0330062539aaf0c05104560894aefc63d0b85577610182e7048d48160279204abab013c0a05555820607ba9c5c5d127161db440a86088b8f00340098730899b575c2ac85550b8e0cd61de92e885770cd4aea806505750396266866501c9133626686bc96871fdc5944a8196862a025a2c49109752d0eaaa8b490bf618043028b4516862cec990c4190d6a167c4809321246d5556540850f0a325552990c3f3264217b2aaacb3b0bfa180c5a295551685213e4278ed4abb704bc27055d98b4a106c2f655d78d2215542ac83cb25d15756198833503964c1aae9c7eb0f6a57466fe83aca9fb129c22c545780be5532495c69b125550ce03994d529f948ce036904d023600d28eac5d50ba2463a684c2cd2865193e6a8862d1a11113e1da849900d2025c0e2873326ca113c979844b03424c7a0c2c06303090aae8ea802728ae0aac33f86eb0aa90aae328864f05d612a4a2b8287050600cc155923308b5573e04e8099057a221aa0cc465283157360e6912aab97027417380ecab9312641da840aab8f07340a955c1ab821eb2a12c55f2849571607b807ca44b48940dd55c3870e56eaae0c79f2b7556fe09a92a6ab7b0c14ad255bb860e0daa8d1c427234556e60b48fa6ab6f01bc03695b58d261a141a94f1f9e3e01f2ad9c30d070e0cc2ad8c07100de01b435b957d0d260d5aad7c6390dce1944163539385d648249c955ad8bc65452889c4932225388e0e38e22a96f189ca5b43eb8ace0faaa42c63f29094cae313932a9d5f18ec757518381e6460aab8c55d2ae111e631e847896fb1a7c5be52cba40e01d211bc067046d0526032814890870b74421448780ca4b2a242c4870dde121291fc431007e01ea909c051247d25964b286d50536484c4d749658fa61c1c3d6922312ca0eb2a82c69b2a093b1634e8ec4ab5704d499e55a9a48e569e912933c9ce739cc35e55a5825a4b12ad1c4c5025e48c626e9231248d568617290f4a6df4dbc329559f80a64982acec099013e122aacdc09b013e1562accced70905565e0b08352ab2b546ca90559386d214dc4995591883a563e3249410ab1b192c32b558b8d0e1a2409255898b420fa42e155878b9617142d083fea9130374a4455858d261a141a855838bc21a5aac0c4c509bd55fe0f183a0aafb1adc2f6557baaee0b0aa96c6b7236e54b2abcc387247117a6a3695770bd151fea3f8286aaef192c143553baa7632e2a23c27f288d55d62d187e6a49b0c4492653cd8d724f321d5c3ab23e955ce16282c705fa0a1a150c26d054155c62bb8e7ea75f4ebc7cd53418c0a4d0298ed31d0e9155be1fa848caadb1b3c3658c74aad7160c284556987d2132c2764c498c6218ac62448898d6a2222ab3c09b013a47fa45ed5090cad217e42f888700ee22f2aa6c09f2a9955962c18e492ac7078c1bc551981ce03a4a8c55598da255620c4c18906c9558606880dd0601557e1a791f506c955761c38b80aab718142fc8b04aab3546c999c4cf2665555e1178556aaab18d4480925727bd554ea848654aaa3017c2e154018d2607fca00554f83b2046c0b24e2f805e38baaa6c3bd0069552e22f85a1077a17223eacd2f1a96356c6758d0d0faa34faaa4c2e9050d551e8f08074aa8b0f2422c5239a4720c72a2dc69f28b5550e0ae924d1d6655061768248aa7f0bc4326553d8956107aa9dcc77070e309a9f8d3f11f3554e69c08656aa6f4ba42ac55359eb63f7444b55338d723b72a98cad515ee12d4570552f8d6e54b6a8d8696aa572eac8248c00aa532f8ca3b8d2ea74333942fd8ad69fbb3f747d793a12269549e10a87f6aa4b10a421a8fe8aa47) (ReplayFast.packedGroup 6 0x29c137c0dd02e7036c1d140a7814a027c04c808f013a026c30c889510ae249c4e18951119e1c340b9893b11460e1c7c38fcf1e923fd47ef8f7104de09b413880f309320ed40e28111089e029c94d470d81ba027404d837b0e1a1bc441448cf814a270c3658951124e037404e802b013626ec1278923127e24ec1bf837b1132240c34986f1119e1714315820f1d8d24fe45183870ba63f02491cd930ba635ea44ac0a501be037444a864d0dee18d432a414981ba037c326802b049e0524806489581ba18d444a48a3813a026c7e98fb31f1505262e98148912b167c35785ed105323ac9ef47d187020b0a3b1c68928691c362f5809d01360dfc3e8870c8d0f026404e9023203e0a2c812467ba03e16c481540a5814a18664e5854381a20064044852f255d029605289bf136e17dc45745219f5a3ea2117c0dd01be19320a4c0dd01be193406e802b049e027c7e2809d02923f2c2e789b8828f1a2406e80db013a026c1d1837f138e05cc06e802b049e037c04e864d028e05242e989be82933eec30b8fca828f0374015824f013e3fd47bb8fc522d20cac49140a581ba036c052894f045e14840a4814727ca17b4052897d1dd2272a117c09f013658fc05286190da2037c06e80db0042034404f809b045e19ec37985430d6a037406d86870d26559c1d0468781ba00ac2f695950d2d186604f809b0aba156434386910bda25f44c986f90d8e26c4456860312d505262e68763029213e429090d90a66027c7bb83b50932026479f802d0032026c26784111c521f042028dd127ee3dca290c76301be036c01680190b0618642858513080640044b54149814a027c04e809b02923e147ea8f6f1fb214dc41441498292029406d85212922027c19e8fea8a4302943b185211053036ca48809f01361adc19e83472afa1a442ad8ee9134514861da84990b9a037406d809b08221f1c94083a3064a0d1c9ae8f830a6e3f1a0a4c76302923dea228c4eb0805052604f8f77076a026c7b5849f0a6e026479f85cd0a421144225846308da05248048f728a43127c9f187ce8293027c7bb80991e7e00b400c846308da3dcc2008525080902962e68763013e0264047809d0136272c44a88a324d214840a48e1b014a3cfc7b78f7b1eee0b5424f83b51ef2110e03480f50885052644a88a324d2148406f802d2a8e036c04f80990032027404d861921b220a449f8f451faa362c11785610a3210140a48fd69b17027404f8fd501323d1401680190a56100c6c58fd0927f186486c809f013200b400c809b06d23d047c6893f0a56100c7c48d8b890a40046c5493f8136036c068851d03d23dfa414c61921b2037c016954701b6008404f8019013620a411786f30ac214648268405200224b2414d0d9013e00b400c809d013614ac2ae84030ab21a54800837f1259186606f80db0a2a160a052c895114649a429085cd013200a404e809b014a3d3c7c88fd906d20b5430c87c125e63c547db81b71f4a47b47b34619813e403c1da8499082102962e6809f005a006404e809b093e02947c68fd506d20b5430c8411081e0ec42108fff0a1e100a30cc09b013e3e34088809d1faa02647a687c10f8a4bcc8fc8f1521623ed430c8167104102962e68099013620a43e092ab127e02947a083690222476a49fc8290f8a1fe424f81cb013a026c7078f84814b173441492e7093e072c034808f01360b5405292eb01ea3e3a290c5cd013e0264047809d01363d247fa8f871f9e14847b880a51ff1148604f8ff501323d240168019127e14ac290840320023fc42428d8b88da255a49fc09f1fea02647a480df005a551c06d8019013608bc2c1856121b214642028ff7029340042348956814b071408883b5093214dc70888291bde1f043e292ab1ba247e48ed844b260e09bc13880a5014e0522451c6af1dd122563578ee90136027429d8359112a0064015822b013a026c4db893f115e242c10c8f4a912b0064015822b0136027429d80991e923f3c6c58fb10522228c44a889091473ec406d825f1fbe3b847ce489591462254ae785af05e6582a7a5cf8106d23eaa44cc09d01360e041bd476391323d2c3b14fb386d23fca3b1c763138525f606e80db06760e8a3b1c09f200a26c43b19299132625f4804896b07aa3ff27a5c6af1dd2026406d8019013a00ac7e1835904563ecc7a582bd1dc23e827a5c0991e9602747e982912ac2221c12f8fe09f87173406e802b048e3f0c00c9639013a3f4c12a93f525ea4bc29fac09d1fa607e404d8f8b01323d2c06e80db05224fec420836727e92266b1e96092c7617dc2fa8519113158ee06e8019005658ec4515609936217dc4565009805a00644be8405088a43644d14993805a006494c9609087d1d8e4d8876301be036c04f802d0032026c804822f0b06158486c897d080a264c1ed8ffca013026c7c5809f2012268cb1fc4cf0ab5403680685d11f8558f645380dd003200acb1dc2491f860954b1cc22b1f65526604e8fd3013e40148068617138652644dc4ea38c763a8ab1bc6f30dce1bc41f6848d0b964a347284f5f8ace0fd47af8eaeac6b1b2c31487d2abcb00c426a8e292bca154aab1c6012ac558ce1c0962f04fa46d2b18c1951afd58be01a81ab2099518e31e83fb28c558b61628101016d58ae2d182211d5d04a61858129063d589e6d296271e65))) (q (ReplayFast.packedGroup 6 0x1aec34c8099013a026c6f6907d203a0d7c42b88db0a760e9c1c288b3052a246a42bc619128e0d9c30c80dd01b6026404d812f20d60da41d08920905320a423787050052006409d884f91e2239c47f844508b920a623780210d764a6431b882911ee1ec42278530905311bc01086338c022232237c7050042027c0148019109e436409d845d08de215c31b87b107d621ec2ff886c88df04b40108019005204ec382845d128e034404c8829117e407414a846f10b618cc3938329255e3d4a42dc019005616ac2d7822b20e920a609688290041215e43b886f088a220222ec09f0132026c22e90e2904f209c4a380df01ba1b2c30b8613211a1c1c9118323041e48dc326484f80421c14439884f294e263a427c019005205044398829904e251c30988be904f027c04c809b08ba41c23e8c12d117d1ec62b383f52b391dbe499892f088a24e23b5c021110e18042fd88c7246e2322386c6990ed51c2611292368e0b036c06881e68c33436401480190281113e04f809907da1212148c6370ca5008601089ca827b1b4406f80db013e026caab4021804200b40148019005604f428c9382827b147428786af1dd2113c00c8029027a21cc38280d101b607b401080dd013e026c1ad829106020e9c27884f50ab60e8430c46ad85aa121a30cc09f013641fc844906b2b264212148c35b089e0064014813d10e61c1430c80d1010e1cac06d81ed0042027c04c809d0056026c14882250456580c93d84f112260c0c19b86ad1ea61a1e12d826321250a4600c80d1010e026404e82bd1ea6217c14886868e0b036c06881ed128d1ab6446885b113a499c44f461988320082148c291051a423a227c5151395110e04d957084df1a6ca63426b8072182cafe88150e3902960b4909e811710b48cf4021814a022c06e80db01a202640148019013a00ac13780210d6622bc12d826104d61ab495d94150dee3b3416286c704560d64770813b0886113c4399076889f22bc12d80210d66034406e826b0d5a4aec37b86c706b2022c06d8ee1003200a409d8261282a3b34015809d01320b1411584431c3205249ce861901364364292844f034210b44ae4443803200a409d80dd0292022c04f8099011e00ac04d8249066e0cfc19d85cd12020f3c27388730e0a251c86f901b20e241b4839906f20ce12641da81cb05aa110a382c82728ee236a356c8af0042034406e830104c2098c031809f0132023c00c809d0056026c11286ad22764504873913f209e44e4124833f067612641da842d01e21734862913d081a071416a870884d722bc130826300421acc06e80d100320274015809b0dce1b1c1ac826b0e0a0c0411286ad21ce44e419d836922791c1635986e70d8e0d6413180db01a202640148019013604ec0f38705056641ec82081b721b51c1606d80d103ce0064014813b04c2026404d8331a07643540db907484d7098413180db01a200a400c826b074e236c432813b03ce04b483d82b320e909ae130826300c60374068809f0132023c00c809d0056026c18082250d5a439c89f904f2272450419f833b09320ed40788039218a14ec89e8939038a044445c82d504d64a6a010c8af04b64ef401080db01be034406e92dd01320d6c0c6819306611ab606e80d1003200ac18082250a87096c1318261226509c604c8019013a00ac15e8271045509be05288ad04c2098c12d80dd01a2006404e802b0136150c49d826f0a760e9c180822522660cec89d426f814a22b42a1893b01be037406d802101a24b741ae9433060209bc44c4543915a0294130826312a20eb43d6878f0fee240a272c6cf0ed5029e39192e72b91029605280a7139611fe31a847e82930c44ab3414781be027404d853b062254fc72591fe814f051c05380db005200640a486b30a861bdc36383591dc204ec27288f910fa04b47a944e5803200a409d802b01ba09242724619926a22442fe851912590e9e04e809b074d052605380dd01a2027404d8301029224ec1d3c31106f905260a483a706c9052645682f3028e254406e8903029226ec0158249013618648ad90f104aa0da438287f68c33037c06e85cf0ba619348b243a7828e03744dd802b04920e9c0c681471376064c272c09901364f249d2844e874f034404c8019013647746b2844f0ba60cc670c907704cb06dc81e4149828e26ec01580dd0492034400c809d02924a848a785d322dd051e0529237041e029c2cf957d028e0bcc30c8231013a026c19888ad12062544132876f0ee21e3c3d887f7074e24ec1c2853a866337cc32889010b3e55f435b85cd01be027c04c808f005a00a400c809d01361b1c1ac833b066e551c48984e5028221cc7ae8f3d1eae3d847b18f511eca071c16a8499076a110a0a3c6190d6e036c06880990052027431a8901246e411416186e70dbe272c363939906b20cdc0f3891309ca21cc7a940a7814a029c06f80dd01b6008406892dd273a1abc4e540a7814e051cab041499fa6174c7dd4147814a18f405386ad01be037419886f70e1a051c326814929311c3604c809b0d8e0d6c0c6819327951ab6ab0863d01a2006404492af0a5e0cc604c809d124e26ec456835d12061ab411a870d060a22641c08385058a0cc4107884e8e1b037406d839b0056093c4938951127626ec1c39178889f411c84142718132027431e87d0814f) (q (ReplayFast.packedGroup 6 0x194a448c19d0d0219fc0aa81250eba07440ee82ff084222420cec1590cfe008c0148e7b0cf21b8417f86391172067432948e78eba00f424780730062006c35186e10d4a18e421088e700f61c743ef84bb08c6101421f48e7895a194a46fc0f911b739d40c98ef0919f1a841b28df49193273409a89d68ebb0bfc00d88c90eba006c28d80888ebb1d746ce48b38b6233823aec6a50d461d7400d8031080635cc17f88c9030e22ca3aecd7305fe006c46488cf02ae35ac03283250d4650dc6bb81670216008c014802f0dc218e41448d8f0096369432985b1226e36840e6814d0e6e4bec3ae8ddd1ac60ab46c0809503ee1bfc10f83b104aa3654ad68d7c919f1a841ae8d8691934abc45148918d4650dc464803d1121232607c86a3286e233c38e87df119239e2467c8c71cf9232624a803100361a8c35284bb08c602dc2028db908e239aa463c6a100f601f40b382610e2122e601180290d021b8433f91e703c2077409248b38d0219fc43781d303a20492453d3570975221e2348e7090df079c29681ec821f1b8431c86530d461a9417f93ef07fa09b44438403006600c41de8e090286584c31c802d0066118c37086530bd21a8417f82fd021e39ec2478649049221bc459888101f212ec3ee930b2be201ec448c03b1be121be3528da51b2a359c6be85d310dd043e31c86eb09120ab41d78031005a00cc23186e10ca617a435186810dda1a9417f82fd06fa57940d98891021e36946b38d991ade3684b078cc50a6e1804567410f80c622cc07c88a71e423c5c6ff8e451d923a4404b803b021e07dc1308f1e91671a947998e991c0a0984454ca911599229e07486e101f2124c25d87dd25ce202c2e6936e9123070c6c2913703c23dd46b988a711223ccc76990eb1e0a03e424987bf85aa1efa453cf1b1e2e387c6ff8e451df63b2474880f9092200ec16a81f7280d224673a80f9092612ec3ee92e7101617342e982491cad221e35286a307fa4fbc37586810dda0bfc17e8639003a006402f80b3058a122425480ed112257ea2f4c2ff0842221c45385e91e663c3478d842d04da3672446c6a30dda1a94162889d272d17a64548021111a229c44384210dd61a8c37686e10d4a0bfc17e86390ca63674786961f07fa225416285e9091122be1b28eb29153221c79948a78d42229c21988a906ca064c73e48a9914e10cc77b48a7910e22346ce48a38d420d946c3489f8d42588a44ec033003e379a446c421110e0a8477848878842221c21784311b4a0a8477b48878842221c026888d112a3c4c21a8d8e912b0164b09488dac4e10a421a8d94910f1b8431c865308421bac35186810dda1a9417f82fd111a0ff44438489058a4fbc1de84a91b86100c00e8891050d17a633e86790d021bb403884ad0776584c0769381003a17a4448cfe3004d22362108f13086a363c1508eea910f1bac35186a507fa017c24483bd080522060b381e710fb0d94730487b90ee452c8b182531fdd21de43b825b04aa3eba43bd13504c23efa437ccc7026a2e9a1bec37d03b60dda432d4d52a0d218e8808f991f4d217e09a8b5c90b75004113485790ae43dc12d8f9290af098412a8f949053160c09e80ec8f0b1a84af7476b8a3a0d6a290cf590a423da412b90988d0f04840d6454384c64f22290c68704b23d5222ecfb908ba150c290470984920d5a319cc1518b60e1c64d445d9f72097c13082551f79110e359944c87d710ac2119002854304140ca808c852b0414136c0530111051e09a90a71d2d0086015801901a2037401086bb07d618d4319844305120c041368295114e092449a8147044a0d748d4429588860fac144801900561c22136c44305120fac3198019005609b4384894c84db034406e844305120c0401083eb0c660a5434c88af0c0a0bd44e386cd013e0274315826d0dae45b43c2844505422ec42274443915e00841f58633052a1814414876b0886215c49c444390ae1b3434c892d126a1174480892f079e0fc4314882d0fd2110a42bc0dd01b60e9c1d188988ed7006401582250ed520a6010860507d620a44e3862910ad113e4b1844f12f1215e4b8844f130120a614a80210c660fac3668699137e48dc10791f1121518ce01085fb115d11be26394b888bb24b45e98934888724c493a958087d700844578601136d0a560148019052a050c01090d90c66436414a812711e20fac4ba80210d32268436586290886083c5ef44438c6a436401092370b9626741f8846e852b036c068829508ba110c0f6482781b603440f643eb8042027c30c83eb133617fc4ae445d88ba0a5406d80d10f63142c0f6445d91e20084a7d8982852b117401082950c67266c300889e852b117447882950a22008434c89a10c66260a237c5f912b91176237845d121518ce09a882688bb117401090d929f6008444e85fb1311117601090d90d761a6400c802b246e083c31982250d96026404d894708ba209c30981352bee47c41ae83a7126118ce01090d92a1a263a237d0d9004211bc3198135105118ce010863311ed11be237845d128e436401086130f6220a64c3860111391ec63658699105a1fa493e856113023c044db4705813e027404d837b06fe1bcc34a85588c3318ec3d8453b898a04bc26e446f804226b430088a8852b1c1423780211052436443988df0c32251c86c88ed10c6) (ReplayFast.packedGroup 6 0x28c80e488785a2173c21484931122103a364c181204d05e680e86c902f2046c80d81c72052532479d4823a06a095480f8d9f204d1fe63fc882282fb05f481348818baa0ec4250841083071b2c0c1487d93d621be3188a488fb718b44f34777898e5832393cc1f195e0e1c63746ad89f61ab2388ca1929d628d2375c77710811ab627886968cef14642f4c51b06c90df61c0837c8ae3326409a8b9c8a5b217c52e44bdaa363aca0c3c187025a04bc58a418793d204d44f041838d9a1b3c6314177abee41f20aac155216611b4818415588e211948174025804a05544518d73032600946c381558dd61a8c350863902aa0d7473081910ef219dc6ae890d0e22231c446889f1d563bc424685b104aa11c456e4155830e055437586a30d4a18e47308df502ee3a240c88779121a231c4468ef71de212342d8847119da29240988bae82ef19e4340844900a20a3c0bb835282ab055435282ff1aca57540c18e608767105cac7428f8d460a3a0c3c6a1032a0d92087c10d090d00961d986a106ba14b419d84bd064a0d940b3810f055a009401e8e5b1cae094c1c892b10e26061a296c4bd0d420ecc1ae832506ca059c012803d030206347338deb1c16072c086814d23f21c642f488b8897b1a841d9819306c9101604a86ac8767043c01281550d4a0bfc73088e7080a233c2b88e1703d605a477880f907651016730817b0d4a05540878e6111ce0ab4760802505fe101225dc01d016d10166fa8e1703ee02540b3806305123bc446f83b303da4d240e181d703aa38ec77a8ee5092a0b5498b8840876716142c68ef5092a101438987d9097a0eca202cef5039a1cd489543b38d461a94af8923f08420ff477541878bd201fa087c10f1b8e231c0c98db8821f043c07c85e9004a00f40c3807b0e2a4bec0aa828924f237742318469080a0bfc0c385e90512043c07c8025007a01ec38a92fb1bba49e40aa83b308c61bac352867f0326221c0898e6a880b1bac352867f1dd63bb4089c3bd02250ece35086a506ca04fc46781b71cc2516471d418785fe1a840b383650d4a220409f88cf02d239840e98e16821f17a435086a505fe236c1b2810f027e233a087cdc71dee06dc4548e611c76074443740258bd21f6c07c83b3021e0aa444e86a3116e21f417e852d118e059c39380251b9a48fc38e87df0976123c24a84931bb64e3c87a40258c7214b437086530766043c351805f045607ec6e086390fb61bac35282a9113a10142448025118e059c07c88b710fa0bfc17e84a91bbe15cc0c3905304b636cc0e193791b911c9e35186a508c61c9c02f84048e4f118c0b380f91b9a119491f8dd30e261c9c44ac4a908b51c9e9518de329da125c6cb8dce8a5b1f6c1d9810f0552227435188b710fa055435282ff05fa0a24476872708e22234a158dfb036e390478993490a5a22a2446c6a111291c9e07c86a10d4a49e419481670e4e0d9479a888c91db03e435186a10d4a017c202846324f20ca40b3872706ca5394446c8cf0fbe05a425d8e17091e15ca3edc3b3021e0aa444e86a30d4a18e414488ed0fb6223402f8421080a118c6eb80f124f11f6e2f483b31bae23b414480f10fb649e2476c6a102ce0d9477847db87661f6c6eb48c78d420d946e347db88c60ecc08782a9113a05543ed8f2708da3c3244ac3651dd51f6e37586a50cfe044e22d92e908be03a408981ad0aa9043e74c83b31b7a00e42f480f10e22059c03d871d0fbe0a2493c846310fa1a8c35282ff08d211c474a8e8f077a043c2028e9100ba124c6f884bf036e16149a48e308e231a84388410f886e043a1d9c2b511f223b41d984210862225474743b391da01c447c88f1056a0ab47428095013221f403181550d4a0bf44738df10076240c00e80b300b23a3c1d984ad226e56b47508e331d3a3a0c46381c3092a0b4c93743b39d0a3a94a7684971d2a0ecc3ed4903856a0bfc05b8ea111da01c447c88f1056a026443e81550dc218e44818653092a44dc74e48ed91f223c415a807302aa1a9417f8e9108563a84491843f11da22a635186a52c1e331430088a8924710ac24982b500b2389c481c6a508c612ec0a187dd1be24c2c01d88c68fb7119446b86170fb6374422648ff804e12c247cc2b51d3123c615a80f91d31224619387c690fb0bf443e80f11ca64d346dc487d8bd222444788e531cd60aa444e86a30d421a94144805f080a118c6dc887d24f123de02e814291e30ad4729489185fa0a2444848ed9be2239e02a814291af11945a24891807e1a847298e75269a10c46dc8ddd0e464c2c03d887d82ce21f23aec2db04b63cba0c3c6a30dda0bfc31c8e7b1b86026446b41558d4205549ee81551cc2061c352813e833b059c09f4155804600a401786790d021a8433f82ff05fa05541b288cf033a22440928e170eba03b40ed83511dca091cb14832b1d551d760ce875d0d4205541b286a3286e3a2477880f90062006c35288e708063bac92a8ef691231a840aa83651cc2074c0aa82ff03cd06763ae86a102aa0d9446782ff02d2385c2b88e6082ab1a8ca1b86810cfe06740aa812503a2394c3ae803d112122e603f82611cf92246017819d0d0219fc0aa812503b619e4350875d00e607440cb835d06ae0c940ee81c302ce042c37586e10d4a18e446f8593117253bc210889100f6487c71248b9ab5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40a2102c205206e08fc79e4205a032039c1028247064a104c79e901d03a2075c0ea901b1e4640cc81495c70e6e1cfc979936d052607cc0fd8203203e408c4208289051648ac8124293849256b42e6902d206a127c216840e840b40740ea902903a2406c3238dab1b5e08140fd8203203e408c1bf8369155a07043ac87570dae1ecc1498a7d297a0af2323c0d501ce191c80c88f11146243c123801d02fb05f4957490f8c8e251a478c64720320354073816711e23cf4957801d125a091a478c6472032039c8138843067e23aa323c0e711e20c942098f3d114608fc03b9037203a210c0e881d703f6479479190332b5a173481695c7093e191a478c0d501ce091c00e81fb11e2059c95788431e7923c620988a3a06a3cf40e180e71b6236b4451826104c640cc80f9027204a23ac19f833b066e0c941a09019205240740e8922b20363c8c154890f20461cdc39e83692556033c8ed81a326ee40bc299949b206d228e0eb901c9087407c13090348c8f1cfc9b6840e847f40d4813864101ce08fc810864720320cfc123824d040e13f4a08423f8ba2096c11f90191017074c80e47f989fa40b211fc2db203a075c0ea903320520cac11f876d104a210a323d01d00ca191c07c90308c8f075481482dd03ae40cc25181d12036024c0e180e702b61ccc9bf88250c8e1734126925b064a388c811400d801a408c20885cd24b51baeaee8095204519ee19282468c1301c401080ed1e560bb417190232042409404a81f9131e03dc45193948ae70b6c2478646880b26048124073864a01cc034849301f21014389930b25464ac43048181203208f4810833b24b640a42b99022847b10b412d85d30479101621580f902ce57cc04095f1204a096c80f902103f64d1c19f8405203118262498f3d0b9a4be2202c0f905c210a4010806f02ce124c192833b06820cdc12490290b9a072c6fc902b080a407caf8871325461cd44058011029910160e58db11b5a253402f822502160aa420290228ae7072c4a74413814640720c7c1070ae5028e2099027031e40b481a80a3203e1824818418f8206409c0c7843b0119181e3fc86468557408481a8103055640dc3039025126a112404692af203e108402982550cf64e2a155d02105564094303d03504b2104e81a8103032202346ae90310876407c303902c85574084209832500d640d401082e5020648ac1449031055640b425688f120a625442b990232052074480c81f90dd5104e035903500420b94209901924560a2481882ab205a12b4478905312a2408c81481d103f20cac375c6eb2035181e303892e92bb1084219841f077640aa478c4ad020601ac04e930d05d640a4076857305b2074480c901b0656211c39e928111e207d44ae8238931f00842e985d1205a2f9c81b48f191e2407a193d037092e03ec2e682c909fa406403281cb048240841739023064e47aa120c1cb00ca0cac3b492eb25924c4400782408ed30024005876893130b2417082e3204240a40fc832b130f09049458846930740641a39028919f260c4678f3c9307178c816903501de00f4216826100fa1c6c4c0878b204a0be6165828b05f12606083901c92fb059480c492385960a2c559931e8a7307340e490192036407429c89231e7925e695189030f4e1dd481685cd12eb103c4b8c42d206925ae81392bd203d258e2e8903492bb095481a495180d60414076494f812a0b54975494d90a63c624a3d027067e406246fc4232056014c21088df24c124fe2e99034924724cc81280fb04ba00f403e87132546248c81088db128d248e499902501f6097401e807d0e361e2c38992a31246173449f8947a06e12a4ae4902e927f409412e80fb05a2496c17c828b2045248e715902f0952248c81b493b82063ce479e893304ba00f449c485183aa3b82409c01b1e21181e1d889330926102c2d8804b07621f043de94190c0e40ba304c26104be3cf415590248c0f4db438e87c7102624cc49c8f3d0c0e0aac254902510a2182249cc0f900f921462e790370ba64084177806f26da1c749738021092601a407d8e0310a23cf408180ed0386075497582cf20510aae3bc902b0322112480f804b0c0e01ac0109137076224cc24980691dc207440e9901b2032024c088840b0f821ef437f941903ee40bc15590228c0f1de481583b1032224cc81b88870b9e3c1c81287c70892204c33d86070d760d948134935831e409a25fc0fb097d24ce21584231e7a24be3bc902a90a3173404b902f012a408c443903705d62142496c33f204d248e21584a1081d0f2625383c892070cec81348f9812a4ff2478c0a3204d23b612c903491cf221c81a48df832a409a46dc0fb05b6095c2158e6c918f40740eb90329147174412c92f10eda20944638617114640ba467c1032039231e6c487c98942128c816873189ea40ca141c5d104b21cc404a80930016408c80d8d6906e60ba414482828e630b34033873127b649c40f981f9203e0a24811836f1e061f241b88b8c8ebb174444f875c9147096445148b99e724072451d031110e40b490388b9114640a245cc1cf038e40cc2a7901a914740c4443902d059a228c80d81c5039222a680c85072065228e2e880cb0a9e40cc0e690190236470481192f10eda2094323489f8002002c6db489d812e1244797489182f2409a446d027203e) (q (ReplayFast.packedGroup 6 0xbc4175902920460cac1b480cf13361cf20d1c17d2042019c80c81c50126030c81680c70baa12840d1880b204a03dc446849b1e7a0cac17490289017068c061902d02fa40842ea806720320b7c4c4902283472244033901902fa408424d832b2052068c3bdc1c30745126e061877b2059068e061902d0942019c80c81c50126031c085832511224b220bec02f093605f407b940d204905f60cc849b02fa00bc0d1873c82fb030c8168067005e128481b82ef02fa093a3bdc4a10e7b019c80c8093038a042c06392c889370664061902d00ce008c01481c30e7a0bbc24d874b891e124c467449b80ce030c0cc873d05de224480c81c501260194063815b23f2126c423473dab164c042f3869102490ba617182e9204a408c07b825711f1030e06190271e6e40721aac3732045030e0339019018e042c061848f09561294819902f2062073404b875d2591030e81887310eba00c4061841f0b9a134c0339019018e042c6d88dad039a125496480930ed2406c81081210bc9030e3a591f90e3210ec79e80c320420d5481284370a0f047c8154355805e0d541708506818710ec79e874b23f21c6439e92810842031c411877b204a030c1aa477b8842031c405877b00f9208e12b88a30ef7001411c474b80ce40643a58765839a1cc23a5c0672032042c0a9435580ce406403280c702161d2c17182df2052408c0e5809506aa2244975474fa5164d723a5c0230052070c1c9470393021bea283c7c9206e178c124449b805e19ea1c9c98101d909e6063810b005e4b240d1c325049505f618a8bca82b33cf408fce032069033e3a780cf0ef61d2c98881f90656210411c82f50725019e063810b0062046c80d809302b2237c08f903705ca0bc417582ef204a40a4811902101ee0da4033817d205a141c8198825205e476c24d929c82fb056408f903705de40840d182eb204607e4063801b01ae0b94812817d127e08ea0bec25702fa3cf20d1c159023e40dc177902100ce046c80d82f120520bac811836905ca409407b88df01d6024c063810b00621d9498892ab13364baa08fc159023e409416f82e1204640840d1876504f21734978882310163cf213cc159023e409417090210236406c171902905be408c1b4811d06fe40d42e88c708347046c80d8159023e4094171902905be408c1b482e1204207e446f80eb018e042c01892f3255609e40d186171325047e08f811d005e36c46d688ed20421c0c81685e502c2092a381c8ed204203dc49a8f3d12e2409c08d901b023a047c063802f067e1c0c125497184c640d249ac15901ae006c0be48ed91da03dc27c9033094624d2446c0f70baa4f6c446493591be019c08d901b0126031c97592e7267e4a0427e902d0baa4e7c9c348df8236406c0e482d4910324cc7368f3c82b3070c0ac902902c20e8a3a6c98f20690b5627c903282b3046c80d811d021600bc1c2815911be1d3416a84af095224d481942d591be1d340ac88910236406c1c282d52042047c08e8029005e36c46d689710b9a177c8169035131e22040e380c7021600c41b488f91337068c24c89938a66472c817498f8386096412d902512a23cf24b8c64d02b124d681791db06d22202496d1cb08b615842aa48df9122046c80d81c705aa40840338093018e056c463903311be124c283902c91bf046c80d81c70126031c16a902100ce22440ad80290046070c24788cf917203b2463c495206105660ac88918eba40c2440c8912045056681b811b2036071c16a902100ce024c06388c725d64b9c0ac84fd205a220485d902b0842567c4b88f3c918f047408d84a3094240cc906902c91230a1c9c6828085ab24b416a45e58bba179434b47039b5a36c44879037094217340499035085a2244381440d805e092216ac02f048d031e06382c9005e091c06382d5206e0b7411f434b881a054a16ac0c70592042c01788cf095a12bc2549031205a40cc81782d5049e0c941d2834b2032571c206d1fb2b910d2e01780c705920b541278db11b5a046c08f834b068e40a49c988c6874b10ac46f8f3c85ab233c256902d095240bc1da84af206640c406380cd021600c400d8023005236c46d685cd206a10a420687c125560b541b38eb123b6243c091901a85ab233c2e684a9205e12bc81984ad205a031c164810b005e070c143902305aa40a41d28e37064a24be7089018919f031c1648023005200bc0e180ed125e0a1c81182d520520924467896a925f00a41648023018e00c400d802f1b6236b475884d30492243e2ed958281934e343e6837e818f0b240118029005e070c81082cd05a6409481180c71cf60a02063d02105b640dc254902f095a40b41da84af20660b4c81182cd204a0b6481480c9018e0b24085802f05020a1c154836706e6407c80d81f523b61d2c380803d0515209625491d282f3073c0bc833d205115ce2e882db04b608ec3b688250ae523c630b9022918f0b5481148a384ae5712223c16703dd0aae223902683870a2c0e19031052710d481a41c3a062070c24a88c6840b13d481641c3a03a40c43ae8293040a40840e182ab03a2075479e901b2052024c16c8f2f1017096c81a475d81f20a2a149c28b0b9a081481081c301d2039c81a82930c9a40da323c4231b2d0a4e12d82db0eb903de07b828ba03a028c79e42059016104c102423f9206) (ReplayFast.packedGroup 6 0x40ac1dd82c11dae4e048178645206d0b062098f3d00ce033c810825720624c2c127902b02f210dc816424f807e10c449c423f8396073c454423d8c1240d210fc21f118e40ca10fc1790409066e0bc87f882970c9400681c302ce052c4be4179a062019c0679021059a104c79e825701ee10ac249893f0df9033e06782ef2142019a067c0cf206105560aa9026819f01bc03382f308263cf40e190350042098c21a80ed02f2066c8168887206e08fc25784a9049e40cc8178325019e251c1a595c900064db438e80c282f340d403382f302f240b42f1865682f3173424784131e7a10d403380f70386221c81b84a9205e38ac973936d0fba1c7425f95f30b0a111c80e4067a04a019c81a415582f2073480c40e385be4d0a063d5dd268e0b12061c42b127101ce12981f5007a24e410f87610e35019e2098f3d004201cc2e682e701c64084061921d1122407c01e80c7205a173c216903700fa12a43898067205d031e17080c681c701cc01081c30ba2174c81b902d05ca0b02039c4131e7a0554037902104b622940aa80e300e6070c17440738d6e01c4037876300da0d4c81684131e7a01cc81840e382aa08f4071877a847b104c79e806f2042096c038902d112240a416c83390393124c81841558042104c79e800d038636c46d681c904b609841739021203e409c37d934703f60d04247833711222534815843302aa40b41c98df882ab40ac2528417090a055466041c9847a40dc01081c306de0e6c81085eb0392370c076902311220b8c04a92f120524c4427a87c9239240ca1cdc36f047a00840e186fb083a40b4980903108263cf42168021001a36c46d6875d0736407c9a381fb0d6e25348158241007e4db438e893886df00841b7902101860b8490e901f11220e6c063902c85570aac80e43a5a49e09221cdc4131e7a10b401e848f1c250dbe11e903708263cf40e182db0392370c811889125e24ac4389836f205a128419c436f88263cf44ae84131e7a01f401f902b077610dc20f41c985b6104c79e848f11220ce481684ab094a40c4819902f086a22742b981c9039e07e480d902920460dcc13f81f5203d0ce621686fc847b00842098f3d03860b9481880ed0eba123c25684a9095e40b481790331c56025c3e392e7250208f41738925007a407c90e902123924bc4814902304fe0dbc1b9837110390b9e2098f3d04b60984810921d203d08f60e180212062104c79e84a9205e12b48168e2b26da1c743e3928125ce025c2579033091e10d43ae82e5047a40842f082e7072601ea173c4131e7a00346d88dad000600fc01e902b203e4d1c0fd894d064a0d14497423d88263cf40e191c9047a4fe4814428b80a64aba13cc3bb078640ac817842f11ad09062498423187908fe1799037095240bc2579033074a0ed404b80690eba123c0fd8203203e408c165929f019e14e20cdd02501ee12b42529037205e09240fd8203203e408c12f89a4819f07340e78982818f36c46d684f12bde409a061c1c30e05028e0c0816509e613fc19c4067a5465722006c031018640b4067901b001a123c24f8499206640bc2a791ca801b008c01481c3001a40cc03380c7206e12bc07688b9203a030c816823f204224cc0148023018e40dc0069033226e40940cd80a31e7a24fc684419b818e40dc11f9021001a40cc0118029203a028c89b8f3d04ae4092063d01d0482019c00690330046066c8129031047e408406380c3205a175401480a321ea24cc79e84a71b7e42ec129902f0f8e407c3fd82a911e2190a120d031018640b411f90211122031c80e80a31101066e061902d047e408480e80a31e7a236c8184067847e4084061902d00ce40640638891033640dc2ea824120520b8c81288e72061066e11f902100ce4064063810b05e20bac814902303960cac0cd423fa03a028c79e82790b9a019c80c8065047e0b8481280f7018e0b9c811809505da40a40e592eb25ce030c4ba902c84f308fc170902501ee019c80c82ed2052072c1739023012a09e211fd031018640b40339019021600bc2098f3d085610342e6840f0f8a47e4123832526b608fa05fc5850971003601780bf20420034176867b017e4084006806720320734067901b018e042c44892c9012a408c1b9946c83471734124400da052030c816810b00ce40640d195c70e7e4db496780bf2042073403280c711224b244a7800c834702fc810832500ce030c2b580cf2036048c01793e7049502fe80e828b204a030c81681a3206e17542e3806720320734067901b018e070c24d8095017e1da48118241064a40a41b9839a8b8f019c80c810b05be0b8c811902906561d3cae3449b91220a2c812806720320734063810b0386311c78e41a3851640940339019039a031c08581c305ca22440d18f1d0727059c174cee12039068e067901b006200bc04a80972046068c817428b851603dc0339019039a030c81680c704ae05f649f817c834712a414381ab239505f671c85c70821033e06781a3206e008c01481c305ca22441c981a3206e019c80c81c50126030c8168065018e123c2548733205e40c49b683b5074a102a067c067203205f481082e9065640a41929025019e1dea174d025019e030c81680230052070c3a5902501ee1cf2067c0f7034640dc0be902100ce40640e280c3205a031c085803101d6))) (q (ReplayFast.packedGroup 6 0x8ee1e5845e846f18dc37c91c2843f1be477942058c4e24aa0e4c85721fa3e9c129910683870e1c73941a387ee4fb20cdc66b238d0616372848c82fb4ad42dc41798b4a106c2f34155866e090c95e96012a4225320a5d17f22e20da4879411f89fa0d4a07bc3bd2395034e331910c819f00c4a0940cd825e04b45db40c583a25552061c06f02f1020609a93a309c101e631882a4807f18f42e4400f88921972006c6e50dc6120a005c6930d0a0d3a004c495039e0bea003c2f1236500160b3813f275d000e08a81ae80034074000803f020e409416790290596408c1689037059a408406684131e7a000c4bc8712800700fc0839025000640b400082cf20520b34810893b12d5000e00082cf20520b2c81182d1206e0b3481089030f4d000601f8001039240b480e8f39092a1cc2000c001000a4084001890308263cf493288428007001481080010006059c813833b06b5000e80e800301021c6c3c587132546001c80c81c520360004002902102aa4094006800906860d24062902d0016407c067803f01de0be2005c03f1e72035c06980d1001a36c46d681fb02f240ac0d18240801300fc00180810e261dcc0039019038a406c00080052042055481280d7001a070c8e0902312d607dc4914003800200148108009000e406401f80ef08263cf403192bf000600f4243901f064a0612004c00d012a024c08f400588263cf40e18005203e07d401f80ef01ae000400480790e264ac411c832500161dcc0aa90251246408c11d80072032003c71e8237038a406a005c005203e07d400480790e264ac411c8001007e03bc2098f3d00c6052c00582fa80f3001480f84131e7a00f4004803f01de01f480e82931e710016004803f01a6104c79e800d203a3ce40be8713049e40ac002876d25024db403c8095012e408cb0b902e80f3104c79e803f000e406480e8f3901de4dd481984f5205a10ac6b880c2800b002401f84131e7a01e480e8f3902fa1c4c127902b00be00143ec8107204a0004077823b047217340a580f7206a40b41418279086e4e0481b400588263cf4127902b007e034c068800d03e6001401a80c3077640b20bec00108263cf4003901900f2002401f80ef00c60034958800b05f6052c0e28391023f406c067d1c12045002e04a80930016408c80d93c3047101e60aa9025001200040039019007e035c2098f3d0386003c03c81c5039a406c819901d1e72020438992b1018a40b446d90371c6a0c941d0839106a9031600387652031020601f80072032407479c81cd206603bc2098f3d010224cc102407982aa40940039019082601e479e400f800e406401f80ef08263cf404a8093018a408c80d93c3250d002601f80d901ae03443a64001807e101400084131e7a002412e8257023e407c0fd9020801300fc07784131e7a018c00390192052072c00492eb26224b3c0679021065605f4007935a819f00042098f3d019e00f480f818583f600fc0acc0d7048d033e0008007203240a40e584131e7a018c01f80ef00120bec38980d7203a3ce44758159203d00260009029000e406401f80d701a6003404a80970016408c8178009203e07f4a2b902b023e033c38992b102fa23ac810417d865608e208fc03f01ae104c79e8257048e4082067c03f08263cf412788b88013000400390192052104c79e825d00124084195888e80131bac000d029007e033c810817d023e40ac45c800d012a408c1018097205e00fc0699457203e00240008325000e40640aa902502b21c4c39a935a82b3104c79e825d007e03bc149807c823f00fc202817d0012001c80c81cb007e22e41798325000e406401f84131e7a10c4084811f0e6a05340b381590e3a1f7c25f858503d505662098158823f104c79e8713023d05f60039019039600fc07784131e7a018c17d8713030a05540be85072049061645c803e82fb001c80c81cb08263cf401f80ef01a603440068db11b5a05548129027066e0d040bc901f007a0974149818482f307ec4a64155930200fa067c03f000e4064118902901de00340e186b910560d5c80d83110359019e28c8364800f00fc4c087f9000e1c4c0679021127e13e40339032800f00340e180070d920592003d025019e408419282d5059a104c79e8257007e127c80e8f391266030c41180071b761db207bc03f01de05f2067c00d0555019e24f92a3007e104c79e840f085622e201fc179205a00fc03384ab02aa40ca033c0f7205200fc10f8179205a01c42098f3d00ce033c81082570386066c80c81c5039a406c819809b1b0a08f481b40f7807e05e411f902c807f40c410f8179205a01c403380cf20420b342098f3d04ae03dc00681c305b2408c160902b007e10c41278185113e1c4c04b800b0b9a4ac48178ed7047212941928f2b20520cac80c851b02c90b0616c9023013a40c410f8179205a01c403380cf20420b342098f3d01ee018c0e183bb05824bac04b902f094a3cac076902905d640dc19380cf2042258c4de42c185b2408c04e903102f240b4038806703860b04173841f1e5603b481482eb064d0b9e03380cf20420b3407b84131e7a018c10f8179205a1294817809704ae49c414480eb05b2408c6d88dad09e213eca3c42d9a062087c0bc902d00ce033c81082cd08263cf412b80f700c6025447c91eb25d617343fd930b049e) (q (ReplayFast.packedGroup 6 0xd4a089c50d0a1e01f408984cf0de6142c28881eb05de13b40938d0d1a0a33045da85ff224e16cc3d442ef80fa1bcc1c0832b0a1614440f581130a1e224427583bd0802014c1b282ee8657133c160832b05f7578c276407d8a22044c03e86f30702143c286850b112213ac1fa83fb24c2293c0f58365275d0bbe9d78a4e80fb1bcc28683810a1e133c276850b0a22224403e42af86ca0bb203ec0cf03d6133c1c086f30dda1b7c37386f10b96170c15c82b3055e1f0c342859f06ca4cc498982ed2a7a0e7470a8865222e410c888910b22323e6c88a9103008a109c079807c8227133c1c086f30de2118c17781132b12144417d84ed0b86224416094ed25d2429217dc2ef02260fec37895890de60e0428786ed0dbe13ac285889103d60bec1b286b9099e566ca6f95592a36167c17642fb88c60e741af91150e224ebc07e904308e64472089c2ef0c520e0437386f10226146428e8515027e2f8452c82fb08ea1e5499e8c5718621e16ae984e088eb18a43f4880309c23464a878cc885f71bcc37686df0dce1bc41e7847505f6172a089c78505de18a4089888129f6227a089c88d08c6133c1c086f3242e044c195488d8f0a0bbc31484631102227444f83e307e6133c379959b0dda22344c5820f0b7e55648248c12913f0e044808da918ae3494107830715d217eca50489d85de118c446820f2a19223637986e70de2171491b8e9f26a237a49b744ff89fe1952440c78505de18a423183810de631cc6958307026a020418f83cf08ea1e549dd87572bae066473747858c522f82290c509086e170a17dc2b900010bbe3148be10c5a2204177851713fa1454289862907020beca538d1e85f73484636889d19bd0bbe440862d0c52223444084cf0a3a07ac09f862d13fa118c28c83fd0d621b9c363840521021b9c36384630dda1b7c378847505f6000407e82b70a4219541778785066e243a44ec3d30101224627c87a51cfd22365f08d5129f6347a440c3811101221e0cc8ea8910318b4314850b0a1a14445f08ce114de04b4637933d1a864e9ca8748578d121a0434786952835212e9628b8e86570cac2ac4849824206ca421cf09244d0fae21483ea88df1a94237484188ae5792417c49728dd20ae12b91ce904b12649e846478926191a0bcc6b502f1208e2b3945482e305c4902480b81e257a2400c0392bf91fee35a95d88ff301bcae547f38abe3a023f8c06b24251f660fe94468f971b343f847c9884650123e3c4a72ac91e9e31c95728f17189c81f477b895e212a3b9c69f1cc91da631691f28ecb1a74a7a47618c5e23f23aec6d126651d3e35c94d88e9b1684629474b8626239239fc5ff15f51cf607481ec8e6303fc713471b85c243d2381c059077a11f420046fd8a9e47ba175c2eb1cb11bae9e3918c8d930fb4241467b87b63af2335c249243a168c2e24645a4b60dda106c2430419190e13e91fe8c1318fc73b45f98d464ed210fc6a5043d178637c85650b25175609a84e08b8f1b9c378936e8b730c440908de08b6b21240b245738c4e18bc59a4539826a326a153c0a9238a0a9a283c5a7050d13fe16382bd070257ea27dc3ed2775138eb08865c868713ac1a1445180ba11421d2c4eb027d0bb61a8835305da0e9225fc1db0745128635586be89371b3c186882e88ef1a7c3dc86d7101a1e5c52d85b682db0194031816c888f1a7ca2144139932110c515440d8d3e5122202c76b06b90d062178340879710f41fe439b8ca237621c9c693062a0c4c97f93ba86df1a8ca42955886ab0fb4aff4349894e03da195c1ad036607742a942fb85f60cac56e434380ba5304201434188e216c465d4339805e00cc8dd8ea308050cae90d82fb07a62b42193c05d1b190bee565921a85f30be4097813513fd0be652b812d17790ba607f80ba85cf01646c642d9891a15848e5848480fb01f438992b10722310c1c38c8285ab1c1c33585b485a30f6c3e541b5836a54fc1bb42cb8c5a18a46a942c1a84649ea155cea7248d0a4e07f827980aa02da127c55f0ace093c13c8293055611142878d3e8557159c127829309ce13a42af85630a1e352c288850d14ee33ac25a82ab23fa1e44859812d17c50aae675912d0f2203a406c920708be00c400f9087224a44a40d780b7010e109c9e442938a1e3432141d429267909e64c2824f8abe138c2b385630dba093c6a48d0b1a7a144453a82790ffe200428688090ea620dc67491b9249230946ab828318ea4d14923428386222f544898595261e354a13cd50f0a1a33a2127c55f09ce159c2b186ef049e542c13c8cfb0a22293c2868cc105061b0c41a883d0ea6200c2c385370ace06ec0968bb4850717fc1418d0484f3157c2228279088a18a42af87d1179d093e12782930a1a144452242938ace0a4c28686290fa22eaa152cad70c023382149c50d1981093e2af8b6309ce13a42b385630dba1bbc1278cff0526189c682890105062ed43eb86bd107a1c3c4018511149e5694ade812d0b120c0c605816f237e10c411d90a88527159c27382931a0a17fc88642938ace157c67d86990dde0a0c41686bf0fe6199c35587d70a82302c2cf81a117aa3132141c5f90b86167c683424f8d32157c5b1862929ee093a13cc51114cd093e31485630d324d0457c4241896a11dca87417d843205f4191423f80a2498211ec6cf25c1) (ReplayFast.packedGroup 6 0xc1c09695a5267a19943c987950f2e1e3c40b870f107e1eb46a4862102de1b0c1d48369085a4382386c69925b21f443678a268c0f1b3c1c3891a8bbf15ac2ef41a78c0e0e040898067034e2e3c25185110fa2289a0d3c6070d32069c2b580670d9e1c3496c8ca88e1b019c30386990d9e1f4c3ff81a70ad61c342c38bd08e1b181c0cc80670d9e4bdc1078e5f04d21a644168757037a1c34050874b85e60af2303c381034e15ac08980670bbf352c5f18c770d3e16e636792d887872f8c63b8d2f06df1b3c2e341a7899e0e043d28509034e146c21d850d03d6044c1b2826f827e0014296907c834f1bcc1c087a52626069c26785090dda1b7c37386f11102133c1c087a50a121bcc2a994ed034e1bb436f93130e960f0c03884410226566c3788693024216e4a8d836f0166123474f83f700a6515c32085e3109607241378b08865f383405541a7899e1bcc2a983810f4a1424a768381099e1bcc2a987a50a12129437386f1034e10649b741a78de60e043d29313099e55b419781a70aa614241e180710332044c033959b0de2177c5be8607108a525c6aa4845aada21143839305106e22e43618b33299d22e66138c772b8632e2303c6f1099e1bccacd855307021e94284807107860cbc0d393130bbe55b45f086f307021e94989832f01ce133c2a9844102262f643038641296e25dc40d460787020e743d2811300ce133c37686df26fa5344349860691530e1caf3460797c650f497045df9d46167c23c94570b850cbe26786f30aa60e043d28509094a01c4acd86ed0dbe1a1c0d686970c0e0cbc2ef4607894a01c426786f32b364d44303432f88320cbc91045dfa626177c303c6e70de2181a451cc8907a631f2319c6330751044e03383810a32143c28e85152ada228c45485c70d3a45ac3ff86d70eb22f4450286f3025e161c08981ba91532f0c93f88a5825a14b2451cc5b03d604fc34e88a313e22e145c4812f1e5a4fac76248a38d3a10044e04263a1163d4c131907a913f1474a51489da11656e4861488d8d260bb22e3c13524fd0cbe37986ed0dbe1b9c37883ed06aa0ae4246406780ce16042bf8381065e133c379959b0dce1bc444680670afe171a446d3630cba0e84ad88e7a910301f42ef93390ca9217e9c2959f0919181e73d865488eb189c6854081993653ec5cf4067865e1ae426786f32b360e0436f86f11cfe154c3d28eb500e20f0c03380810a3211d4989408180ce181c040832e8a433214a7d8b928103133c3798553070239fc3d28eb5078601c4acd86df0de2020423ac91327be088ca8d4081899e1bcc2a983811cfe1e9475a84a507861ae4378841f264614841b2958480cf181c26786f30aa60cbc1c08e7f0f4a3ad41e180710d72566c03384bd06a20d3400e868701ce020420c82488103019c19786b9099e0e043798e7f0f4a3ad4303834d2626178c74f407d8dda1b7c2f2835680cf35b4267832f0dda1b7c379806726461d2c1c08e7f0f4a06340c981950a3a3ad42a9807d094a0f0c038959b0dce1bc415b82b31cf6069c01a8061079e194c2f1884b0c4e2f840e4847501022ba2425c85f03922bfc420d4fb15cd019e19784cf07021bcc73f87a51d6a154c36f807d094a0f0c03881990d72566c37686e70de204fc033931310821d2c4fe83650a2a07ac32e82b7056639ec15081a7006a01841e786530bbe178c181884b063e217e0e48a9690971e543f484e11a4521063138be10702189c4208ab9187e315c10c83d712b1210652c8831a44a4cf2303c3810de639fc37386f12672536ca614475956e189c55c432f80fa0e0419784750c0e20c41c38633026a529c613851d0a2a04fc0f5835b20f920c61c0807d065e181c1838475099e1bcc1d487ad0f661e3c3cf8803063e56ec0cc95710aaa15ac2c381351a35181e5c08475070201f41978387290e11d41c0807d065e0e745e18be30a3a145409f885f03d650b223acb9f0de611d473f819900fa0e041978c9b026a569c5d2447580fa11d409f857706b6181a3e1c1351455181e0f5946b193511d628e8cb9070201f4197847509ff53ec5fa44758d5614e4961432f8de622441978b8f08ea1474251cc5b29f631da23ac13f03d6100423a835f0a322fc46358c43144e4a9c84587950e1e200c0b784350b1111d60f5907c865f0e7428a851706be0cbc5b58be917de1004a53432f971e04fc182840120d2427c197884b18ed100609a812d143d0bbe5f0813518ad044e2b594d280fb143c2008381111a537c36f86ed0de6044c42082ef0d72133cacd84ff00fa068c44880352a3612f41a98125048a530a03ec4ff111a1bcc1c084010a2201f4410889d08ea1734299889109ea1f0c73f911f028a076c1a688810bc6448c41884a305ba181a44ec11308020e0444694df0dce1bcc4209359099e566c378850b11223ad42c08e7b113a0af405880b31052196417884bc913b4adca36834c89ff10041c0888d29be1b7c37686f302261434420935905de1b9c35c84cf2b361bc4448931305da1604a8d80b31a4e39ec27f488d8a220d923e1ca6f0c4e29d2200c35d07020e7403e84010f8622060b3850b03d644523e1c7270c4e2f846ad8949025a1f0a200c51108011f0e96292c317d910061c0840088eb07ac6f295708803142c195c1eb073a1c4488a42ef8d72133c189924f1122)))) (q (q (ReplayFast.packedGroup 6 0x8fc386826284270e0451083070c0608643c58a6281ef03dc28e89f881ef2a5428c8ba302ce01dc0f580f3178e143c301813f0e1a422a079c1670a321bc49ef850f027e08fc0668f52808703dc19780f30426010c966860515910cbe07982130086019c197933d0f2a1d5c923835f8a1a3352197c0f30086084c99e87950eae019c92394a71a290af60e082cf23064b4c96342ab8d3252720b5c16f02d606ec0e0858901f200f44238473065d084e1c080f7186905b61b2907c81ef03cc02180f7075a4d7c3d68669275103de37386f11bf903ce1c08b8f00ce2f3c0798043248e1d543f2928f0a222f0a079ca050c1a128c5e8806700862f3c36786990342491c15587550ea21d6441b87430fda4c1440392350d8605b40b785870b12199c334843501f215bc2b6854106d60db404b84670f7d01f60d98123006201f2021c04301e6019c5e78bc30936068402180f70d9e1bcc37882131756181454e4213a21a1b0c41a87530fc61fbc8d08e3f079e11ac2208bb5037a028424540f781ee010c0798bc281ef010c28d80670786126a079c6df0de60e0403384a30d76049c07b804301e614341098baa80fb1ae44249277295203a40ee94e303b601f420f4213898e1bcc27683cf17c22f6434c85ff287503ce28881eb0a1a238426384ed2ad23ae41fd80f3109e0af2079c51103d614345bb8b6f16e20d7c25a911c808703dc093806707021bcc36f804301e6084c26384ed0a221434ab483fb0986250415e812d1411130e0968868857b131ca8d91bf12263a1c467927701d2077420f94e28427010c29c40f3826a010c07985111366010c37981270a221a6426384ed079e143415e85ff2876084a15ec12d1451084e0968a3081e7010c64a80f30c4e325a079d563157d010e021850d0a362292021c13500ce084c2888d150936183c09980670426144434c828903420af430888db0342130c1c485ff0c0a010c3fb87950f1e1d5c40187ad037a543c1d680f30e41010e0d084c307120c1c37386f1008648d433386070f5a5742303c79f0fde0db4303854080870c1c41a883d107e1d4c3cf88030f6a06f41b6950f075a07dc0214611860e1b0ca508835107e083c3a9879f0f6a06f41b683ad01421d2a307c1350946084c2888d1a8c0f184c42644e581ea181a261d5c107510af636784e525ee1b5c72f82f3041e1d6413482bd014206f2109c60f0936019c144812d042629bc09380f709361b3c3078135025a0a240338213098621ac25181eb0d761a641c086f30dda1b7c308884b0b3e0d9429884c72ad211bca31884921ba05dc0d080992a5e2842425c12705f23ae452584b51e5a18a45384611824e492441e88032a1e293c75c88a4898721ac37986df10da28f451c8a0b2ad23ae426384ed146e0feca8d8913147e130c5204213948a1b3c18385ff0d8652848869353106a20f441f82130432189c1c4838b0ea61e7c40187b51c9e16241d684b3096e24a49388e5d034221d2307c4a3025a29aa24dc38109361444306812d144d18361c08b8e898718a4939449b8702212a07bc38101ee0c34192849b0bbe521a24dc38101ee0c34192812d09361c44a43449b870203dc288884a861b2e0c09a812d1852144450d40f780ce39a407b8135172e0684262830d0d9e1aac34c92e1246a20d43cf849b06da18445f040f78946019c73486cf0d561a641c086f325c248d441a87ef0986126c07b8c91034215043078c9681ef1bcc35584a31cd2019c18684c70a2203dc51895a517c1130e09384c301ee325c355830d064a1aec288850d03d60d7c30690dd036649dca54801b01aa021c9d78a348c1b06845cb95a5145903de35d81270d5648d441a879f0d9e4b84313862901ee06846488c871d72327a07bc325061a0db43068613108a13b428881eb06be448c88d84a901ed237e122864b29a1236e6668bab034e33521d0c3a105c6536a45fc8bf0b851d2e134874a919f1a4c77c48c790960c8a45fce870446172a45cc47926e122065f295bf1705128e28b84a28827104c5ce8ca10ae20da23e1c0dd2a361f0a425cb8f026a316a422cca3173e326c29c83688fa3485c47b47c38d724acc25e470d819a294409a89f8893b127496446a7825a1f0a310cb9713e6568c5ca44018c4210044f8460788d2181a310c12d025e2e1a303c491029d16e63f1928e8947142c28a80670702128c2dc8135294e29dc63b95a31a7d16e64528c5b2b523452251cbc3171e0f0e5e795a314090da69d1928e834f131409a923080cf069c28b850b00ce044e296812f025a2f0a033c369034e044c1c0850b28b6019c28588bf171e2f0c3678e8c86d3044c1c081a70a16019c1e1423d940604bc0968bc0834f069c11e8b9e834f0e040338113034e1ae41b484a30b72177c11ec1a70d720e0403381130d4e0da425185b9047a2fc418295a50a221c422efd55d171d16e634c839d0bbe16e45cf45df8bbe30d45fe86cf1665177e34c839d0b73246c1b78ee689472f8c65c8c77184e1a7c303436f8a220d7a1b4c1a70d721ad4089838100ce0f0c72a86cf09462e3a0d3c1130702019c26786f3034e15542b5836928b618842dc8c6b06de346a2dcc5b909450da637984cf034e15542b5927b02260e0403385df0d32144427a850d06d218865e885b9171d0da60f584410e1a31ac6548a6b19b2) (q (ReplayFast.packedGroup 6 0x1a3c34a85ed28424c021f5d42707d6402a310c765063e19bc33a947c8b831a8c3698cdd11d114fe2d181fb0b89130e23483288937026ca25428f88060ffc31d93de82b301ac02881fb051e130c0448159047e034406b80d923ca1adc24d85dd0a7e0eeca8d803502ae055430392a90979126e035805103f60a3c26181590112034406b91e50936176c3c0931b045614fc33086b70b82089402686691b6a0c44310466980d601440fd828f0986056404480d101ae479424d85db0f024c6c115853f07ce450a330c3e92a591886066957a89370144261808901ae47940fd849b02b1152e2a584a72a89184e1c083768c231a6c34e8d208c1f18e476d460da36e13b2303d3cd2285130e21e81fb0a7e07ec26145438da21a5c26ac4d709aa00d229fc0510456167caf0453d8c7e07c2261d40d0947545432b449b83f637cc115446ba85623dc2e444678902389a209c057045510063678c76878706341d2427583f20b4c13a40a5814a3f921b5c69f026a2f7a197c09d28710c3601387f285730734861415982b2022213bcbd71575084e40c8a9d042e086458e41a7873a3ac476e4183812a024482c41718df2159432e84890202048a0b5c63d117e11e497f41238912502424140f781ee340c3188b5e81ef18bc3168b4881e751ec5af862b1aa1033637386f1246e0acc32e407d862a09da033c04300ce03cc69f838100fa068402180f318ed01f6066807d026a010c03380f307022e943aa92230fca4a3cad58c6480fb128c02180f3019a01f41c086ed0dbe048c07b8abb0a2207ac5128365025a41f40b8831f0f2a1c3c392816a82e3289455d84c706060c145f786b905da05c47cd807702d7143462040f781e6010c03380cd02d62bc407b851114c903de07b850d19a505ae0668283008603cc2334123808634bc079c0f3019a01f4251806707020a242878183042605ac0d3851d0a32295c50f89d7024628e40d08a0f0bfa0daa0d3c1a702d614740f5813f026a27445118519183628720b5c6cd02ce04b414181eb027e41f41ad83250572103497187eb0fc61d1c3ac87970ffe05ac4c842b998aa2ac428c8c1b186d0a0e09695a882470c141418123143d0a0e26281352505084e1c0807d0a1e03cc06680670426313c688851919862b8c37380f714a2110c1418c0c8427019c251838100fa033428e81350a1e07ac09f851919aa422c1098af301ee306c630421394c217f44ec418380ce128c373838100fa143c07980cd030634c462e8aef1a1e04d4ad5878d0f3256cc60b844303d604fc60d8519199d060e287818318d21474628813503d604fc55a8519183630ea0c1c6e70342069c68b8831025a294c2218c0f2b861e84572879b2b6503ce06680430946019c1c086f30de203cc6168c9d194e06842878c930a3256ac09a84c50f1a1e543f687570fd238fc73784df088202841e7848b114503ce07980670702010c6508c2b04260332079c0f30086060c64c8289166e03342868c810a2228cc07b8ac681e70e040c1850f1852033428c8c79157e03dc079418385120e040338043019a136437381830e821ffc15c8325061a059c2218413166d0c36366869f05f21fac3f487590f2e20b409a933d064605ac50d42f9826a4a3a15cc1a7061a2204131d229251d060e26c87e3251e211418641238342098a066c07d08d6143c1c08519094603345c28b8b0a3a07ac09f840118362a32066c6e700fa11ac287838100ce033409181a117922edc0c1844316ea2a54141c387247656ca0c1c06708d6146406681a11746128c4fc81eb00fa2f2426c812f027e306c54a4123972e06845c140cd88d601f425180670702060c28780cd05062e0a066c51d0ad61ac428c8123019a27fc0f5851913ea27e419789f0819b1ac428c856b024607ac287813f20d60be40f5813f20d6033428c840105720cbe87285fd065d060e23584a300ce0e040c14123836649dca548123006203a420f85088307060c5c48bc50a1e14745dc95a313f5060e5f081830786143c28e870d1dc6161a1e1c3c323ed11ce34d943a87871e7c3f7920f0a7a14fc33086750fa6184c1b683c288d7010c5f1407d808601f45f1838100fa010c63b804300ce01f469f95a9008601f409a8d2f025a010c03e84678a2229da079c51d145501f6079846700fa56a403e812d026a143c28e8a5c88cf01f407983810dce1bc461a8467026a04b4287851d143d119e2878c5b2ba64a3a03ec38100fa2e3a1e1c50f170d0ae65d095a313e901f607981a10dce146403e8b9104c62dbc22189f52b46143c5d0407d80ce01f428782838a3a188203ec38100ce128c373851901e60684233832f0de61bb436f86f10a1e14741e181eb050604fc03e906b13fa4f7c15c82b3047e150c86d4467973e143c1978603078714640d0836b0a3a0a0a1b5c6e7088601f40f590e4865f068437382631516110c4e695a30a1e2a4a141c1a104c627bcad18b7284c70e1c91e88a884272b0428c8c7b0a3a28b407bc12d04c503ce2518067070203dc28e81eb01e6084a131d33d00ee1d143ca40f3825a14640798af304320c8c3ca870f0e4a30e428788da81e7098c0798af284c714643788cd127be4c0c287820f079e51dc66140f380ee03cc0b7828318bd084e251806701ee14740f585190de2276451d821314be4f7c28782b3027e) (ReplayFast.packedGroup 6 0x84480923700be0f9c43086a30b3e1adc1e687450ec60e8631a86d30db21b748f083a11d9e122415a932c8ec7167c35b86a3004253e435680c327391d160ae86b71d5a05541ab473fa44253e2390d3290ca519fe26a855a8be70c442f946458aba1bd22f9c64523e902ee05d85e78bce17ca333c4c70a11196ea1284a7058117ce58085fb1a9d179e2f986011609105e39f87450e7e238456842c18992157c16043cd8c9210742f3434f8c4e2a121a2c4cf0b02538a137c0d501b2160a0c7c6a50da2132434b40bb8176143415241418ece4c7205dc2a50a360a9435b8929031e02ec324841712063a7c32b85e7260213e42bf80eb01b247f407486bb06ca5614abf8141255e09ba0a0c6bb06ca05048ff865b027e05da0a0c01b035d02ee3b18243048a063c49482a50042106443b868f0d020c4418a8345066e4c04abb956d017621ac0a080d50b024cb4033839b069e08ac95787a7087e24942408a7514ba299c5378a4f0c4e1c821a7c01f23de19fc2b44141804225443df8925140a27b45138a6f103218bc97b40bb80420c441e6814101aa16040eb81dd01762184957834f087d02ee00f91ef027e19fc05d8176828300840a080ec879b18e44954141862215ac18a8693004222a44308141069e10fc1e6890d2aaa39240bb434faada0f3c1f08b47069e199c9358bc316a64f4c69148a9aada1a64041843f079e0fbc5a3834f0cce4b649358d1a90ef0a9420c8763031e24a435b88a90bce13e412286b70d7600841b283512862133c43b892e9153063c0108763048a176c32b84f90d6e1aec1b2835110ef078c4a8880704dd1d8e0c786b7054a1aec20c876309f252fa1a7d56d069d1bc63788e4a869f2d1c970434b872e0e64076418f92520a9435b80210832491443b818f01d603641d98649120612c432b85a50bba22a46df94150ca61b94448845f07de53320c7c2a508321adc1a7834b031d19fe1f78485121a10fa1a5c695068a14220c7c34f054a24a443b88ff0d760d94122841908421adc192818f0cfe1a3426784f329363acc948834a921f019c162434b827e447c88c90bf22360d2c83e418f848a1adc01094e30a1224bc0c7895102ea3984487492fa636243c374c6e90dc21972495c067082523fe1a78243048a0a9449488770832491434c802102f2504401a869129c655b407680830cae10fc17987bf079e0fbc5a392e10fa6199c3d6926b075a326a1a7c2a5083249143b1834e90ef106443b864911fd21de18886d30832491435b86bb00420d941a78245048621dc2ed892b068e0e6428480ed0cfe133c3038083087e0164a7281eb035e05da495c3110da61adc75984f3121e1ba437086ed0cba009466b487788321adc01094110d221774a7183471d3e195c3df8cd6869f1aec1b286b7004217acabe834f06a6192c4548da7010610fc02f8877153a2bb46a389de9253144c1524925887e53949d745ff959218046574413857e104c16142e789060b9c24442a5854a18142ff8b008a8f151c5f045dd8d22177428442918df20a42491c1610275245634885032af9240e32484170bd50a9e31882a691fb13644fe94a691f3090cabe48f18d96354a476c4d1114923ae09a93fe91d30b0c100841281930c440f081dd01920d5a473d4a906ad239634d895491c317ec66d48db81ae475a467c8cf11b611a4232905a91b74614238905e919f41848c9846d230d22fe430835286970734086834a91731584306c4cf2c29005e00b860c865f005c197449b802e126a2a1c0170a85135600b84d48c0f005c30345c1802e170238dc0170e3505ae00b816a8f87005c3e141a7802e069a455c0171171138e00b84e28727005c1c94339802e0ce20aac01702a922a600b941c914b005ca4a48a3802e515a003c017000d12f600b84bc912f005cb194883802e54ba440c0172c5d21d600b8e869053005c4144871802e23a2436c017236921ae00b913690d3005caa64863802e5562430c0172a35213e00b8eb0909b005c826484b802e3a8a424c017283d211600b92fe9063005c6e14807802e43d23f6c0171e551fae00b90528f7f005c73d47a1802e38ca3cdc0171b091e3600b91e681db005c0764035802e00d23c5c01723790dae317836a8ecb0f6c51b436b84360daa3a5d26b0cce4b82036c3db00da199433392d727e51d1e317862716791d1630085f315a51c8626283db24d51c3603386f48cd31b2c67443dd9996527c66f41f18c6e07c2070c243295903061d883dc80d7157420340238abe3aea00bc6690182005c070870d1dc201ac011909d06ca143c94240238182005c0118f3500df143c1b2406b80de01ac0e4470d8cd201bc035886301823e7a33dc493081519a67ad88970cd214644554669802e1aec1b280c18a3619a2038c0c100f501b6316867a802f005c386806d00e221c2386c70d002e2184036c51b00d91c36036870d0a361364942470d8e1a01b400b851b294e220a00bc16700da008c00b80710282144c9d840718a1a01b6386896912a63d6c0368721122901b6037806d069a56dc1c28f5b00e201bc1d487af106e55f491a86a912c11c8647091b9107e1ed482483ad041e0bcc037806b2a691c3628c86699eb625b22fac5f50cd235343018ce28cd317f42fb8cde8beb2b5457f85f516050fae1f59013234646aa330c6930d12))) (q (ReplayFast.packedGroup 6 0xf5452342af8da249f445242a580ea481c1a48508849b45ac60841718a4e49b492040e38dc61b9c15f40b9856a02e2066c9411821031e20c84790b3e4a5c293408387e236a2002c0050a1a0a92002c0bb02e20a9400282ff01b2035c32b864d010611e4123852681071d7c041800501b2035c0b882a501aa0bfc32b864d01760e8c6b686e90c1e008435a84190cc20ddcaee827d0ff61e2c44b92332ad5020e0028171054a0bfc30780ad01060424021c51b03d5001605d804301d6031c0b88639054a308400280e32c6e0d54066824d0c024d342fd8455055d0936a2e865d0dca1b22071c5e7018f02ec02180eb054a240c12385a7076500161528513017605c415280430a8e0bcc01084bb02d6006c05b803108f203ac063824d184203a41d18179246a20fc3da832b0bf64abc20a843f079e00142ff87a6800b4abc35d80bb06ba008449a88972466038c002887b13ae273c74d89d8865702ec0b88c21246a20fc3da83812ada39541d6832a8bf702ec0b882a518421aec91a883f0f6a05e41ae82f301d603a41d185fb0bff083c1d6892e8bf700840b58031003611e46d487a7112e2134919800328e5151e1528171004212ec0b5801b016e02ec02180eb018e18e4610865d1ada195c16186e5095e51fca80851b055d12ee0b882a5008602ec2f380c781d618e432489030cae3a7c12384bb018d0d862a394ab2b7e4e6a0d4c1a906c2155c34a8fe286c306a42ac432b8a4218a456285fb1961010e0b880430c720a9405d80210bfe05ac00d864b184222ac39e813f06560c640d28edd03560aba0d2c31909a6057c0d28124865702ec35d836103d600840b5801b255e04fc19580050f4a13f49ea80b702ed0cae05d832a8c9711e42938bd32bba215477f45ff82e20a9439e85e70176010c20c864b0a2617fc47989298d021982479c6b51fc60df413e878b0a12077caa783788bff07ac05d86bb06c217fc1ce911491571be49b7464b8c7200843df80ed0c9650442f585a72bba104a39ec51b0549099683b826521ad0d3e42293ba82e30d3c15285e70e7a05c23d1c1ab17191d3e0d5945282e32d2c05d8c211caa05c4a88874e8e7b22ac1aa872780ae24a2300c35507da4a3424245738ae623cc65545ff81761c9c30085ff0e7a0e1c55547738c56354a3afc0bb0bfe1cf4734893e8e7b2af43008c6e8a8f1b2c612434f854a4c841a745278d6a4b921a7c2a50ebe151c39e87730d560d3c30094fb2b7a2d3429389ea869f0d3c541473d8c5618bc39e8afd042a41223b9c0bb164a180453d475f8f4602ec97086ab155602ec300875f0ee62de24a0d4fb16f124fe5558601183d1e8e36587a311e11cf605d8c1d0c022a9a152c2a50e7905c634c923502e220d249dc135177524e607f82c2896712cc59d8629167912ce315863119790e3e8dc883f0f6a20f440186ab07520e341c7935f0b1212dc2599270926b0e0431c886d05860bf41d14933856a195a045c08b20023ff421790068d0f54947f6842d2319063e263855f0aa615640c785810d0d24ae365891a8e9724ac3a542a5854a48dc10780bb12661814a95493381762aac8248a9c925719b426d48a5899e229230fc61f057d249637c8e508187496c06148ab8c6a13ec1f685a112551fc626a85528e9f1b2c6ab415580660552360c63d115513ce2df8606879b058442243a18d962c220aac031003e496431e81548187092417082be8177030c28980ba855f0abc2fd8d391a521b0453942af95da277c3608af28177030c28580ba82e31b2c3e996350c562a0205dc0c3017605c4066873d017618d41df86f90b3e249476780bb12020eec6f9864900421d3c3df40cd8df218d435182911ca203345ed91e324a20adc11b40cd85221a8c48092370c9203341f382370742551a0b8c0bb01861cf491b9259246e18d437c865d251a240402f86b90b3e0f343518021124a218c710817084870a0416f944482ab008442288750b85030e49a80c30d7602ec0aa8939055e00841c986350d7210541b2824302c213cc0b58dbf24b2197436c87f0855f02ec01083930c6a1a8c35d85c512661a443458685055d0dd6124951506e924e606189350d7602ec0aa8021072618d435c83650486058427e84f302d624cc92c86350fe21b649b747f18d46008410087f1108a10fa499c6350042172caba8844917b040445e40c3926a02ec0aa863526061adc91b893300420e4c35d836502ea030a49ac51b02a924ce21c8159273924be64d950d173d24ae24282d91b7e5172494c0b5251a22f2492c635277636442e2491583b61c2a47fd2e9004d187e30f82c291c321848df48778d2621da1a8c69306a120660108818915308fcacf85ca90ef1a141214819806a21d43e8c3e727751d8e16c94af09090d46a0085c4855f0584157424386a6090c1a8474585c257ba0aac1550e7b556c9d042438a7e55020bcc0d90e79055635d80bb120248dc02f859f0d6e18d43518021079a1d140aa85312b12131c5ea886308b2220c36c960124ba197404392950ece194c0f194e3048656b20aac51102ba1aec05d87450d6e167c1e68901246e017c31a86a3004246ec1ff83bf0ff605e420d94f10fb209140ac815529de1f4411281970086075c3d0886b05851d1648083f50e8a14c2061c59f0d6e1a8c010891329f2030c48a94be8e8b) (q (ReplayFast.packedGroup 6 0x125425b815b26ca4dfc97d81290266053c0de819923a2087c606425d89fe2db2066c82300921b2c00286990d8620d43e98627019909360028049049a1b2c8868629180653ec5b8424d800a0124365824d0fa24432126c289000a0124365910d0d8618a441a883d107e2fcc6038919122e2dc43a988030f6a161c1d483ad0b1215ac24a8aa1039e0b3c17b815b00124dfc38f81290266053c0de8199284a301410fc1a1072904a636188350ea61ea48c181c0809301ac024812917c21aac00286bd106a1e3c10f8b39104656fc574421fa9f614445a741c38d7a20d441b880905a904a63558049000a04a435e883f0f6a20d43a98be128e2083c18293ff043e09340e1863f026a0ea49168385070e0bcc62b8381058e028405981bd03324e34426869307ce00fa0e1c3050d5600149ff81c3209109360248be1060a1aac03580050d7a4ffc41a878f0a2204d4126421f825200140248be128e2083c35586bd106a1e3c35d821f104656fc9169575246e0bcc1ae8ae9049657e210fc04917c21aac00286bd106a1e3c035830f043e18b4288825c843f01240028be10d561af441a878f1a02087c56f430f8d56001435e88350f1e14441b084a084bb56fc68f4129809201ac5f094fb0a22325a040c67109bd005e7af83f52c56088c00b404980d60204002804902521aac35e883f0f6a20d43c795bf0bbe0ea2094c5110d561af441f87b50c6501260358049025200142c8862b071e2c72094c5110d56001436586bf0c562d4a024c06b02520edc36986a301020014033823704ba01241c78bd080930014035812901020edc12e86ab0d7a20fc3da883d100620d43f187530a360e3c727858707520eb42c481cf071a24145d580fb092a1ccc3fe85751d36131494783cf00920f44095890125362f7418794ba871f1aac29642c5813a0264162425d8d461b4c03382370a22346c03382890a2218dc35586bd107e1ed441a87530d76393c1d682f317862654a38820f246e0d5415f82c71a5233343ba838f046a09741ae804d1f7d0ede002806b0d561af441a878f0a220edc2c886272b7e2f621dbc0050d9612843138d22810301ac2888080857718e496042118a2e01aa094c6ab100a1b2c0358167000a208c35f8629176a46e4419883b102220d43c786ab28e24a9c1078047246e53ec18287990d9625cc56c8cef10aa04a4108859b0bfe175c1db82ba904714440354805a37220d4355806b000a144436586990d7e189c4028822910318a4594485599de08d456c484b8b0e221c0dd4805a9f651d23afc6cb0ebd1e2e365869929d11c1626495372849164635586cb0d7d14b618288ea80d70014035852d142e2a9c5fc86c3107e1ed441e870f106a1e3c1d6870d17c114b60358a75000a1aac35e88350f1e01ac382424d9a3e2ba410fc2191da901ae002806b043e28244e786c3107e1ed4126926313c50936002806b043e1b0c41a878f0d760d8c34c9635141a093450986a313de53ec507856707ea24045df8a1529760c1c5038415110109364e7852d13dd087e002824d00d6087c2c886c3107e1ed441e870f106a1e3c9318b0d075a1c36096884b0645164600286cb14f618ac886424d843e01ac0028a9f163e2db409682150f51087e03586bb06c6001431c821f027e0934351878b16e604bc83e8df703d6163c2c8870c8f17001440286c3107e1ed441e870f00d6351c55183ad025a2152126c6c3106a1b2c1268b790f162dca126c24d0c4e23f4608424d8d8620d4365824d0a5a45ac551421f8d760d8c44c8639043d21563d4884b84ba05ba402c06b000a2db427f8a9f0a5a2fdc31e86bb06c6087c44b452d8b32189c10c88048387083c0938f5e80d72154002806b038614b400286ab0d7a212c41f87b524c62c72452d1ef004d212e3658a790c561282296c06b112e1aac35e88350f1e4a9c2968b390a16061a296c78f1daa083c9538127255a56fc36489d71ebe27520e1c06b112e1aac35e88350f1e1b2c452884b162218ac285916b172901ae44b86bb06c601ac29686a30d561af441a86992c6a070c5c78bb50aca1052296c6ab0d7a20d43c792a70a164ab4296406b8df21aac35e88350fc61e3c45589f311e604fc5ca812f0a76019c6fb806b172d23ce31a821e915718d4455821f80ce087a455c6a7254d212e59c884a914b274c9568a8e9133001444bc6bb10db0d8c440421f8ac6087c44c886c84af095c8ba48578c72035c17f8857057d215635586bb06c6001435e88350f1e215444b89fd254e2f6244ccd7f02e921563138854912f142c440c1eb224121c6365910c90db087c346817509da147c99848558d9642e2425d2a7025a2792411d635175d1f46315862916411e2e313916a8ebf18ac3e9473d98922cb2382d2ad17c11b2634f963481930e6406445dd8d0a17722fac6f90cb1105e20b85f48337198c0cd433980560ce2335c661109503862d380e08cc316843e846118d321842265c4cb104509ce36f86db058e09cc162465f8d3e2592199c6cb06650b5634d82d48cb71b4c43842d18c5a0b42325c2e10cd50816365820483371b540cd4339803a0ce2300c705110117fe34f865e8bf73c2491945e78d9e4bda2a3c899112d12ee784886c882b1be447d43b38c761712195c639043d0b06059805d09190516160845b01d2051432d42b587ae) (ReplayFast.packedGroup 6 0x21c605a801b00ae19aa437c3151d7d111e34f882d0fd2111c9b9820f0695212e09484669067132436886a51a4e2eb2411c6cd1a6d1ff62e185c500be181a0bfc05102fe22fa030c06110e91fc61f383f910c11f6e09a8aea8faf0c54acb40cf819e132a3d7d36b08bd13fe90484fe8f57159c24140c1ac3a03023a5c50728da55f229ec0b307de14f2341c0e701d2193226dd35517c111d634a860685971a0ca4941c380661eaa01fc005007e119c16540d381a655ca01fc7af09b6012423a874b0176070c15583cf024e008c01f474b88ea012405d874a88eb136c23a47af89b6012405d87db0fae1eba3edcbe10faf1b2c313910c8f5f53ec67845b3826a0c8c2d9944e8e9721c45f044db809202ec26d874b009202ec31682ab0386049c1e7802316c644323a5c62d03860f3c1ea8bab221a1b343318bcf0d7a157c2648023106a20f428f81270ea6200c4258bd089b7012405d84db017618b4ab181c307b62bb226dc62d09b6070a3a2c0bb0c5a44320e1c6990386199433189548bff044c1554591949229541e98a3c856b0ad42c845f38c5e18b458942ab8556198c33793fe80d7157c035420d8b4e08322abc59f10ed14863a283568597341447882cb2219136e1ed8bc287b3066c1ec86be884f3ebc21391468967026c04f8556872b21f426d87da827304e41ca4467a46e002a1e6c8690fe109e60b082ec81a7015413c403f8d321b0c4198834801700fc04186350092001435186bb0d72142c3f385a30a221b0c0f58835107a200c25980670a420f341b280c308ce002c731954b295213e41c285ff2236437488f80d31db112ce5a584b30bfe208c365950f1a911486033868b0d7218d435183fb09fe0274066851102c20f32233c14509f20c321e6c36510210d2e1e78da881a70ea43d788370d7a1aa43eb86291aad00fe069834b2aea1d2c033863d01861aec1b280490d7200fc18883a706a605840b5853086971a8c3a580670c7a1284aba80d301861aec1b280490d7200143fe8521007e0c441d3834b06a60f346d4403f80ce18f435187a7013203f40ba8467007e21bc444446780ce030c35c88110016077caa49295057d0d2e35180670c7a128437c80490d72001418883a7082a1fcc1c293bf05e60b1c2ce865901fa119c1a584ad1fba04e456b40d3800a034c002874b0a420124aba85f3070a4d4a2f9c0670c7a030c8fa85f30d26215c3d38e27007d2226351803f00b2181a437c8571c4d1486290862917c2220464b45398a722e7a3fecb630d7e1aa45ee886f1a51034e06986bf27362204a55474b9b520f3c00286c3106a20fc3f187b50e962c642ea89668e971ff43a587ca90231a44345888c819b0fec1f480cc88d753842354145828a008a106c313041912ce2598810910f21dc2e24881826a4c54a5286bc90df04d41554855820a0b1a0a2c0cf028920ce67b87d290471a643e986cb1a152046334910c900b1ad432d47fd8e962bb2143c1b50f7e195a13cc4ff04f2035c14347f391ce4e32250c6f909411f4692d934a8f97326c9318b528e7b1cf462488808f53081c43a80dd04911e6637295d68eeb312c2228c64840b190410247658c6a3b6a13ac39125ea09d2399cd031a6a11146a8437d86fa06ba38fc2011b9502e602b80b88c9f540c32747058c720bf432c434f90ea0d3a375c2f329fd1376068808687bb13741ee46878d362b6a322c4450f950bee263850d05f518ce5b2847316bd185e6ba88530b5117fe34c86bf0d521f5c67294f71a8917d604f80d102450f6633283d88b3b54242fa45978d36165a1e3ced70fe60f1ca9e428181ce0a042ce45df99ce32fc2228cd28baf553c76e81df06f1173e1bb83a30b3b0ddc0ed91fe8b371e0432e459194721d9451e4575aa9e13e4a12455989aa15521f5cf9b07d6445a281c5030c5a18bc5a0452d9ff64674215919a89ff58b415f44dd89ba13fc6904503969a18c467644ff87a60f5c68144dd87aa0f5c67944db8c5e21ba262c5550ab61bbca57892c89431b4432243eb884e44621ecc69b29b904de09b8f9a87a306bc76e42d1898a0b421dbc50306a50e5604f8099119e255a052c0a5219108468d68211202d0e3e20d892884cb09949e54387a78244ba17bc2f71ef90d8644488ed00690c3e20e84b084cb0cc4129826485ef434c21890ce84bb09747df42d585aa17442e9919085ab456c2e7916484bb456c215915e826f04dc88e424d85523932119c03b00720002045c08b07d5087e8088fdb0c2e405a108c42b2361056e343815a82731bac09c93d71fd9056e7f791970856463a0a7cae1088a2bc209cd3b708463f9a09bc431222d04ce8c891650ba64662095d54106a5033643a88e080d7132438283bd0ab10126066804900d62f84a7d85111825033610880cc825318647af8eaf026e04e443a40cd904601240668b7729f6303a066c8230d960014066910d009218ac59194fb161903361448823019a012403580050d8620d441d883d107e1f8c40888030f6a097409488d311aa2dcc2c3851b0b124d4c1d6849516de12dc16781cf0e6649c43fe813309b613741e783d907a2108c095890125362dec2ce82330d52175a099c4c50ae904a60028049049a208c03594fb04ba1b0c41f87b5107a200c41a87530512118c48e891f0a360ea42c38bff0b120eb416781cf0ad6))))) (q (q (q (ReplayFast.packedGroup 6 0x145c0ce428b89fa09720dccfbf020601fc405828a820f06e428d810685174154432928d10f5041e083813e837306e408394808373041c8ec91028183520c0dc40458c8e011423880c0820f14440f591028207457c8818167014e041c0f3810302ce243488181d3218e059c7df8169212a0676285813e820f4b4488141038516041c863810322b23efc0b4909509d60672145c10322b2059c053828a820f440c0e98167014e079a081c167014e040c2108431011a3efa081d0552206059c081810701b63b82083d103092e11c407a81070512229c6ee410782ce3714881410382063efc8a99055020e11c439187dd0652460c4178289051a44d41759164820f454c2618fbe8207415426e8051226a458c2d88103020e10ec8ad410382ce040a083c471008a0ec41ef81070f7513760b384dc82df1d040b74497892e12548b2886b22c1137605392ae866b243482a4103814e0232077c1b721d1029e26e852d20aa457c081915b0926029c06c80d701a23efc881880722a60cd407744c3a616151219ac463014e14b482a915f08d24574238833522b1041e9518646820713d4053d15f01b2035406b9161092a440c08187a1020e3efc82a9153014e03be290915f01de3cc42a240a7814e456c06a80d701b2457c88187a120aa118c23494ed22b9029e06a80d701b2458488187a120aa029c8ae854901aa035c06c91030f42415408391530a96035406b80d922be440c3d0905502063efc24a852101de229c19440a7a2be440c083915301aa035c06c87a120aa040c7df85210aa2029c261455181ae152e1448297051a44d472c914e8a93457c06c846308e233f48ac4547856239622a2c82b100114b607f91028a43457c8b184351f7e13760819102899b10cc8b142eb85d6453a240c4f9218d069631d86b30d421b44981859f0fe24cd2039c0670c7a11e4aff86a3033e1bd4240957327be133445f807310e619ac09f91550d0a1a4c3488661034a170417f878d248a175c28444d7952604b44eb407380ce18f49ef847906ea067c45f813f11520a242d588eb03d641d484390771ea6422c21a8072899b1bd424082c6833f1a2ca42863d0cc245542e183ed033e4a34767419f8dbe1334044829501ae067c16144cd8da25234243c07502824af40ba445f8f6a1d641d686eb038111660c981ea887f197c0e087550eae241c91187b306460a641d643fb8cda19bc94143f18d3a18821d9c27b058502063f4808087371a8c2e486db0d2d0e3e254935108b24eec0e143878a9e53f2092c6910d2604921bfc01d2bd9046608c837f085a10a47d1437fa25210d47d04301895e164a172d5f505ca2f5c6c18b1a85cb2bfc5eb8b5e85bb1dcc5b042b9a756478c137427f805a0e3c1b042338dae3b7c35f42118f1e1f8c10842218fc61e3c2d9916a84230c7c33a948e83070ecc233415f80321372021c6352962117c31a94b10086225432b40b98446088401a40438172057c02185490aa2240c72486d10c6a52c40c182230a8e0acc17f94650f4a3b349a494ed1d6a0d7402482110f020792108c20f042210fc28d844884230f3ca39823d2a51060e0af804303064cb471781ac8307010c4818e49004d0536119807a8173010c4818e49004e02e208cc3871f4d02e60af80b905660e0a05cc15f0c6a52c422d80b9044236fa05cc6352962057c13f86d100861524351839b08b6123c07480d929da3b3469380b91206392404f80350f62042c08c811b004616fc1f8878105ca0014024889d064a3e9c8979131046603e415c818300f61c4c39a814d2185060e07c82110a5a10ac16e8183090e4342172c7810d460794431835c83cb065c0ad88e082bf0bcc31a94b10fce172c23385a326a2116ca8b8e9f01b2057c1fd86011c4e55cc65b81e50d3e2f8a0f2d3370fa61eb41d68cb882bf18d43f393512962116c0748e9f0b46172c02189031c92057c90b80270359057e06c85cb07e6180471395731b7d01ae34286930a425612021c63500d6171403580430dce1bcc1bf8e7e80d718d4a58869125d21e64262404380d6194431a84a92c0a3b2c481837f013e0b9436087bf02be010c0f242e580d6194431a94b12c0a3b2c17280b92776017c426830124564cb40828e2f00be027c35184cd0a36218c0b244cd91ee027c28d886306b64ebc388892080d718d4a5893bb013e194c22d86e501d60364253806b0aaa3b2c26b86c106010dfe2a7854b0a8a133436886350ca6101c15982eb056618d41bf49038c6a1be4329935127760ef444a437f8706216c1bf48fda9da10fa371c6350dee4dba128c2cd04a2500a0c2c6e3030923ce32485f08b834e04329414787b6051a1f4c4c707d20fec2e048eb8d4623aa282c69f17bd14062828501040120e6002912089231244232883891db18e4486885501190a0614081af171923ae31d91c291cf421c7d181692181238652194671751235603180691fd1234e00d83151b190d0687c9043222e0d0488e4427884e4512005c00b117f0fd4aff48ab9ebe002a44cc5630b25127e8ad849f22c1225e95b929505850a9e17a82a690fb0fcc1f1887d10890dde92d954106ed018603085c88c0f218401a8607118a21ba446c6a30d221a2c2d08278911311e401a82230cd509e635c886104f200d243ec1610fae1f0c12448779272187a3ebc6b90fad) (q (ReplayFast.packedGroup 6 0x54618c8fe3003600bc30086d10dc2069c0f594cb10c61ae42df851b064d04ce31b93aa824b0e0431b82c3058e522c13e88a2823f03a406c80eb01be50543c641078342161c0de8e3f0ada15bc1d483ad07120a6c700410583320e149c84103846a0022077c6910b7e13b2065c6f70d5e227a062c23f1ea501fe23b84da80731a7c96c8af6806f24ac5834013818a149c04680510a321a8c21083250fae05d400480cb0072004c05d81551ab2174c08281071536040c82b8f4720ba0e4407792b1006a1c4c01b805b00fe1434000813115d5041e00980c50012146429380bb1ab2174c06580510d72096c7f48393023d041606287d7011a032c009815501721ae40fe82852422238a081c0c500a2004c05d8009064a16ac21081031f9a0e443b688150c15040e00980bb0b56108413540ef8d7207fc1db8200802700e40628009064a01442108fef01de004c831810322e100e60288175018a023406587d70d721a8c02b88750d824964430951f06a5004e07780511fde0314293808d0196002419285ab084207f49b4887d20c6462c01c8801049a4ee4389871522ee465495887bd059a08e400983df08c623f2077c0ef02c60574062805110ca032c3eb83930b6a214489040ef818a032c35c839306a5032e0628009064a014404d809d011e026404f802120c63fbc8b8919521e603c416980cb01de432c8cc81c502221272081cd611001032e21080c50a4e032c00480ef09fa01ea077c0df01ba0314293864c8197027c01091950132418c2278469232d03160468051084207ec06285cd083205c419288d50196026c04e8099013e00848318fef22e246548c790f301e257ac24c87c525ce47e442390cb068e45fc0e3894e81971a8c062859f011a07ec0b8805102ea53e44228900818b023470a91e501ba07ec43e93bb011a38548f280dd03f6497c90e86932b0a2234756816100ae016c07380d72a2a1d94378837703de06b40bb408d80a236a43f392370c6a0fcc04680c50cee21ec44381610f510316028808d0fce168c91b824b10f614641ae40a7826a0fc2046c51906aa119c0418aeb160e2b8431486cb1536111c28d89dc80a3014421e8da880a3029c0ac85272a12014404640a78076056429380510a32029c43a86c1069e4eec01981ff03fa10e432b8e9f020a11246d191f5097601241ae8070814f0144068808d8a364aba038cd592a7601c203dd1d5026500ee21e803a80e345e48bf403b8a3600ea023d53b222900ee0ac86770fae00c429380510a32243495780d91c5e18f416c845b121a01246ac8071119e2b8411a8c088023036c0ee812500690026004842100e23efc023800722ba040c21b915f22b203e4b0c871d0fbe235a004c0711f7e00248ac84cd01964584083909500e23efc01d8047002247e438c81b88013457c023800909fa431a004c10300e23efc8b18435020e425401d80f900f61c4c39a930b0042011c1dd9103014e44ac5f581cd21d24584255953d0012126a038c047011a440a023c04722b6440c003915d020e4254081915f00e2477c7df825d007603e41454071a206011c0e980a70b0a47a48af800722ba456c24c8fbf04ba440c003915d020e4254081803b01f2067403d91590e3a1f7c25c846308d21cc482a404780e20314863800722ba456c07795c9008e1cdc6e888250a66032c8b0853721d2440c0e88421102606ba0a6c4af2a7d032e88181d7014e16340f6406986e65522023c00722ba456c86380c501de572421083b5093201c40839095021a01a404b8103014e05448588beb2c360c948b090e922ae06c489a8047019611343e7870103ee38f48a740cb814e026c3cd8007019503be0839095021a001c8ae83b50932040c05387c10f8a37448fc844d02a242c45f5961b064a4584874915701361e6c065ce3d25d901c6863915b000e4574083909502063efc01d825d2b921f149b691f90e3a01c489540c5a2be118c003915d220611a423290550e62456205fc7b70895001e881800722bd0026073915f1f7e03e403180a70012455c0e5958d092e20c44a7914e80130bc43f58656800f001c8ac8103017e1c4cb0c8fbf0322002205fc00722b24a8c39a864701de456a004c335000e4564083909500120644065915b22be03d423886470926108c0db92e721d21f7405f80c481970024046c0a701190026050800722b2040c7df80f1001213d48b0801123f21c649c4916280133efc0039159020e4254081915b25de053438992a30e6a365c065849f22561202003c009000e4152145cdd500f503be27a91610023041c84a810309fa0a32004c0a72c41001e08390950206001c14584f509fa458486381cd225647e438c880b0011001e8af800700130bac7df4007820e425488180ef077a456c19480f50206041c84a804100f61c743ef84930e264a8c2058011070e431c0ec84f922c201a4048809f014e0b5425480ed000e0b24004915685ab456c2498103020e425402080f500f61c4c951840f05aa458a1c3c103222647e42498beb216243a48b08535070d0ca612e82eb8ef2440a145c4f522c20baca768421094a029c23e915f20aa03d424a8329218e09b414543298122041c84a8103014e04340e68f1d0592126c88142eb89ea0ef425291d2851b5734863408d88760644046419dac324a242484107820e) (ReplayFast.packedGroup 6 0x42cc21a8f6282ab18a411e945b027e02d431a8155063e1e4c40b861b0b2a3b2c1b290a282ab18a4339934e82a3145c0718365107104ceaa885c4824b144c01580b501c618d437c859b0b8a36a42d0805311320ffa068c3110fe500ae2bd802b01a218d437c936f120248dc05a85130a16495a068c57b0afa18d437c87bf0cb900ae05a93e90c6a1a8c37c809d003202640688513011200ac033890f090e162c37a402b816a145400c802b044a119c4e541238c52179a05ac0e30bc2159431a86a30df2048c91b80b509421bd4165868d0d161a3c0cf839b0692062205ac0e30bc2048c91b86f90aca019c0c48635024a05c425380b5003e02c48e5412581c61be42f086350162114a091c0e30bc2159431a86f9026604942298007124a048c1c141258c6a1be4092413381c6178431a86a30df212842298125a51a1972071c0e30c6a1a8c37c858f0cba4d8c092922b056623ec37a9291120601d2092c6f90c6a4d8c32e858f01c648ac091c2b3033e17e2071c5170df2038c31a865281c7038c91b86831dc1038e37c86350caa48dc31a859d0d06079a058c55d0aee164a01cc2571fc90036107803e800f02c407186e7001a001c00e8311171a04942b080390c6e120a057c6b92abd001e07186f701621be401c8561027a1b9c31b800d015e001c0d4848b03da21c402b81ac800f158407186f900720034057801f003a1bdc02480b10dce1154013856b0dfa2e343498007044e048c46d81a6815f02bca4541239052078c42140078c6e240400385c8801b00e40718155001900e62b080e30df204f401c83f707ca02c437384c9038e213c3708155055e048a01cc0e3079e02c437b86e7007210240e28611033a007400f83ef00b204cc01382430dfa2e341bd831112520e14024841702a106760ce81cb0d22169c0aa81238162158431b81230aa654240dc41cb838a067401984030072102405886370ac2072c47c8155275622f409141cb82aa0c5c05880e30dce18dc2b093ab0246040406b80d90cae173c0da820325b5067605880e30dce071c0e280390812158437c813d0dee00d4434822907c20f040e58311125206720e5c56101c61b9c05886e10c6e048c12180d70eba173a0e3c02f0e9d071605880e30df2158409e86e707da0f9c1fc884f038a0ce43d1866a838b038c1fc83e701621b9c2df93670976055405886370ac20714091415581c61be437386e1016205520e2c0e30df2158409e86e110c6532201cc0e30df202c42b086e70dc218dc01c932500a612240aac0270ac204f40aa40398162038c37b88b90072007c1fc805f07de01640e281c72a7a105c084914c838f133c05880e30dce1b8431b86b52406153c9d541c586220d740e284f512510716a9e8417231d00e631b80b101c61bdc37c88b90ad6158409e86e10da207143498311062e213c42d835d04fe092c43d8038838b158407186f9027a18dc05886e71172133c37081551c5206ac1579359036a06e405a8488837318dc54c82b882ab133c2c084570dfa213ca99920282a303cc319933702aa547401b40e38ac2183407180b10da21584113840702a238b402f8225044e1a8c26786d12a45054636880e3016218dc22a83c90371001e0248e1500720d746ac8151046a001a0dcc22710b64dbc0dbc6a3298905460248bfb18462dfc593869f05ea1d7c4d7403980922c1c5438a9b0d9618ac01c407b80f60022071c0e326b248dc31b936e81c7054407141b18d62227a0a8c0b10213084c5808b61042a2f62071c6370ac2038c01384570dfa02c40d881092916138c87c83c306610426058863701c606dc01381b1021204043c641098c6e042407185610da2009c22b86fd02a235b437a41b781c6160401341b18c6e15842fa41ad8092069e1ae82e521f106761ae841700920b948a541898c6e122409181718202554a0aaccb508e632b20a8c6ed0d0247fa092c54f004d042605880e30c6e115c013946104161f3422a865d26de4b6c1058209003a1584368858110620404237828f2915038e31b93ab0162158431b9327024502c631b85610da20e0445c80e30352042437a8025024a0b1c15f80b1065e1962092c0e30c6e15841c086d102121bd420388b9024a0ac49d54125804a1a041c082bb0c6e0b0c30980b10f361962084c5610702038c0d486f9027a04cc0598109035604940a887bf08c2055433080b882ab0e0409286e101c6158437c813d026606a445c81510f7e118405981090a9a18dc36881550d6a23a2067c511019d055636885610702510437c81250dc2038c09e8133016206a445c8151105231fc0248d590f7e1184059835d0456385400481ff0a0206d403d41518ac2038c6f4412581c6158437c813d02660e040d480b104f637a40764109870238a434a864309a9038e45c83810c6e1584368854f08aa042409280e30de904961c08681004a3f8c9c691ff0fda02c409240e388aa22e404f80e30b021efa071c10908ae22e42a7809f0ac20e0431b80e3242a00d445180b32915038e1c082c701c602cc13e8034821322e41e4845708aa153c04f86d10ac20e04a208637005e006c18c86011fc647fc3f687bf01620b1ca4581550dc2069c0a888630d72058443781090b7e1c7c0c481591735054618c8fe3003600bc30081a70df207ac0a8807c82ab15843688407286d))) (q (ReplayFast.packedGroup 6 0xd5c1909294815b000c030850f0159012e001850f098e04e427686dd009602da09cc00300c2143c02b8139015b105c05641398d721a9430b91be816f00fc67540ad80ce131c36d86dd0e2e13b402980868097000c03080570d72019c26386a5237e185c276804b0dde0f1405b404b80ae46fc00180610d72019c26386a509da022c3778087003e02da001c6390006018402a805d0a16143c274848d04a5000e0018067058a021c275804b015a04e427486b9098e015c35291bf00c2493c2d485e50bba091401a850b0a1e0d940f5802f097a0bfc0f1957f0df6448404581250afe02ec88d84830bbd04e602b804b237e000c28783652b6904667ed8fc9043e09d2088d1a5235e10c480a40ad80ae012c8df800300ce1a9427486f5015a034e36295b4815b019c0258057237e169401980c28097000c033808709d6142c192872f0eb61cb40258065015a0ebc99789ab0e52211c08887370dfe07d40fb873926c21cea056c1750da21b6426380ad01a647bc03a833b029a1d9c32c40d382ea1b4435c84c70a121ddc903807525aa0cec3b38748815b1cb40ba86d10d720c942e680ad0a12481c03a833b24a61ce43b3872903ea1d241668986815b1b4434586b909ea47bc03a833b286217c2001c00300ba034a037c175263201d2001c50b02c6019c030850f00de000c491801d00aa013c5be9573058e4e447858385067a2d8c056803f0c9e246c09b8c80815b159c160406f8abe13e4186889080c31444037801300ae04648df85a10b46131c0db863d0a1e1ae403386a505da550c0b0813b0ac6159c2af823b027209e406680b9018606e4030805503c901860338057023246fc2d184c7036e550c28785a10d4a1ae417681610276158c2b3813904f206e405c80cd02c618f445584fd00c202b40f483eb11c104e631e801902be0b143a685bf027104ee35286b900ae131c08c81b705da05848df863d00ce04ec27680ef058a033209dc1190d4a1ae402b84c7036e0bb40b091bf0b46550c09d805b02e10466288850d0d16518c28792612a25034e0c5813a816f16a438f801d09fd015e34980b72bbe143c2868057016e0c5418983110295015e28880b705060c5418881450366034c189822b00ae208414540d3862202dc1898067098e0464276863901a504662888311016e051401f811905060c4c03386ef2ae64e141b2813682970a6c288813b27b102de0a88313062a052c04c80350d1e03340e183e50622019c42b80b6831f33846a094f71a05052e18981510622019c27587a702963ae426588b710c1052e03381510a22143c189831510d20c4434986b9031e1e9c159822b062a0c443478067019a036c1b2889702950ace189929282a30c4c188806700be054214dc067098e18fc05981a300b655ca141c50b0a2207aa129c1eb06ca0d048904087a70a215404341e5807e07ac1b28009222e43e47cd911b2086094c2368ae08233334c5228ba905063102017c50d0a1e006c017851124c2142c0f594370d4a04ac1b2829b222e0fac89088b321f100be0b083150062006c014802f00ce1a940c5811910de181c288850f06ca04ac3e18eb306e6141a08cc02f2bc618fc20940898af612ac25780d90566006c0bc81e50a3a022428881190397072c5d541e5831621bc15988c50d720794350850f2a2e234a0f2c18b00360acc043816106ca079405d9120856714340c585190a26146c1b281eb224202ec11ec23d20f90abe0c58031003600a401786a30b7e181a095c161062a00bc35c812b115d00de01b8ac68317062c1d2429b89a60c543eb81750bc9062e1e18315005e00a401884d30036146c228818b0d4605d40db8278851b1a8c3f884f285170d940bb428590e6422a0a5c021013e027404d814b0ede46520ffc1ff03fa0df490a427fa67a31aa13ec1eb04d7046456b425584d609541298fda84d745441308fba81e303c407c80f51e8503c67d180f12095098e36b86870f2e296a12ec6610385095e05d86bc849b02ec361417d826a020610c832302fa02043ca42438da24ae49654239825e135a119c263254d049609288fe808b108c02242138d0a084a101c6a5040508a608b942a802f186400b422585e21c12109c67d1021082e25983cc84130cdc3e842038da20f1a0fdc6d30b3e1a8c31e8479026620141b0831104fd079e34c823283bb00ac670419f8db2067a0e9c20f08bd0746372865c839733aca7d8ccc838f0aa432e41c59102346a0dcc23f11d906b628c85e9002506a636594e8834f0bd4a8289ae833b20dc361418987020bf41d9417180ba36a20b4c2f702d242dc21890ac82ab1984444415180b21e9a00bc567002d04ae1b2812a829f197c0e04125800e2292071c5650c1102c626483be805700ac07186f9016102d6aa4861e805714540928513016a18d437c815102aa177c01589010b86022c2d085c0805702d40a886f901c600ac0aa85170b26158c11e86f30a2618d409283cf242e46ec0ce8171176633e4679836912b224ec3ba820f06060a0491b80c30312053a0cec23d0c6a2f8469d8d2b06d2256449d8c73041e0c0c140923701862c1c0c4c36510f505c674984450c523b146894155816a1be431a86530312145c071802b02a2164c2b1823d027e19042898e93024a05c465f8ba902aa339a0c4c6352a96257c1c74171a16a) (q (ReplayFast.packedGroup 6 0x192044c04300a6001404880891d850246021805300920114466808f00a6001436188350fde1e7c04980971c7e267c00380aa811f000c4c64043938a014c00280430113067440d404380a6012405f89bd011226d402980490d6e001404b8091012a1a8c2cf923711be010c3698311011e1ebc8b9854720c9010e0298005012e0254952917321d6530c021408f8da218d42cf8133120248dc351805300921adc002808f012e025418888530a8623fc0fe91728113014c02480bf137a024c04b809501121994338867304ae20d43c7879f0fde26d491b820f0a820db418e88ef000e2362044c053009202fc4de8097012a188c32089b50c6e014c024808f0b3e48dc48080890266038414640bf80a61aa412b88350ea6393a05bc20f109502b6116812481572f84a1f893680cb4f847688ec280a7014c0328867015604b446e40ab80a602ac4a2889300ca219c4e48093012206fc3aa87430a4a1c944a140ab80a627240558519128502ae029809301220194433812f037e1d543a187251125019602980650a2202fa032c05311ba019448880b7117602ac3aa406593920d6477789c880a702dc02988b100a602dc72787550eae488c3a187b300ca21741d6870d1109019605b805313921bdc03284431169019605b80531c9e1d5491189c92b7e14a44614053812602440de875524460194029888f1392222cadf92ad113614a442c4065812602440de87570f66498a029c065041e272405b80950dee014c777802b0c6a48dc3f38da906b207ac2d183c31afe51841ba82551116277c096907880a70194029821b042a2282032c0650122025444582f50159014e5f0888b11ea0bd40294065816e024c04880d3044e0364032812d018103664e480b7012e0244294835928a214bc745914920a23b5c3819325084e256c1b58ce081a7034c4e482f308fd034e0488095015b0a7c0568782817f024c04888dd1cde251205bc0b70126025c04889a701a6265c71f87f50eb202fa069c50f139102de48489c90dee02dc49e838113921a8472780d3103e1d544cb8e7724461f9409a8561289e25fc1e9851912dd034e40f9604817f39bc48440b79c9e1d44982943f121102b63ab8e4e8157488c59c8892811323144d5406590fe21e404880951d861dfc3b040538c56024404a82171d861dfc151404b8b56089a022c049017618bc0728045042e02ec107803f221a1b343678a95000e2a32022c049017618bc1ec404184fe2f42011c28300060d74011804b0a1a000c030850d20860a2488e804122321f2488b85110685010688e8041222e10bc890404187761df2011c04b00060a24285851103d60d8c83e90430082019488c8023223612641da80450a66447407a8469017e02aa022c0030a1614441b181eb20fa012c82180652232008c88d83b509320104731828909b2011488e80f508d202ac39192e70cf6104421480490c9e165c3994045808a410a011c0030a1a142c011851103d60d8c02580652232410c26c895f222e0116022911c80471104285851106c607ac2af857500460bec1e78d7510d2228c029803f275e23845368a69149a18b412040658a1614440f58003051213f427a94ed00af446c85f911f039a41f40868065208601040bb911d01ea139423482c901561c8c967815300ae12fc88a4057871a323a025c0fd0a1a000c025829300ae13ac09b8061809233aa02bc00306dd012e001836f0a161434001851101fa07ac025813700922382025c1eb01fa0264af18d7500b2389c01a80d5077605949d793f11489011e1ce80468067000c024402f915a040c493401186ba35644678ae102063022001c50d0a221a9426386b900ae018400180110a1e00bc20b823f0e2d00be0e1871e8023093c00886a50d72000c263820100c2347411540118a22000c03086b9098e1a2c36e8011005e23cc044960709d900be0018511098e1b74030823f02ea00bcb03833b2c0213b2017c0030a22131c36e801100ae01840178031047e00cc368868b0db61b4c35c80670be21304afd8e1d0586142c27687030ef601bc333402f898e012c044850b005d0226368868b0d720364866817511e60cec19f82a480971b7434586b9098e142c276802f2c0e23ca017c6d10d72551c8f0942f248a199c11f806e80231b442888003083610749039547047e05d419d814080071444286863900c2143c0018b7d0a1600449ec802303d600fc3278e93031e0d9488b91210b6243e2008c4e700ce0b14025805700c2143c35c84c70d4a0044163938500b2022436c802f10910226a8986f48023019c16280610d4a02b49c2870300221bd40ba8767067601d2008c04b055a0834030870300b204049c280570006142c28786b9098e1a9436c91bf1e1e21240b080d3011202dc00884f50df617aa05bc0570db246fc2ee80b68113022418740d38bb2176c09c40ad898e000c033804b00ae018428786b90d4a243c16f80ad237e3c3c37a941b024a56bc05b85e506ca35fc17f815b148a034c759816309f212c43fc40d3868e21449d740b78bd613f406940ad921e0b7c36986d104e61d2c6ba92070911021e35c816110de01a41ab404b8006142c030850f00ae1ae403384c70d4a012c31f81a30996021c05691bf0e7e16a49048207057e02dc09cc36510f609f205bc6b90406107c27e80eb01d2) (ReplayFast.packedGroup 6 0x3401380110d4611e41c0801900621a4c2cf837680630e0423c863d0b8a07ec92d824918fe385200cc09d003200b406e814902b5009e015882703ae00ac013826f03d9009e0eb802b0afe1efc0f6865703f65422008c00d0022147431e84f50a360654047924d0092356403d822f0d06542425780ed009a0622008c51d001a11e431e801109ee13d427c84ef0a3614440478027031a0d741d38311019247d401885cb08ba0bfc3df857f006e015c0aa81af1c4e099202bc31123ea021c90b890f014201a201bc005022233aa018c6a308f218f418886d3074e1ff4006814d070a16fc045865705e633ac00293bf1905009e1c0887b10ca065c111822928ca2072008c51d001a1b4c31e84f709f2144400880d9031a155c0248b0a8023003427c81970022027428e86d308f218f4351835d06221ff404385a102aa02e42338b0a8023147431e835d06222c2c126883f24862b22006c3810da611e431e86a30512009c0088325074e0c4400186b90ffa1a442d0859f06ee00c411185bf017209e4085924502c20d5c1c2839700ae059c28e851b032606340a0945b2a7217049c0841f010e4d342478185001a2b5c02e8005023e00da02ec119225e025417b400d801a443c87f825b1f2d003688280f100ba003485e90c304b63db2006c1cd0019017616982d72211015e09586c50a321702018c47907021a8c31e801106221b4c1d387fd0b3e0ddc2d086910056009c04685cb00620bfc0868057003601641fc805d08ce024475b94e303de0724086826a8123023401585c1083e1b9437b80e90aa607b40d782651615015e31e8011011a0e041d386a308f20c4436987fd0b96167c1bb85a10d221ae4001802710ea09e4ac39245028a1704068818b0dca1bdc362838510de12240cc80a100d2001409440318c7a172c2cf85a1058e54e402c924510e900461c0847900223ca41258f0903f500460248027070211e431e8289002248dc04691550b960b1434886930d0a168404882ff05fa04342e782ad0062006c02b85090bae14740c0887b1615015e2e0841f0dca03a46f483d08063168434286930d2200ac43a80310a12170420f86e50dee03a4244835d1dba4d2408a805681230e0415f82c72a7209ec02c85090063503c2fd4011809218f4048827103f6004406b80eb031200c42d0825d1c4e577a018c27104460e0442781b50cad0046024809104e207ec10780270c7a040c0e382b10dca1bdc01881370b7e12340084137809235641ae8009026e4cdcaef814b09f601444328aa9023e08720a5c35d00923564a9c807b16165424136886480630d740248d59044600ac31e80310b42562412e84d102d6577c6bc855300f650ac0a886832a1207b40bb410384e2088c1c084790c7a1a8c2e7815b0d2a1a2434983192b120974aef816b1af20744284814b281e52a41bd409184460e0436984790c7a1a8c17e82a90b9e1a5434486932bbe057c0ad83e307760434284940f06f60244aa7851d02f6356458593f1020630020adc5cf0d261a240ad865a82bf0e043fd81fb02b705cc25d415385fe542449982c282a300c4a8c81ae829754041054145835619fa0a0c19502fd04e636586291181048e6ac820f1c2a0d74004813702722fbc6048123184504ee68686291ab502d692e80b4827308d41828ac72af22aea09bcb7f046a2a6a03ec0070f8e009a034c385070201f40cc806908c20bcc09486c3106a1d4c9df8539037d04a60de87550eae1f943d983a9193615c49478ca0823f2b843148b06820f093441f87b5107a200c41a87ef0fc61e3c3a980fd001653cc08f8bd1173e2e3c48281072341047e3fb88c681c302ec070411b8dee047c37140fb8dee06c2069c0fb092a034a088c0050bfa3562087d32d0cb900460248010821b1e0414a85ca8203220462240fd849a20d407cc69916c61f4a07ac04516b5039631d956e81c3079c331866f0f110366351846a801b003478e40d3801a4cfa00ac00d002903060069270817f4ebc0cb8a768157000c2984097a912092204ac00d086a10c407c811122ce469c0b490ad039a0b6c08740858b9a102419286d30f0e090caa380850e720cf43a4872d059a0254394898725aa07cc0fc95770e750256369891525a9005e26781b68017005c69f800b0a32335200bcbcf002e53ec68a401786be002e57980951a7e181436188351012002c69b8bcf04324f8469e400b95e6025469f86050d8620d43c7800b002e083c76a8bce802f002c57980951a7e181436188350f1e119c5e78881255a34540948a6680172bcc04a8d3f0c0a025c5e780171102002c68a4017812a34fc107801714ce2f3c04b8d390d5204b4a6b401795e6025469f86050d862f3c10780971a721aa441e88031946535c055812705ea2d540158d3329f6543c68a801719f502ae57980951a7e1814361883b0ee2099c1188c19106a1e3c3fb8c6706221aa41d540979832167c57980951a7e181436188350f1e060c1078bcf0fee319c04b8bd51a29025e57980951a7e18144408bce812b14742878d1514ce2bcc5e7813101261d04392409382620842048c1d90236028a047c6b5273902263ed8a9a80db00ac32740658bee3bf2029c365027e07ac11e4043976602a458d400d80860224006897b00a601240028045119a01b4047400d8112010c0298005001a)))) (q (q (ReplayFast.packedGroup 6 0x3e4368808e810f012412688350f1e202405d803f041e066c043862d0b6e16f433983db063a0294a828b14810f012405d803f041e066c12688350f1e202402580870b6e19cc18e95051625021e3178b430be5012e0258049049a20fc3da883d100620d405d8325008a1a640d48367166a232c5ab83a9075a1e742c482cf039e0e7c069404b8a16021c00586cd0092093441a87e3009616ac34c809b0fa6140c29d83948137021c00584630d9a0124126883500965414024824d107e1ed441a878f0ea6061c2dc8c9b162a0c8c10c809b0751021e02483110096021cab885950332142c0038049049a20d43a98809017616ac01f820f0b6e140c1ca812f037502961ea851f008d026e15e83ac80971444025803f0092026c12688350fc6011458e82f916a5028e14e81c0813f04b40a7409daa1e011a04dc007001502668c491850a6e43ba04bc2391191009601284a0812b00941734091804a1052047c025046d0236012888281170094a7c4087804a1d72042c025240501ee01288fa80eb00941004073804a1a4423a40718ac2002a037c3d7008d01ae48d8105267501a600680ad0c6a0fd43d54065800a56847af406180924864126405d804a038a02bc63506aa2f4c1f686610e4e06143b1404d864a0122012c6e9009a0094350835d0d46089c0848e88809b19e434086a1009a0b8c170955e809b009491586a3044e04247294047809a143c023404d809a015c670805d008e19a45d58ccd28a233a452286270819017602380cb009b3394023804d17561a7c67486690c4e1ee4406806515ad015e0078046809b003c670404799d6013402381dc809b33ac02686990cd2018412688350fa633a43158b3e809b013467080090396014628880aa809b33ac023c6990cd201241268835106e1c1c3a3862717c208840018cc8807704d42d982aa8073012401bc24d0f1620d2018cd1b2b5631aa017c24d106a1a643e986d50d9603845f040298d9e19bc365941705de0c7a00ad3ad0029007e0c893c4802704b45e8400f8026003c37b8635003e036c06a8028803f00bc00980fb001e18d41a8802b0d46007c0038561027a06943ae85a3006100be07d86f70a32003c31a8351021e11fc00f8dbf0da202c448986e280531974996878c803f004c37b802b0c6a1c82009c00f08fe1bdc31a8dbf2ac203ec22186b31dde0d4428c88a90026007c9b786a30b3e17b404286ac803f1a8c19f864b0a7e0cec2ee95470ff9004e00f92592b121984ac3400f8a1e003c34286f70d8e11e431e802b08b2004c28c80110a3a04fc1ad80730052088c40c828510e9004e015800f0d16143c00985690c7a019c76640138c7a1bdc007868b0d46003432e86850d8e0bf42cf86910022004c3d294c300d61012016c4b30ab1003e07d802b1dde0d640f5850f0c7a171409f95df026611e4157800f10320a140aa400f8c7a1714aef86f7001e04cc35185190d620efc76592171af24b7c1ad80110a12538c03780a28053167c2d086f70a32170492240278d76005e00b800d00121a640018018802f00240018be3001a005a00cd56d049a119c41a820f0f1e1f4c00c8d9b17c1006600287f706460bbc3148100802f55b463b813b0b8e34ba009c4c52962156a004c00d08f2004c1ce835d049600240248d59005e54ec038917f005217448c084ad0f7e45d412c8b0a80270d740248011001a11e431e86a30b3e240491b86b52b22031c099820f073a54ec00c960122fa45fca73802101720d842698121022e0c0c8e9855b21da427c288917b0a6e15c491c8bcc8023003423c863d0d46004400980db01ce03a40f081e30b0252cc03a8017004e0124a9d835d048e00248bf80290b3e04cc1b040298d0635642e89180804f1a8c3fe80af0b3e092200bc6f70d624b7c2778405036e1c22009c0110056004c2cf95910b061b4400b40138022003423c863d0062004c8aa85a100ce003423c863d004e01241ce808d01860d74a9e8070804f18f4006806708f2004c00880c3004d004e0338011001a11e431e82230062004c014802d0132272c04b8897015e0122009c00d002218f423c801300631bdc35886c706ea13e42028357252a053432a401388f218f4009864b0945004e0098011001a009e0579295029a195a009c00d08f201241ce824b06ba004ca9d800900e219840aa84ab083e00ec58587bf0071004603380108027012409140118c7a1a4c09995df0d2a003423c802b0022026c014802d013e036c06f831b0b06000c71481ad07fd004631e86930b8a083c09995df001a00ac008851d00260d741c980030fe20cdc6bc87d9011e054c30f80310f7e0d1401340318afe009e08387d48027004428e863d0d2604ccaef85c50d1e003423c802b00260c6c0aa80cd028605743ec8027069a078c94a80b4804f05640cb81790e3621da009c31500920e7427a8929049601c2008c00d00220d9400c816b0026014408b811d00920e74a9d80a514ed00661b2800d005607ac0558049008d004631e869302661a2434786f719661b1c1ad8861066e1fec08d81d0801b11e401586a307020064008800d0d121a4c18883192bbe0d6c0b583e91dd214c2006c47907021a8c006801903f63f8c01384af2a2e003425784ab08f20e04351801903f60ddc008836500f6356402486b91e49009e1c082868023) (q (ReplayFast.packedGroup 6 0x17c242407b804e003400286270702516c003800b0d9a01cc1c2846105e64734025407380e618e41c080a1055a00941b8807d09121b94013800d000a09a4102865280e7003405a80a105e6009c1c280698d962df401680050e0e47343f28069028e008c64d406d9236326a016c91b00e5009630786390702009400586d306561be402e802b00f600b4074839903be076c0f1835d00da01fc04c832d11ee0f2c05f407f8a2602c2036c6390702009437c805d0f2100b617f86f9044a0e8c1d380ed0c720e04012800b0d9a1be402e802b000a1b4c195802700da166403f802d016e239203fc02b0df2194c3248513082d00b601386cd005901ee0ea80c7019201ec9bd402d80fe0864016801901120b4203fc06d00fd032606381d52529031e0ea80c70e16195a063c60f03aa18e41c081ed01fe0b0c050c269004e003400285990c4e2df467a833280f71be42c7807a8077006c01d8022803700ec1c082bb004e00143138b7d0d961b5c3dc880d102e006c06380cf0249006e3ac80a100364f6409381c0803702cc2868047070218e41e783e51c8611cc427820f0c0603247239243003503262cc86270cae187423040c78ace18e4244403b80760022002c0051aa9030e002827680a70014029406d800a01b2021c005008502fe00280be8113001404440c1800a29da05dc00505c902e60029530816f0014b1240b5800a193a058c00507b902be00280f2815b001420040ab800a03da052c005266d027e0028c3281370014679408b800a2d22043c005176501ce0028c8c80d300145ce4065800a2f02030c0051615015e0028b5080a300145ac404d800a2da2025c005197101260028d0c808b001463b4041800a309a01fc0051a5d00e60028c4a806f00145974033800a3162018c00517c500be0028aba805b00145704029800a2c6a013c0051ab5006e0028ac680332bac002c033005200bc01f8019000a010435d8049007611e40088635049a20fc3da88350ea6242c5cf815500360eb41798d6d1d9e195c37295fb057e0b0c10780a1020e06f40cc802c800b00a4019802f007e006402480310d76001401d803f004e00a40178019006200140cf84790092093441f87b50d7653ec64d8931075205541c2801b062a01cc03386b901160584aaf8913006e084a013c029006200bc01f8019000a11e431a8049049a20fc3da88350f1e1fdc99e820f246e1f9c34986852b56326c1d48385022626641d6815505e6055c6b680c306ad0016024824d106a1e3c02b8027000a549c41a878f2b562d4a002c00511022cac3158c56804f011c024824d107a1c3c41a878f1d7200e409387250a22289a00cc049049a20d43c78699004e1cf44b38039003100fe0178029001a00fc02294fb12cd01160068049049a20d43f1800700164a3c09a8041a79e2f8201fc029001a0124126883f0f6a00c401f80690f9500fe024831100520034369802f049a20d43c7846712ce2c641078323024e46fc71786850b4603bc41986f3050100be0248029007e119c107802e807f012412688350d3203f43e980072ad900ee2868050806700ac014c0330092093441b802911e21a6416e87068067001401480331a4600a44408bd8806300c4002869907422c24544862b0ebe1afc41a86ab049a2aaa018c031001a00a4580403180522a740188841006200a454e8ab7009a2a9412688350f1e4cf4096851113b500c654e803b007e012412688350f1e01041078323024e00c401c883d1006011c75c950f155d01060188a9d007e00ec024824d106a1e3c01c85850d761a6442580ab15721d7c53e40398fee083c01c403f953a53ec576403b953a143401f80050d8620d43c7803b0fed00fe54e94fb156100ee107835508cd00c601f803b0092093441a878f006201145e8804118d604b43fb80b713bd0116015803a806300fc01d8049049a20d43c7802b00622f4201fc03b009202ec0158bd1038a00ec015804917a2093441a878f008a00fc1078323025a14444ef404580d200ee0148af5152e012412688350f1e00ec55b95ab267a2b9c096852313b500ee0148af5158600ec2b28a970092093441a8753017602440038a831046027c4ed852311022b9a01dc029152e0124126883515ba1b2457e403980ca119a014c04900c2012401d80bb049a20d44048039041e4f840148cf10176066c3a2403b849a20d401c820f017620249f08be10176093441a820f0336088201cc029007d00de1048c5a80531a6402480bb049a20d43f18045008e00a4025800700164ecc01b86271a5900de98494ab0fa500a601c80370092093441a878f0076000c01482211a590186001803a809700cc01d40458a36143401b8049049a20d440480bb00761aec02585650a7a02441b28061265624941e7920b008a05d404740618f1e28042f7933d04322ae2025c50d0d7600dc02480bb06ca17fc0f5813f0c4e280483e4037809200dc5f0404583e20adc492403b808a2c74024824d106a1e3c02587f7010e00ec286804714fe012412688350f1e1fdc10c883f0f6a20f440180450752161c46883ad00c20e2c1c48495096e0302025c04500962cc201dc049049a20d43f1878f008a02ec0258b53013600ec587409b80920114126883516a61e3cad58b1c810f03d404386270c5e2d9a043c08700960e0c024824d106a) (ReplayFast.packedGroup 6 0x4e4645402780ee002200ec003003a0064013800f14f1009e0018027003a0064549800d002e2a5c03780210c72025c3c2401d802e2f64006800301622f8400e8472804f005c0018b9917c22a3c00680b1193601bc995880f0fd2000c64d95db0051008e1fd88c0803f0224845401d80de006a009c02f003d004600f801108b100165028005002629ba007c011001e00cc09f802703d6005c00e8ded0512089c83a9263034e08543d680230ea6028a00ec01d1bda0eb421f87ad2a0a2a5a00ec289044e009c6f6907505320a5c4fb400f8066326c007801c802700ac009401d940a277c006821506461e543f48037002e28ba007c01103d604fc019800f001a326c8458009016a0072007c011151e07ac845800d001d00ce0198a010c561b2c04b80270c2900de03785d480530064502401f8052008400f40338d4e2d7464d40278d3a006a00ec019004e0072002c52b000900c6a208004805f0d64002402d8d660012014c6b10009008637b8004803f1b1c00240078b5e001a00ec0050a32000685b8029003a000484d801f215602241508f64803f001400e80012136005c14a8f65003e017c84882610a2a147427e89df03d6239a00fc0031351007601490af003a0264b1890aa800342840009091003e42ac02f83bb0042381c0148d5f0bb213c40468404803f00a40448f65032a08fa000c001215602247b2801f210d000612f90a1041e357c01785e300b2425c00082cd240200b2017c3bb1abe000c147402d800a00a412883250ed500ae002852b0161003e00280b1001e2e62014c0050a3a001488e851503d5009e001813e804b00440f5401b8036005c691401b800a006c28a8d1a803700142c2801b0dee14645e18aed088608640f5813f0226297483a80770189006e2c2801903d604fc1ad811320f9006628e8004802f003c002401380de0202008c5150009003628c8004801304c4049816e800f16b4a3b40058006012c00c8007015a516c0188639000a1c1c36b9223001200cc191806703a500260028031002652d2002c009000a18c40264005800a0122004c017000b00240028627004d00260158053005e003401f8045006204d40188307005e0044004802b0c4a0da45dd807100f60f3ca7789012b31001e00380250076006a012c07d0121006e00d800d000a009c31380a5006e00c200dc04b001a00140138627014a1a6c0164007801a00140138627014a1a6c01c8199000e004c99d40078da60e04003808f0035001e00380290622184c13480390332003400280270c4e029434d83810da6010436b875900620094195803a804b00940dd40418c4e1912014c00d000a009c05280310006004c31380288073000c0068005004e189c003803107020de4181869b014a1b5c3cb8013063d00de0098028805b004c0354029a496010200cc031005200b40528019005f009c315804c80331a7c001882d1d2e14143f48675041e00641a584de805b02ec05280af0a0900a60018012804b04d404d401380ae00fa001c50f0a1a004c030850f0a22142c001886c803b3d9485b80b3215d004e00e850f00250076286850f00061444275802b06c607ac88b912101420d8c0f5911c80070074007801d0006142c28880c10052013c02a81eb005a00940348365017201dc7cd402d803a000c014805b010500960f5802480530074009c5110a16143475c81eb002600961b2911c8007144406080c90a22000c28581eb02d9004e0f580c102da032c03680128007007435c8003098e51a408b818b004a167c717839a804b51a4288812a803b143c032856700fe158c37986dd0d72000c2638025062601d428880ab0d9a2df44168757003a02f41bf802903d606640d08331010a00da012c0650ace000c0558b7d004a083ca2f922f0a1a1444060800300fe1b342b38563105a031c40180cb013a004a012c0650ace000c0558b7d00fe1b340128199105a1d5c2888029818206f40dd812d008500960328567000602ac5be800500520ba497e850d000601fc36685670ac620b4401802500a20274045402580fe1b3438392230a2203042b38563005e00b4012402f810e032ca054025804a43ea014c003017600a2016c6cd043602a45e8802508f61434036402980ca159c00180ab000a01fc36686f3005a00a40458025017d00b60558b7d0d9a030c017831106f247fc1c2826900f200b2017c6cd007200bc153809e818702ac0d090390bce010a032c50f00c900de061803680cb00c45be80cd000a131c317821b0b760192066c003009900962868024806704d40194065814a1c1a01ac0350b21015e09a80308033019402b82150031032e0968086819304b401840c78002141402140bf8d36098a030c00501620182029c51b00a5011e2158046816f10c402340b5886a011a059c42d008d01de03b80468163180c02340a1885e011a04cc425008d02262198046801715e4005407f8abe002a03ec55d001501ee267800a80e71b440054009801e0022034c56701c900d62d582b4802f005c05a402587aa011a011ca97162e18545cc4007800e009400d8007001a008a003c3810c7201cc01a82bf05e6001c1c28027001a02d40344035800e0e141078027001a02d4365803480db12d40234035800a516c016876900d9001e03d8381001a0aec0039437038607fc09280350166))) (q (ReplayFast.packedGroup 3 0x4fc003801b003a04d4005863703d6422cae985d514de022400440238006001c00d801d026a008c60f823300e601c4018806705b9001e001801b002200740378029005604d400380a6805711cc00e813512760c140158013154d00ae001813f2115002e001801d1936002c015800d005301bc014402b801600740018c9b158a189c09a8022805302c40be400b80160064517400b8006008400e8c9b026200444a58029005600bc02e8565124a0a442f08c2f06021efc1b4800a805f000c6528c9b003a04c40b3801101261ffc006813f0b12002405a908a8057000c64d801d026215cc0114029800632ac64d801d0262) (q (ReplayFast.packedGroup 2 0x140018019027e27f400083fd00224202002c003003a00d40048011003d0006001801d000e006c31b8135004600b4009813f001e002c2b2885f00021cac0108063016e011c49d84e112b219cc33a830306120c2c3f0803d012a11041dc8015004e0012010c01d026a002400289de8017000c01080230026) (ReplayFast.packedGroup 1 0x680170032000c002800107fa007409f801b00de000c00d8135004a4202002c003003204fc4fe80010036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40833 : (runProg 6 (evenMask 217) (s40833,get4 s40833 0) p40833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h46 h63 h64 h78 h84 h90 h96 h104 h107 h108 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s40833 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R Z6858 u104 104),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),(R (R Z4795 u90 90) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1761,(R (R Z5453 u63 63) u127 127),Z1761,Z1761⟩,⟨Z2681,Z6144,Z2681,Z2681⟩⟩,⟨⟨Z166,(R Z4036 u117 117),(R Z7074 u16 16),Z166⟩,⟨(R Z1072 u117 117),(R Z5062 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1968,(R Z5596 u96 96),Z1968,Z1968⟩,⟨(R u121 Z2953 121),(R Z6348 u16 16),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4306 u90 90),(R Z7412 u16 16),(R u71 Z363 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R (R Z5182 u63 63) u84 84) u127 127),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u107 Z2226 107),(R Z5739 u117 117),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3321,(R Z6584 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u108 Z582 108),(R (R Z4552 u63 63) u127 127),(R Z7740 u28 28),(R u108 Z582 108)⟩,⟨(R u126 Z1535 126),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 Z2440 107),Z5982,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3531,Z6765,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3817,Z6888,(R u65 Z24 65)⟩,⟨Z897,Z4818,Z897,Z897⟩,⟨Z1818,(R (R Z5502 u63 63) u127 127),Z1818,Z1818⟩,⟨Z2744,Z6208,Z2744,Z2744⟩⟩,⟨⟨Z247,(R Z4167 u84 84),(R Z7130 u28 28),Z247⟩,⟨(R Z1098 u30 30),(R Z5091 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1996 7),(R Z5630 u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6394 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4340,(R (R (R Z7451 u16 16) u28 28) u116 116),(R u65 Z430 65)⟩,⟨(R Z1312 u28 28),Z5211,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u108 Z2280 108),Z5777,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3373,(R Z6646 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u14 Z609 14),(R Z4636 u117 117),(R Z7801 u116 116),(R u14 Z609 14)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5353 u90 90),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u121 Z2541 121),Z6018,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3593,(R Z6786 u16 16),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R Z6935 u16 16),(R u1 Z40 1)⟩,⟨Z943,(R Z4845 u117 117),Z943,Z943⟩,⟨Z1871,Z5530,Z1871,Z1871⟩,⟨Z2825,Z6262,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z304 7),Z4214,(R (R Z7197 u16 16) u104 104),(R u7 Z304 7)⟩,⟨Z1125,(R (R Z5119 u84 84) u96 96),Z1125,Z1125⟩,⟨(R Z2056 u56 56),(R (R Z5662 u63 63) u127 127),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6454 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4422 u96 96),Z7516,(R Z490 u90 90)⟩,⟨Z1376,Z5258,Z1376,Z1376⟩,⟨(R Z2320 u46 46),Z5841,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3433,Z6715,Z3433,Z3433⟩⟩,⟨⟨(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46),(R Z4714 u117 117),(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1695 65),(R Z5380 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2605,Z6050,Z2605,Z2605⟩,⟨Z3644,Z6809,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z87,(R Z3986 u90 90),(R (R Z6996 u28 28) u104 104),Z87⟩,⟨Z986,Z4878,Z986,Z986⟩,⟨(R Z1923 u117 117),Z5561,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2936 57),(R (R Z6310 u16 16) u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4266 u90 90),(R Z7300 u16 16),(R u71 Z327 71)⟩,⟨(R u71 Z1161 71),(R Z5146 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z5697 u63 63) u127 127),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u126 Z3200 126),Z6524,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4494,(R Z7594 u28 28),(R u107 Z535 107)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5302 u63 63) u127 127),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u126 Z2382 126),Z5942,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3495,Z6741,Z3495,Z3495⟩⟩,⟨⟨(R u71 Z749 71),(R Z4768 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1739,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1739,Z1739⟩,⟨Z2657,(R Z6096 u116 116),Z2657,Z2657⟩,⟨Z3707,Z6832,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3776,Z6866,(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R Z4800 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,Z5462,Z1765,Z1765⟩,⟨(R Z2689 u56 56),Z6172,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4126 u84 84) u90 90),(R Z7079 u16 16),(R Z190 u84 84)⟩,⟨Z1076,(R (R (R Z5072 u63 63) u84 84) u127 127),Z1076,Z1076⟩,⟨(R Z1974 u104 104),(R Z5601 u96 96),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2957 121),(R Z6362 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z386 u104 104),(R (R (R Z4311 u63 63) u90 90) u127 127),(R Z7422 u16 16),(R Z386 u104 104)⟩,⟨(R u57 Z1244 57),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2241 107),(R Z5748 u117 117),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3326,Z6600,Z3326,Z3326⟩⟩,⟨⟨Z586,Z4572,(R Z7745 u28 28),Z586⟩,⟨Z1555,(R Z5333 u90 90),Z1555,Z1555⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R Z5992 u28 28),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3546,Z6771,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3825,Z6892,(R u65 Z28 65)⟩,⟨(R Z913 u84 84),(R Z4826 u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1824,(R Z5511 u96 96),Z1824,Z1824⟩,⟨(R u62 Z2780 62),Z6224,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4176 u84 84) u117 117),Z7146,(R u14 Z267 14)⟩,⟨Z1103,(R Z5100 u84 84),Z1103,Z1103⟩,⟨(R u71 Z2019 71),(R (R (R Z5637 u63 63) u96 96) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),Z6404,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u14 Z446 14),(R (R Z4367 u63 63) u127 127),(R (R Z7469 u16 16) u104 104),(R u14 Z446 14)⟩,⟨Z1353,Z5224,Z1353,Z1353⟩,⟨(R u108 Z2284 108),(R (R Z5782 u63 63) u127 127),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3382,(R Z6656 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z641,(R (R Z4648 u63 63) u127 127),Z7822,Z641⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5361 u90 90),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2556 u117 117),Z6028,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3613,Z6793,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R Z6940 u16 16),(R u1 Z44 1)⟩,⟨(R Z966 u84 84),Z4853,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1888,(R Z5538 u117 117),Z1888,Z1888⟩,⟨(R u120 Z2857 120),Z6272,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z312 7),Z4236,(R Z7248 u28 28),(R u7 Z312 7)⟩,⟨Z1129,(R (R (R (R Z5126 u63 63) u84 84) u96 96) u127 127),Z1129,Z1129⟩,⟨(R u121 Z2115 121),(R Z5668 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3124,Z6466,Z3124,Z3124⟩⟩,⟨⟨Z496,(R Z4446 u96 96),(R Z7525 u28 28),Z496⟩,⟨Z1385,Z5266,Z1385,Z1385⟩,⟨Z2330,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2330,Z2330⟩,⟨Z3443,Z6722,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4731 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),(R Z5392 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2611,Z6066,Z2611,Z2611⟩,⟨Z3651,(R Z6816 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4000 u96 96),(R Z7043 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,Z4887,Z1023,Z1023⟩,⟨Z1928,Z5567,Z1928,Z1928⟩,⟨(R u57 Z2941 57),(R Z6316 u16 16),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4274 u90 90),(R Z7322 u28 28),(R u71 Z331 71)⟩,⟨(R u71 Z1169 71),(R (R Z5153 u84 84) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2175 108),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3204 126),(R Z6536 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z548,Z4506,Z7612,Z548⟩,⟨Z1461,(R (R Z5312 u63 63) u127 127),Z1461,Z1461⟩,⟨(R Z2396 u78 78),Z5960,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3503,(R Z6746 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R Z806 u78 78),Z4774,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1746,Z5421,Z1746,Z1746⟩,⟨(R Z2661 u116 116),Z6108,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3713,(R Z6841 u28 28),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3789,(R Z6872 u116 116),(R u1 Z16 1)⟩,⟨Z866,Z4805,Z866,Z866⟩,⟨(R Z1791 u43 43),Z5467,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2726,Z6184,Z2726,Z2726⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4136 u84 84),(R Z7090 u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R (R Z5076 u84 84) u90 90),Z1082,Z1082⟩,⟨(R u7 Z1981 7),(R Z5609 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2961 121),Z6374,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4319 u96 96),(R (R Z7434 u16 16) u28 28),(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),(R (R Z5195 u90 90) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z5763,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3341,Z6620,Z3341,Z3341⟩⟩,⟨⟨(R u108 Z590 108),Z4582,(R Z7753 u28 28),(R u108 Z590 108)⟩,⟨Z1564,(R (R Z5340 u90 90) u96 96),Z1564,Z1564⟩,⟨(R u108 Z2499 108),Z6000,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3566,Z6776,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R Z6896 u104 104),(R u65 Z32 65)⟩,⟨Z917,(R (R Z4834 u96 96) u117 117),Z917,Z917⟩,⟨Z1831,(R (R Z5517 u96 96) u117 117),Z1831,Z1831⟩,⟨(R u62 Z2792 62),Z6238,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z289,(R Z4191 u90 90),(R Z7156 u116 116),Z289⟩,⟨Z1108,(R Z5105 u84 84),Z1108,Z1108⟩,⟨(R Z2024 u104 104),(R (R Z5643 u96 96) u117 117),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6420,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z456,Z4384,(R (R Z7486 u16 16) u116 116),Z456⟩,⟨(R Z1363 u28 28),(R (R Z5234 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2294 108),Z5818,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3388,(R Z6680 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R Z649 u78 78),Z4688,(R (R Z7848 u104 104) u116 116),(R Z649 u78 78)⟩,⟨(R u1 Z1663 1),(R (R Z5369 u90 90) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,Z6032,Z2576,Z2576⟩,⟨Z3617,Z6797,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3879,(R Z6949 u28 28),(R u65 Z64 65)⟩,⟨Z971,Z4860,Z971,Z971⟩,⟨Z1897,Z5544,Z1897,Z1897⟩,⟨(R u120 Z2913 120),Z6292,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4249 u63 63) u127 127),(R Z7276 u116 116),(R u71 Z318 71)⟩,⟨(R u7 Z1139 7),(R Z5132 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5681,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6484,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4464 u96 96),(R Z7576 u116 116),(R Z517 u43 43)⟩,⟨Z1390,Z5275,Z1390,Z1390⟩,⟨Z2339,(R Z5858 u117 117),Z2339,Z2339⟩,⟨Z3451,Z6732,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z733 71),(R Z4754 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1714,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1714,Z1714⟩,⟨Z2620,Z6076,Z2620,Z2620⟩,⟨Z3670,Z6821,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4010,Z7062,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1041,(R Z4894 u117 117),Z1041,Z1041⟩,⟨Z1937,(R (R Z5580 u63 63) u127 127),Z1937,Z1937⟩,⟨(R u57 Z2945 57),(R Z6326 u16 16),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4284 u90 90),(R Z7355 u28 28),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),(R Z5170 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z5713 u117 117),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u126 Z3208 126),(R (R Z6550 u28 28) u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z574,(R (R Z4512 u63 63) u127 127),(R (R Z7650 u28 28) u116 116),Z574⟩,⟨Z1484,(R Z5316 u90 90),Z1484,Z1484⟩,⟨(R Z2423 u43 43),Z5968,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3512,Z6755,Z3512,Z3512⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4785 u90 90),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1752,(R (R Z5430 u63 63) u127 127),Z1752,Z1752⟩,⟨Z2665,Z6114,Z2665,Z2665⟩,⟨Z3738,Z6848,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3803,Z6884,(R u65 Z20 65)⟩,⟨Z879,(R (R Z4812 u63 63) u127 127),Z879,Z879⟩,⟨(R u107 Z1799 107),(R (R Z5487 u63 63) u127 127),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2738,(R Z6196 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4144 u84 84),(R Z7105 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1089,(R (R (R Z5084 u84 84) u90 90) u117 117),Z1089,Z1089⟩,⟨(R u7 Z1990 7),(R Z5615 u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6382 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4327,(R (R Z7446 u16 16) u28 28),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R (R Z5204 u90 90) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z5770 u117 117),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3355,Z6632,Z3355,Z3355⟩⟩,⟨⟨Z599,(R (R Z4588 u63 63) u127 127),(R (R Z7768 u28 28) u116 116),Z599⟩,⟨Z1591,(R (R Z5346 u90 90) u96 96),Z1591,Z1591⟩,⟨(R u57 Z2512 57),Z6006,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3572,(R Z6782 u16 16),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,Z6918,(R u1 Z36 1)⟩,⟨Z938,Z4839,Z938,Z938⟩,⟨Z1848,Z5524,Z1848,Z1848⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6252,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z296,Z4200,Z7179,Z296⟩,⟨Z1119,(R (R Z5111 u84 84) u117 117),Z1119,Z1119⟩,⟨Z2052,(R (R (R Z5652 u63 63) u96 96) u127 127),Z2052,Z2052⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6440,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z481,(R Z4408 u117 117),Z7501,Z481⟩,⟨Z1370,(R (R (R Z5246 u63 63) u96 96) u127 127),Z1370,Z1370⟩,⟨Z2313,(R (R Z5831 u63 63) u127 127),Z2313,Z2313⟩,⟨Z3425,(R Z6704 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),(R Z4696 u117 117),(R (R (R u14 Z673 14) u16 16) u30 30),(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨Z1680,(R Z5375 u90 90),Z1680,Z1680⟩,⟨Z2584,(R Z6042 u16 16),Z2584,Z2584⟩,⟨Z3621,(R Z6804 u116 116),Z3621,Z3621⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3979 u84 84),Z6975,(R u65 Z68 65)⟩,⟨Z977,(R Z4864 u117 117),Z977,Z977⟩,⟨Z1919,Z5549,Z1919,Z1919⟩,⟨(R u120 (R Z2928 u104 104) 120),(R Z6300 u16 16),(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4259 u90 90),(R Z7295 u16 16),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),(R Z5138 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,(R (R Z5692 u63 63) u127 127),Z2136,Z2136⟩,⟨(R u126 Z3195 126),Z6500,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u107 Z523 107),Z4474,(R Z7589 u28 28),(R u107 Z523 107)⟩,⟨Z1430,Z5296,Z1430,Z1430⟩,⟨Z2346,(R (R Z5868 u63 63) u127 127),Z2346,Z2346⟩,⟨Z3458,Z6737,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z742 71),(R Z4760 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1727,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1727,Z1727⟩,⟨Z2651,(R Z6084 u104 104),Z2651,Z2651⟩,⟨Z3689,Z6826,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z162,Z4027,(R Z7070 u16 16),Z162⟩,⟨Z1049,(R (R Z5057 u84 84) u90 90),Z1049,Z1049⟩,⟨(R Z1949 u46 46),(R Z5588 u96 96),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2949 121),(R Z6338 u16 16),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4296 u90 90),(R (R Z7401 u16 16) u28 28),(R u7 Z341 7)⟩,⟨(R Z1205 u56 56),(R (R (R Z5177 u63 63) u84 84) u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5730,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6568 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z578,Z4536,(R Z7734 u28 28),Z578⟩,⟨Z1496,(R Z5321 u90 90),Z1496,Z1496⟩,⟨Z2431,Z5976,Z2431,Z2431⟩,⟨Z3522,(R Z6759 u104 104),Z3522,Z3522⟩⟩,⟨⟨(R u1 Z823 1),(R Z4791 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1757,(R (R Z5439 u96 96) u117 117),Z1757,Z1757⟩,⟨Z2674,Z6136,Z2674,Z2674⟩,⟨Z3754,Z6853,Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,(R Z6861 u116 116),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R Z4797 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1762,Z5454,Z1762,Z1762⟩,⟨Z2682,Z6148,Z2682,Z2682⟩⟩,⟨⟨Z180,Z4042,(R Z7075 u16 16),Z180⟩,⟨(R Z1073 u117 117),(R Z5067 u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1971 u104 104),(R (R (R Z5597 u63 63) u96 96) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2954 121),Z6350,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4308 u90 90),(R (R Z7413 u16 16) u28 28),(R u71 Z365 71)⟩,⟨Z1235,(R Z5185 u84 84),Z1235,Z1235⟩,⟨(R u107 Z2230 107),Z5741,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3322,Z6592,Z3322,Z3322⟩⟩,⟨⟨Z583,Z4560,(R Z7741 u28 28),Z583⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R Z5327 u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R Z2451 u127 127),Z5984,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3533,Z6766,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3822,Z6889,(R u65 Z25 65)⟩,⟨Z909,Z4821,Z909,Z909⟩,⟨Z1819,(R Z5504 u117 117),Z1819,Z1819⟩,⟨Z2745,Z6212,Z2745,Z2745⟩⟩,⟨⟨Z259,(R Z4168 u84 84),(R Z7131 u28 28),Z259⟩,⟨Z1099,(R Z5092 u84 84),Z1099,Z1099⟩,⟨(R u7 Z1997 7),(R (R (R Z5631 u63 63) u96 96) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6396 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4352,(R (R Z7452 u16 16) u28 28),(R u65 Z431 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5212,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u108 Z2281 108),(R (R Z5778 u63 63) u127 127),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3375,(R Z6648 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z625,Z4644,(R (R Z7810 u104 104) u116 116),Z625⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5355 u90 90),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u121 Z2542 121),Z6020,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3595,(R (R Z6788 u16 16) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R (R Z6936 u16 16) u28 28),(R u1 Z41 1)⟩,⟨Z958,Z4847,Z958,Z958⟩,⟨Z1876,(R (R Z5531 u63 63) u127 127),Z1876,Z1876⟩,⟨(R Z2848 u56 56),Z6264,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z306 7),Z4215,(R (R Z7200 u16 16) u116 116),(R u7 Z306 7)⟩,⟨Z1126,(R (R Z5121 u84 84) u96 96),Z1126,Z1126⟩,⟨Z2083,Z5664,Z2083,Z2083⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z6456 u28 28),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4423 u96 96),(R Z7520 u116 116),(R (R Z491 u78 78) u90 90)⟩,⟨Z1378,Z5262,Z1378,Z1378⟩,⟨Z2322,(R (R Z5842 u63 63) u127 127),Z2322,Z2322⟩,⟨Z3434,(R Z6716 u16 16),Z3434,Z3434⟩⟩,⟨⟨Z705,(R Z4716 u117 117),Z705,Z705⟩,⟨(R u65 Z1698 65),(R (R (R Z5381 u63 63) u90 90) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2607 u116 116),Z6052,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3645,Z6811,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3988 u90 90),(R (R Z6999 u28 28) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z989,(R Z4879 u117 117),Z989,Z989⟩,⟨Z1924,(R Z5562 u117 117),Z1924,Z1924⟩,⟨(R u57 Z2938 57),(R (R Z6311 u16 16) u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4267 u90 90),(R Z7301 u16 16),(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),(R Z5149 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2163 108),Z5700,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u126 Z3201 126),Z6532,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u107 Z538 107),Z4496,(R (R Z7595 u28 28) u116 116),(R u107 Z538 107)⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5306 u63 63) u127 127),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u126 Z2386 126),Z5954,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3498,Z6742,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z751 71),Z4769,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1741,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1741,Z1741⟩,⟨Z2658,Z6098,Z2658,Z2658⟩,⟨Z3708,(R Z6837 u116 116),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3778,(R Z6867 u116 116),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),Z4801,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1787 u43 43),(R (R Z5463 u63 63) u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2692 u56 56),(R Z6174 u16 16),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4127 u84 84) u90 90),(R (R Z7080 u16 16) u116 116),(R Z191 u84 84)⟩,⟨Z1077,(R (R Z5073 u84 84) u90 90),Z1077,Z1077⟩,⟨Z1975,(R Z5602 u96 96),Z1975,Z1975⟩,⟨(R u121 Z2958 121),(R Z6363 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z387,(R (R (R Z4312 u63 63) u90 90) u127 127),(R (R Z7424 u16 16) u28 28),Z387⟩,⟨(R u57 Z1245 57),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3328,Z6604,Z3328,Z3328⟩⟩,⟨⟨(R u108 Z587 108),(R Z4574 u117 117),(R (R Z7746 u28 28) u116 116),(R u108 Z587 108)⟩,⟨Z1556,(R Z5335 u90 90),Z1556,Z1556⟩,⟨(R u108 Z2481 108),Z5993,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3550,Z6772,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,Z6893,(R u65 Z29 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4828 u96 96),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1825,(R Z5513 u96 96),Z1825,Z1825⟩,⟨(R u62 Z2781 62),(R Z6228 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z270,(R Z4182 u84 84),(R Z7147 u104 104),Z270⟩,⟨Z1104,(R (R (R Z5101 u63 63) u84 84) u127 127),Z1104,Z1104⟩,⟨(R u71 Z2021 71),(R (R Z5639 u96 96) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3022 57),(R Z6410 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u14 Z447 14),(R (R Z4368 u63 63) u127 127),(R (R Z7472 u16 16) u116 116),(R u14 Z447 14)⟩,⟨Z1358,Z5225,Z1358,Z1358⟩,⟨(R u108 Z2285 108),(R Z5784 u117 117),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3384,Z6664,Z3384,Z3384⟩⟩,⟨⟨Z644,(R Z4679 u117 117),(R (R Z7825 u104 104) u116 116),Z644⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z5362 u63 63) u90 90) u127 127),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2560,Z6029,Z2560,Z2560⟩,⟨Z3614,Z6794,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,(R (R Z6941 u16 16) u104 104),(R u1 Z45 1)⟩,⟨(R Z967 u84 84),Z4854,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1893,Z5540,Z1893,Z1893⟩,⟨(R u120 Z2858 120),(R Z6276 u104 104),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4237 u117 117),(R (R Z7255 u28 28) u116 116),(R u7 Z315 7)⟩,⟨(R u7 Z1132 7),(R Z5127 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),Z5670,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6468,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z499,(R Z4448 u96 96),(R (R Z7529 u28 28) u116 116),Z499⟩,⟨Z1387,(R (R Z5267 u63 63) u127 127),Z1387,Z1387⟩,⟨Z2332,(R (R Z5852 u63 63) u127 127),Z2332,Z2332⟩,⟨Z3445,Z6724,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4732 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),(R (R Z5393 u90 90) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2612 u116 116),Z6068,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3661,Z6817,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4002,(R Z7053 u16 16),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1030,(R (R Z4888 u63 63) u127 127),Z1030,Z1030⟩,⟨Z1930,(R (R Z5571 u63 63) u127 127),Z1930,Z1930⟩,⟨(R u57 Z2942 57),(R Z6318 u16 16),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4275 u90 90),(R Z7341 u116 116),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),(R Z5155 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2177 108),(R (R Z5707 u63 63) u127 127),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3205 126),(R Z6538 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z4508,Z7622,(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R Z1470 u30 30),(R Z5313 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2401,Z5962,Z2401,Z2401⟩,⟨Z3505,Z6748,Z3505,Z3505⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z4778,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1749,Z5423,Z1749,Z1749⟩,⟨(R Z2662 u116 116),(R Z6110 u16 16),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3715,(R Z6842 u28 28),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3799,(R (R Z6876 u104 104) u116 116),(R u1 Z17 1)⟩,⟨Z873,Z4807,Z873,Z873⟩,⟨Z1792,(R Z5469 u117 117),Z1792,Z1792⟩,⟨Z2729,Z6188,Z2729,Z2729⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4139 u84 84) u96 96),Z7096,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1083,(R (R Z5078 u84 84) u90 90),Z1083,Z1083⟩,⟨(R u7 Z1984 7),(R Z5610 u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2962 121),Z6376,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4320 u96 96),(R (R Z7442 u16 16) u116 116),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),(R Z5197 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5766,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3351,(R Z6622 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u108 Z591 108),Z4584,(R (R Z7754 u28 28) u104 104),(R u108 Z591 108)⟩,⟨Z1574,(R (R Z5341 u90 90) u96 96),Z1574,Z1574⟩,⟨(R Z2504 u104 104),Z6001,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3568,(R Z6779 u16 16),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3858,Z6898,(R u65 Z33 65)⟩,⟨Z921,(R Z4836 u96 96),Z921,Z921⟩,⟨Z1834,(R Z5519 u96 96),Z1834,Z1834⟩,⟨(R Z2795 u56 56),Z6240,(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨Z292,(R Z4192 u90 90),(R Z7158 u104 104),Z292⟩,⟨Z1113,(R Z5107 u84 84),Z1113,Z1113⟩,⟨Z2035,(R (R (R Z5646 u63 63) u96 96) u127 127),Z2035,Z2035⟩,⟨(R u121 Z3048 121),Z6424,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u14 Z457 14),Z4392,Z7490,(R u14 Z457 14)⟩,⟨(R Z1364 u28 28),(R Z5241 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2295,(R (R Z5822 u63 63) u127 127),Z2295,Z2295⟩,⟨Z3390,(R (R Z6682 u104 104) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4690 u63 63) u127 127),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u1 Z1666 1),(R Z5371 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2579,Z6034,Z2579,Z2579⟩,⟨Z3618,Z6799,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,Z6953,(R u65 Z65 65)⟩,⟨Z973,Z4861,Z973,Z973⟩,⟨Z1898,Z5545,Z1898,Z1898⟩,⟨(R u120 (R (R Z2925 u104 104) u116 116) 120),(R Z6294 u16 16),(R u120 (R (R Z2925 u104 104) u116 116) 120),(R u120 (R (R Z2925 u104 104) u116 116) 120)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4253 u90 90),(R (R Z7285 u104 104) u116 116),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),(R Z5133 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5685,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6486 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z519 u43 43),(R (R (R Z4466 u63 63) u96 96) u127 127),(R Z7578 u28 28),(R Z519 u43 43)⟩,⟨Z1391,(R (R Z5276 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2342,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2342,Z2342⟩,⟨Z3452,(R Z6733 u16 16),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4755 u84 84) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1723,(R Z5403 u90 90),Z1723,Z1723⟩,⟨Z2623,Z6078,Z2623,Z2623⟩,⟨Z3672,Z6822,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z141,Z4012,(R Z7063 u104 104),Z141⟩,⟨Z1044,(R (R Z4897 u63 63) u127 127),Z1044,Z1044⟩,⟨Z1940,(R Z5582 u117 117),Z1940,Z1940⟩,⟨(R u57 Z2946 57),(R Z6328 u16 16),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4290 u90 90),(R (R Z7360 u28 28) u116 116),(R u7 Z337 7)⟩,⟨Z1182,(R (R (R Z5171 u63 63) u84 84) u127 127),Z1182,Z1182⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5715,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u126 Z3209 126),(R (R Z6552 u28 28) u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z575,Z4515,(R Z7676 u116 116),Z575⟩,⟨Z1487,(R Z5317 u90 90),Z1487,Z1487⟩,⟨(R Z2425 u63 63),(R Z5970 u16 16),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3517,Z6756,Z3517,Z3517⟩⟩,⟨⟨Z811,(R (R Z4786 u90 90) u96 96),Z811,Z811⟩,⟨Z1754,(R Z5432 u96 96),Z1754,Z1754⟩,⟨Z2668,Z6124,Z2668,Z2668⟩,⟨Z3739,Z6849,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3805,Z6885,(R u65 Z21 65)⟩,⟨Z882,(R Z4813 u96 96),Z882,Z882⟩,⟨(R u107 Z1805 107),(R (R Z5493 u63 63) u127 127),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2740,Z6200,Z2740,Z2740⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4151 u84 84),(R Z7123 u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1092,(R (R Z5086 u84 84) u90 90),Z1092,Z1092⟩,⟨(R u7 Z1992 7),(R (R (R Z5616 u63 63) u96 96) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6384 u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4328,(R (R Z7447 u16 16) u28 28),(R u65 Z424 65)⟩,⟨(R Z1282 u90 90),(R Z5206 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R (R Z5773 u63 63) u127 127),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3357,(R Z6634 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u14 Z602 14),Z4628,(R Z7780 u116 116),(R u14 Z602 14)⟩,⟨(R Z1600 u96 96),(R (R (R Z5348 u90 90) u96 96) u117 117),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u57 Z2518 57),Z6008,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3575,(R (R Z6783 u16 16) u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3862,(R Z6932 u16 16),(R u1 Z37 1)⟩,⟨Z940,Z4841,Z940,Z940⟩,⟨(R u108 Z1853 108),Z5525,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u126 Z2815 126),(R Z6254 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4203 u96 96),Z7185,(R Z297 u78 78)⟩,⟨Z1121,(R Z5113 u84 84),Z1121,Z1121⟩,⟨(R Z2053 u56 56),Z5657,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3071,(R Z6444 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4416,(R Z7512 u28 28),(R (R Z487 u78 78) u90 90)⟩,⟨Z1372,Z5247,Z1372,Z1372⟩,⟨(R Z2316 u46 46),(R Z5833 u117 117),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3427,Z6708,Z3427,Z3427⟩⟩,⟨⟨(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),Z4704,(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1689 65),(R Z5376 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,(R Z6044 u16 16),Z2585,Z2585⟩,⟨Z3632,Z6806,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3980 u84 84),(R Z6993 u28 28),(R u65 Z69 65)⟩,⟨Z980,Z4866,Z980,Z980⟩,⟨(R Z1920 u117 117),(R (R Z5550 u63 63) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u120 (R (R Z2929 u104 104) u116 116) 120),(R Z6302 u16 16),(R u120 (R (R Z2929 u104 104) u116 116) 120),(R u120 (R (R Z2929 u104 104) u116 116) 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4260 u90 90),(R Z7296 u16 16),(R u71 Z324 71)⟩,⟨(R u7 Z1148 7),(R Z5140 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2157 u44 44) u46 46),Z5693,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u126 Z3197 126),Z6508,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u107 Z526 107),Z4475,(R Z7590 u28 28),(R u107 Z526 107)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R Z5297 u63 63) u127 127),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2347,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2347,Z2347⟩,⟨Z3488,(R Z6738 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u71 Z745 71),(R Z4762 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1729,(R Z5410 u90 90),Z1729,Z1729⟩,⟨Z2652,Z6090,Z2652,Z2652⟩,⟨Z3690,(R Z6827 u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z163,Z4028,(R Z7071 u16 16),Z163⟩,⟨Z1051,(R Z5058 u84 84),Z1051,Z1051⟩,⟨(R Z1950 u46 46),(R Z5590 u96 96),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2950 121),(R Z6340 u16 16),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4298 u90 90) u117 117),(R Z7403 u16 16),(R u7 Z344 7)⟩,⟨(R Z1207 u56 56),(R Z5178 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R (R Z5731 u63 63) u127 127),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3317,Z6574,Z3317,Z3317⟩⟩,⟨⟨(R u108 Z579 108),(R Z4539 u117 117),(R Z7735 u28 28),(R u108 Z579 108)⟩,⟨Z1497,(R Z5322 u90 90),Z1497,Z1497⟩,⟨(R u107 Z2432 107),Z5977,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3524,Z6761,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z840 65),(R Z4792 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1758,(R Z5441 u96 96),Z1758,Z1758⟩,⟨Z2675,Z6138,Z2675,Z2675⟩,⟨Z3756,(R Z6854 u116 116),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,Z6863,(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4798 u63 63) u90 90) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1763,Z5456,Z1763,Z1763⟩,⟨Z2686,(R Z6150 u104 104),Z2686,Z2686⟩⟩,⟨⟨(R Z188 u84 84),(R Z4123 u84 84),(R Z7076 u16 16),(R Z188 u84 84)⟩,⟨(R Z1074 u117 117),(R (R Z5069 u84 84) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1972 u104 104),(R Z5598 u96 96),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2955 121),Z6354,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4309 u63 63) u90 90) u127 127),(R Z7420 u16 16),(R u71 Z366 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2232 107),(R (R Z5742 u63 63) u127 127),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3323,(R Z6594 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z584,Z4566,(R Z7742 u28 28),Z584⟩,⟨Z1553,(R Z5328 u90 90),Z1553,Z1553⟩,⟨Z2454,Z5988,Z2454,Z2454⟩,⟨Z3534,Z6767,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3823,Z6890,(R u65 Z26 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4824,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1821,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1821,Z1821⟩,⟨Z2772,(R Z6214 u104 104),Z2772,Z2772⟩⟩,⟨⟨(R u14 Z262 14),(R Z4170 u84 84),(R (R Z7135 u28 28) u116 116),(R u14 Z262 14)⟩,⟨(R Z1101 u30 30),(R Z5096 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2016 71),(R Z5632 u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6398,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z436,(R Z4356 u117 117),(R (R Z7463 u16 16) u104 104),Z436⟩,⟨Z1341,Z5216,Z1341,Z1341⟩,⟨(R u108 Z2282 108),(R Z5779 u117 117),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3378,Z6652,Z3378,Z3378⟩⟩,⟨⟨Z637,(R (R Z4646 u63 63) u127 127),(R Z7815 u116 116),Z637⟩,⟨(R Z1605 u127 127),(R Z5357 u90 90),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2547 121),(R Z6022 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3610,(R Z6790 u16 16),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,(R Z6937 u16 16),(R u1 Z42 1)⟩,⟨Z961,(R (R Z4848 u63 63) u127 127),Z961,Z961⟩,⟨Z1879,Z5532,Z1879,Z1879⟩,⟨(R (R Z2849 u56 56) u63 63),Z6266,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z308 7),Z4231,Z7204,(R u7 Z308 7)⟩,⟨Z1127,(R (R (R Z5123 u84 84) u96 96) u117 117),Z1127,Z1127⟩,⟨(R u57 Z2089 57),Z5666,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u108 Z3116 108),Z6460,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4431 u96 96),(R Z7523 u28 28),(R (R Z492 u78 78) u90 90)⟩,⟨Z1381,Z5263,Z1381,Z1381⟩,⟨Z2323,(R (R Z5846 u63 63) u127 127),Z2323,Z2323⟩,⟨Z3437,Z6719,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),(R Z5390 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2608 u116 116),Z6056,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3647,Z6812,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3996,(R Z7025 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z991 u28 28),Z4881,(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z1925,Z5564,Z1925,Z1925⟩,⟨(R u57 Z2939 57),(R (R Z6312 u16 16) u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4271 u90 90),(R (R Z7305 u16 16) u116 116),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),(R Z5150 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2164 108),(R (R Z5701 u63 63) u127 127),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3202 126),(R Z6534 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z540,(R Z4498 u117 117),(R Z7596 u28 28),Z540⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5308 u117 117),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u126 Z2388 126),Z5956,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3500,(R Z6743 u104 104),Z3500,Z3500⟩⟩,⟨⟨Z754,(R Z4771 u96 96),Z754,Z754⟩,⟨Z1743,(R Z5418 u96 96),Z1743,Z1743⟩,⟨Z2659,Z6100,Z2659,Z2659⟩,⟨Z3710,(R Z6839 u28 28),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3780,Z6868,(R u1 Z14 1)⟩,⟨Z859,Z4802,Z859,Z859⟩,⟨Z1788,Z5465,Z1788,Z1788⟩,⟨Z2723,(R Z6176 u16 16),Z2723,Z2723⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4128 u84 84) u90 90),(R Z7081 u16 16),(R Z192 u84 84)⟩,⟨Z1079,(R (R Z5074 u84 84) u90 90),Z1079,Z1079⟩,⟨(R Z1976 u104 104),(R Z5606 u96 96),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2959 121),(R Z6364 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4313,(R Z7428 u16 16),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),(R Z5193 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R (R Z5752 u63 63) u127 127),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3333,(R Z6610 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u108 Z588 108),(R Z4575 u117 117),(R (R Z7749 u28 28) u104 104),(R u108 Z588 108)⟩,⟨Z1558,(R (R Z5336 u90 90) u117 117),Z1558,Z1558⟩,⟨(R u108 Z2487 108),Z5996,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3563,Z6773,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3833,Z6894,(R u65 Z30 65)⟩,⟨(R Z915 u90 90),(R Z4830 u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1828,(R Z5514 u96 96),Z1828,Z1828⟩,⟨(R u62 Z2789 62),Z6232,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z285,(R Z4184 u84 84),(R Z7150 u116 116),Z285⟩,⟨Z1105,(R (R Z5102 u84 84) u96 96),Z1105,Z1105⟩,⟨(R u71 Z2022 71),(R Z5641 u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3033 57),(R Z6412 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u14 Z452 14),Z4376,(R (R Z7474 u16 16) u104 104),(R u14 Z452 14)⟩,⟨Z1359,(R Z5231 u117 117),Z1359,Z1359⟩,⟨(R u108 Z2286 108),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3385,(R Z6668 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R Z646 u78 78),(R Z4680 u117 117),(R Z7832 u116 116),(R Z646 u78 78)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5363 u90 90),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2572,Z6030,Z2572,Z2572⟩,⟨Z3615,Z6795,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3877,Z6947,(R u65 Z62 65)⟩,⟨(R Z968 u84 84),Z4857,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1894,(R (R Z5541 u63 63) u127 127),Z1894,Z1894⟩,⟨(R (R Z2877 u117 117) u127 127),Z6284,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4239 u117 117),Z7262,(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),(R Z5128 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),(R (R Z5671 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6472,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z514,(R Z4452 u96 96),(R Z7550 u116 116),Z514⟩,⟨Z1388,Z5271,Z1388,Z1388⟩,⟨Z2334,Z5855,Z2334,Z2334⟩,⟨Z3446,Z6725,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4752 u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1706,(R Z5395 u90 90),Z1706,Z1706⟩,⟨Z2613,Z6070,Z2613,Z2613⟩,⟨Z3663,(R Z6819 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4004,Z7059,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,Z4892,Z1032,Z1032⟩,⟨Z1931,Z5575,Z1931,Z1931⟩,⟨(R u57 Z2943 57),(R Z6320 u16 16),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4276 u90 90),(R Z7353 u28 28),(R u71 Z333 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2187,Z5711,Z2187,Z2187⟩,⟨(R u126 Z3206 126),(R Z6546 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R (R Z4510 u63 63) u127 127),Z7637,(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨(R Z1472 u30 30),(R (R Z5314 u90 90) u96 96),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2403,Z5964,Z2403,Z2403⟩,⟨Z3506,(R Z6749 u16 16),Z3506,Z3506⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z4783 u63 63) u127 127),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1750,(R Z5427 u117 117),Z1750,Z1750⟩,⟨(R Z2663 u116 116),(R Z6111 u16 16),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3733,(R (R Z6843 u28 28) u104 104),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3800,(R Z6881 u116 116),(R u1 Z18 1)⟩,⟨Z875,Z4808,Z875,Z875⟩,⟨(R u107 Z1796 107),(R (R Z5472 u63 63) u127 127),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2732,Z6192,Z2732,Z2732⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4140 u84 84) u96 96),(R Z7097 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1086,(R (R Z5080 u84 84) u90 90),Z1086,Z1086⟩,⟨(R u7 Z1986 7),(R Z5611 u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2963 121),Z6378,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4322,(R (R Z7444 u16 16) u28 28),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R Z5198 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R (R Z5767 u63 63) u127 127),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3352,Z6628,Z3352,Z3352⟩⟩,⟨⟨(R u108 Z592 108),(R (R Z4585 u63 63) u127 127),(R (R Z7757 u28 28) u116 116),(R u108 Z592 108)⟩,⟨(R Z1579 u63 63),(R (R Z5342 u90 90) u96 96),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2507,Z6002,Z2507,Z2507⟩,⟨Z3569,(R Z6780 u16 16),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,(R Z6899 u116 116),(R u65 Z34 65)⟩,⟨Z926,(R (R (R Z4837 u63 63) u96 96) u127 127),Z926,Z926⟩,⟨Z1837,(R (R (R Z5520 u63 63) u96 96) u127 127),Z1837,Z1837⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6244,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R Z294 u78 78),Z4195,(R Z7161 u116 116),(R Z294 u78 78)⟩,⟨Z1114,(R Z5108 u84 84),Z1114,Z1114⟩,⟨Z2041,(R (R Z5648 u96 96) u117 117),Z2041,Z2041⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6428,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u14 Z459 14),Z4404,(R Z7491 u28 28),(R u14 Z459 14)⟩,⟨(R Z1365 u28 28),(R (R Z5243 u96 96) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2308,Z5826,Z2308,Z2308⟩,⟨Z3422,(R (R Z6684 u104 104) u116 116),Z3422,Z3422⟩⟩,⟨⟨Z651,(R (R Z4691 u63 63) u127 127),Z651,Z651⟩,⟨(R u1 Z1672 1),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2581,Z6036,Z2581,Z2581⟩,⟨Z3619,Z6800,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3918,(R Z6961 u28 28),(R u65 Z66 65)⟩,⟨Z974,Z4862,Z974,Z974⟩,⟨Z1899,Z5546,Z1899,Z1899⟩,⟨(R u120 (R Z2926 u116 116) 120),(R Z6296 u16 16),(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4255 u90 90),(R Z7293 u16 16),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),(R Z5136 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),(R (R Z5686 u63 63) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3181 62),(R Z6488 u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z520,(R (R (R Z4468 u63 63) u96 96) u127 127),(R Z7586 u116 116),Z520⟩,⟨Z1392,(R (R Z5291 u63 63) u127 127),Z1392,Z1392⟩,⟨Z2344,(R (R Z5862 u63 63) u127 127),Z2344,Z2344⟩,⟨Z3454,Z6735,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z739 71),(R Z4757 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1724,(R (R Z5404 u90 90) u117 117),Z1724,Z1724⟩,⟨Z2632,Z6080,Z2632,Z2632⟩,⟨Z3675,Z6823,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z158,Z4017,(R Z7068 u16 16),Z158⟩,⟨Z1046,(R (R (R Z4900 u63 63) u117 117) u127 127),Z1046,Z1046⟩,⟨Z1943,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1943,Z1943⟩,⟨(R u57 Z2947 57),(R (R Z6330 u16 16) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4291 u90 90),Z7367,(R u7 Z338 7)⟩,⟨Z1193,(R Z5172 u84 84),Z1193,Z1193⟩,⟨(R u108 (R u107 Z2220 107) 108),(R (R Z5716 u63 63) u127 127),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u126 Z3210 126),(R Z6558 u28 28),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u108 Z576 108),Z4524,(R Z7688 u28 28),(R u108 Z576 108)⟩,⟨Z1490,(R Z5319 u90 90),Z1490,Z1490⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z5972 u16 16),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3519,Z6757,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z814 1),(R Z4787 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1755,(R Z5433 u96 96),Z1755,Z1755⟩,⟨Z2669,(R Z6130 u28 28),Z2669,Z2669⟩,⟨Z3741,Z6850,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,(R Z6886 u16 16),(R u65 Z22 65)⟩,⟨Z885,Z4814,Z885,Z885⟩,⟨(R u107 Z1808 107),(R Z5495 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2741,Z6204,Z2741,Z2741⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4152 u84 84),(R Z7126 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1095,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z1095,Z1095⟩,⟨(R u7 Z1993 7),(R Z5625 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6390,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4329,(R (R (R Z7448 u16 16) u28 28) u104 104),(R u65 Z427 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5207 u63 63) u90 90) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z5774,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3359,(R Z6636 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u14 Z603 14),Z4632,(R (R Z7789 u104 104) u116 116),(R u14 Z603 14)⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5350 u90 90) u96 96),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u57 Z2525 57),(R Z6010 u104 104),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3589,(R Z6784 u16 16),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3863,(R Z6933 u16 16),(R u1 Z38 1)⟩,⟨Z941,Z4843,Z941,Z941⟩,⟨(R u108 Z1859 108),Z5526,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u126 Z2816 126),(R Z6256 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z298 u78 78),Z4208,(R Z7189 u16 16),(R Z298 u78 78)⟩,⟨Z1123,(R (R (R Z5114 u63 63) u84 84) u127 127),Z1123,Z1123⟩,⟨(R Z2054 u56 56),(R Z5659 u117 117),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6448,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4419 u63 63) u127 127),Z7513,(R Z488 u78 78)⟩,⟨Z1373,(R Z5254 u117 117),Z1373,Z1373⟩,⟨(R Z2318 u46 46),(R (R (R Z5834 u63 63) u117 117) u127 127),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3428,Z6713,Z3428,Z3428⟩⟩,⟨⟨(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R (R Z4707 u63 63) u127 127),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1692 65),(R Z5377 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2586,Z6046,Z2586,Z2586⟩,⟨Z3633,Z6807,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3983,(R Z6994 u28 28),(R u65 Z70 65)⟩,⟨Z982,(R (R Z4867 u63 63) u127 127),Z982,Z982⟩,⟨(R Z1921 u117 117),Z5559,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u120 (R (R Z2930 u104 104) u116 116) 120),(R Z6304 u16 16),(R u120 (R (R Z2930 u104 104) u116 116) 120),(R u120 (R (R Z2930 u104 104) u116 116) 120)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4263 u90 90) u96 96),(R (R Z7297 u16 16) u28 28),(R u71 Z325 71)⟩,⟨(R u7 Z1149 7),(R Z5142 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5694 u117 117),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u126 Z3198 126),Z6512,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u107 Z529 107),Z4484,(R Z7591 u28 28),(R u107 Z529 107)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5299 u117 117),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u126 Z2377 126),Z5918,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3489,Z6739,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z746 71),(R Z4766 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1734,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1734,Z1734⟩,⟨Z2655,Z6092,Z2655,Z2655⟩,⟨Z3691,(R Z6829 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z164,Z4032,(R (R Z7072 u16 16) u28 28),Z164⟩,⟨Z1054,(R Z5059 u84 84),Z1054,Z1054⟩,⟨Z1957,(R Z5591 u96 96),Z1957,Z1957⟩,⟨(R u121 Z2951 121),(R (R Z6342 u16 16) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4299 u90 90) u117 117),(R (R Z7409 u16 16) u116 116),(R u71 Z361 71)⟩,⟨(R u120 Z1212 120),(R (R Z5179 u84 84) u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5736,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3318,Z6576,Z3318,Z3318⟩⟩,⟨⟨Z580,Z4548,(R Z7738 u28 28),Z580⟩,⟨Z1498,(R (R Z5323 u90 90) u117 117),Z1498,Z1498⟩,⟨(R u107 Z2434 107),Z5978,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3525,(R Z6762 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z843 65),(R Z4793 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1759,(R (R (R Z5442 u63 63) u96 96) u127 127),Z1759,Z1759⟩,⟨Z2676,Z6139,Z2676,Z2676⟩,⟨Z3757,Z6856,Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3764,(R Z6864 u104 104),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),Z4799,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1764,Z5457,Z1764,Z1764⟩,⟨(R Z2687 u56 56),(R Z6152 u104 104),(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨Z189,(R Z4124 u84 84),(R (R Z7077 u16 16) u104 104),Z189⟩,⟨(R Z1075 u117 117),(R Z5071 u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1973 u104 104),(R Z5600 u96 96),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2956 121),Z6360,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4310 u63 63) u90 90) u127 127),(R (R Z7421 u16 16) u116 116),(R u71 Z368 71)⟩,⟨(R u57 Z1242 57),(R (R Z5188 u84 84) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2233 107),(R (R Z5746 u63 63) u127 127),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3325,(R Z6596 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u108 Z585 108),Z4568,(R (R Z7743 u28 28) u104 104),(R u108 Z585 108)⟩,⟨Z1554,(R Z5330 u90 90),Z1554,Z1554⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R Z5990 u28 28),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3545,Z6770,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3824,(R Z6891 u28 28),(R u65 Z27 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4825 u63 63) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1822,(R (R Z5508 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u62 Z2777 62),(R Z6216 u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u14 Z265 14),(R Z4172 u84 84),Z7145,(R u14 Z265 14)⟩,⟨(R Z1102 u30 30),(R (R Z5098 u84 84) u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2018 71),(R Z5636 u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3018,Z6400,Z3018,Z3018⟩⟩,⟨⟨Z440,Z4364,(R (R Z7466 u16 16) u116 116),Z440⟩,⟨Z1352,Z5220,Z1352,Z1352⟩,⟨(R u108 Z2283 108),Z5781,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3380,(R Z6654 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z638,(R (R Z4647 u63 63) u127 127),(R Z7817 u116 116),Z638⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5358 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z6024 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3611,(R (R Z6791 u16 16) u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,(R Z6939 u16 16),(R u1 Z43 1)⟩,⟨(R Z964 u84 84),Z4849,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1885,Z5534,Z1885,Z1885⟩,⟨(R (R Z2850 u56 56) u63 63),Z6268,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z309 7),Z4232,(R Z7217 u28 28),(R u7 Z309 7)⟩,⟨Z1128,(R (R Z5125 u84 84) u96 96),Z1128,Z1128⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5667,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z3119 u116 116),Z6464,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z493,(R Z4440 u96 96),(R Z7524 u28 28),Z493⟩,⟨Z1384,(R Z5264 u117 117),Z1384,Z1384⟩,⟨Z2326,(R Z5848 u117 117),Z2326,Z2326⟩,⟨Z3439,(R Z6721 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),(R Z5391 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2610 u116 116),(R Z6062 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3649,Z6815,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3999 u96 96),Z7037,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z992 u28 28),(R (R Z4882 u63 63) u127 127),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1927,(R (R Z5565 u63 63) u127 127),Z1927,Z1927⟩,⟨(R u57 Z2940 57),(R Z6314 u16 16),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4272 u90 90),Z7309,(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),(R Z5151 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2173 108),(R Z5703 u117 117),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3203 126),(R Z6535 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z546,(R Z4499 u117 117),(R Z7610 u116 116),Z546⟩,⟨Z1447,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1447,Z1447⟩,⟨(R u126 Z2391 126),Z5958,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3501,Z6745,Z3501,Z3501⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4773,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1744,Z5420,Z1744,Z1744⟩,⟨(R Z2660 u116 116),Z6104,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3712,(R Z6840 u28 28),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3782,Z6871,(R u1 Z15 1)⟩,⟨Z864,Z4803,Z864,Z864⟩,⟨(R Z1790 u43 43),Z5466,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2725,Z6180,Z2725,Z2725⟩⟩,⟨⟨Z194,(R Z4131 u84 84),Z7084,Z194⟩,⟨Z1080,(R (R (R Z5075 u84 84) u90 90) u96 96),Z1080,Z1080⟩,⟨Z1977,(R (R (R Z5607 u63 63) u96 96) u127 127),Z1977,Z1977⟩,⟨(R u121 Z2960 121),Z6370,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4316,(R (R Z7432 u16 16) u116 116),(R u1 Z392 1)⟩,⟨(R u57 Z1250 57),(R Z5194 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5761,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3337,(R Z6612 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z589,(R Z4576 u117 117),(R (R Z7752 u28 28) u116 116),Z589⟩,⟨Z1559,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1559,Z1559⟩,⟨(R u108 Z2493 108),Z5998,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3564,(R Z6774 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3835,Z6895,(R u65 Z31 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4832 u96 96),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1830,(R Z5515 u96 96),Z1830,Z1830⟩,⟨(R u62 Z2790 62),(R Z6236 u16 16),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z286,(R (R (R Z4188 u63 63) u84 84) u127 127),(R Z7153 u104 104),Z286⟩,⟨Z1107,(R Z5104 u84 84),Z1107,Z1107⟩,⟨(R u71 Z2023 71),(R (R (R Z5642 u63 63) u96 96) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3046 121),Z6416,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u14 Z453 14),Z4380,(R (R (R Z7481 u16 16) u104 104) u116 116),(R u14 Z453 14)⟩,⟨Z1360,Z5233,Z1360,Z1360⟩,⟨(R u108 Z2288 108),(R (R Z5788 u63 63) u127 127),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3386,Z6672,Z3386,Z3386⟩⟩,⟨⟨(R Z647 u78 78),Z4686,(R (R Z7846 u104 104) u116 116),(R Z647 u78 78)⟩,⟨Z1659,(R Z5367 u90 90),Z1659,Z1659⟩,⟨Z2573,Z6031,Z2573,Z2573⟩,⟨Z3616,(R Z6796 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3878,Z6948,(R u65 Z63 65)⟩,⟨Z969,(R (R Z4858 u63 63) u127 127),Z969,Z969⟩,⟨Z1895,Z5543,Z1895,Z1895⟩,⟨(R u120 Z2908 120),(R Z6288 u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4248,(R Z7270 u116 116),(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),(R Z5130 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5680,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6476 u104 104),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4462 u96 96),(R Z7568 u28 28),(R Z515 u43 43)⟩,⟨Z1389,(R Z5273 u117 117),Z1389,Z1389⟩,⟨Z2336,(R (R Z5856 u63 63) u127 127),Z2336,Z2336⟩,⟨Z3447,Z6728,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z725 7),(R Z4753 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1712,Z1712⟩,⟨Z2619,Z6074,Z2619,Z2619⟩,⟨Z3665,Z6820,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4008,Z7061,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1038,(R (R Z4893 u63 63) u127 127),Z1038,Z1038⟩,⟨Z1934,(R (R Z5576 u63 63) u127 127),Z1934,Z1934⟩,⟨(R u57 Z2944 57),(R Z6324 u16 16),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z334,(R Z4283 u90 90),(R Z7354 u28 28),Z334⟩,⟨(R u71 Z1174 71),(R Z5165 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5712,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u126 Z3207 126),(R Z6548 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R (R Z4511 u63 63) u127 127),(R Z7645 u28 28),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1475,(R Z5315 u90 90),Z1475,Z1475⟩,⟨Z2405,Z5966,Z2405,Z2405⟩,⟨Z3509,Z6752,Z3509,Z3509⟩⟩,⟨⟨(R Z809 u96 96),(R Z4784 u90 90),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1751,Z5429,Z1751,Z1751⟩,⟨(R Z2664 u116 116),(R Z6112 u16 16),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3735,(R (R Z6846 u28 28) u116 116),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3801,(R Z6883 u116 116),(R u65 Z19 65)⟩,⟨Z877,(R Z4809 u117 117),Z877,Z877⟩,⟨Z1797,Z5481,Z1797,Z1797⟩,⟨Z2735,(R Z6194 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4142 u84 84),(R Z7102 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R (R Z5082 u84 84) u90 90),Z1088,Z1088⟩,⟨(R u7 Z1987 7),(R (R Z5613 u96 96) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2964 121),Z6380,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4325,(R (R Z7445 u16 16) u28 28),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R Z5202 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z5769,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3353,Z6630,Z3353,Z3353⟩⟩,⟨⟨Z593,(R (R Z4587 u63 63) u127 127),(R (R (R Z7761 u28 28) u104 104) u116 116),Z593⟩,⟨Z1590,(R (R Z5344 u90 90) u96 96),Z1590,Z1590⟩,⟨(R u57 Z2509 57),Z6004,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3570,(R Z6781 u16 16),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z35,Z3860,Z6900,Z35⟩,⟨Z935,Z4838,Z935,Z935⟩,⟨(R u108 Z1846 108),Z5522,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6248,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R Z295 u78 78),Z4196,(R (R Z7165 u104 104) u116 116),(R Z295 u78 78)⟩,⟨Z1116,(R Z5109 u84 84),Z1116,Z1116⟩,⟨Z2048,(R (R (R (R Z5649 u63 63) u96 96) u117 117) u127 127),Z2048,Z2048⟩,⟨(R u121 Z3059 121),(R Z6432 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z470,(R Z4407 u117 117),(R Z7499 u116 116),Z470⟩,⟨Z1369,(R Z5245 u96 96),Z1369,Z1369⟩,⟨Z2310,(R (R Z5827 u63 63) u127 127),Z2310,Z2310⟩,⟨Z3424,(R Z6688 u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4692 u63 63) u127 127),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u1 Z1674 1),(R Z5374 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2582,Z6040,Z2582,Z2582⟩,⟨Z3620,Z6803,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3966,(R Z6972 u28 28),(R u65 Z67 65)⟩,⟨Z976,Z4863,Z976,Z976⟩,⟨Z1902,(R Z5547 u117 117),Z1902,Z1902⟩,⟨(R u120 (R (R Z2927 u104 104) u116 116) 120),(R Z6298 u16 16),(R u120 (R (R Z2927 u104 104) u116 116) 120),(R u120 (R (R Z2927 u104 104) u116 116) 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4256 u90 90),(R Z7294 u16 16),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),Z5691,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6492,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z522,Z4472,(R Z7588 u28 28),Z522⟩,⟨Z1393,(R Z5294 u117 117),Z1393,Z1393⟩,⟨Z2345,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2345,Z2345⟩,⟨Z3456,Z6736,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z740 71),(R Z4758 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1726,(R Z5406 u90 90),Z1726,Z1726⟩,⟨Z2637,(R Z6082 u104 104),Z2637,Z2637⟩,⟨Z3677,(R Z6824 u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z161,Z4020,(R Z7069 u16 16),Z161⟩,⟨Z1047,(R (R Z4903 u63 63) u127 127),Z1047,Z1047⟩,⟨(R Z1945 u46 46),(R (R Z5586 u63 63) u127 127),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2948 57),(R (R Z6332 u16 16) u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4292 u90 90),(R Z7398 u16 16),(R u7 Z340 7)⟩,⟨Z1199,(R Z5176 u84 84),Z1199,Z1199⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z5728 u117 117),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R Z6562 u28 28) u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z577,Z4531,(R (R Z7695 u28 28) u116 116),Z577⟩,⟨Z1495,(R Z5320 u90 90),Z1495,Z1495⟩,⟨(R u107 Z2428 107),Z5974,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3521,Z6758,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z817 1),(R Z4788 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1756,(R Z5437 u96 96),Z1756,Z1756⟩,⟨Z2670,(R Z6132 u28 28),Z2670,Z2670⟩,⟨Z3752,(R Z6851 u104 104),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3808,Z6887,(R u65 Z23 65)⟩,⟨Z887,Z4816,Z887,Z887⟩,⟨Z1814,(R (R Z5498 u63 63) u127 127),Z1814,Z1814⟩,⟨Z2743,Z6206,Z2743,Z2743⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4160 u84 84),(R Z7128 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1097 u30 30),(R (R Z5089 u84 84) u96 96),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1995 7),(R Z5626 u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6392,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4331,(R (R Z7450 u16 16) u28 28),(R u65 Z428 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5209 u96 96),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u108 Z2279 108),(R Z5775 u117 117),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3372,Z6644,Z3372,Z3372⟩⟩,⟨⟨(R u14 Z606 14),(R Z4635 u117 117),(R Z7798 u104 104),(R u14 Z606 14)⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R (R (R Z5351 u63 63) u90 90) u96 96) u127 127),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u121 Z2535 121),(R Z6012 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3591,(R Z6785 u16 16),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,(R Z6934 u16 16),(R u1 Z39 1)⟩,⟨Z942,Z4844,Z942,Z942⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5528 u117 117),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u126 Z2818 126),Z6260,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4211,(R (R Z7192 u16 16) u28 28),(R u7 Z302 7)⟩,⟨Z1124,(R (R Z5117 u84 84) u96 96),Z1124,Z1124⟩,⟨(R Z2055 u56 56),Z5661,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6452,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z4420 u63 63) u127 127),Z7515,(R (R Z489 u78 78) u90 90)⟩,⟨Z1375,(R (R Z5257 u63 63) u127 127),Z1375,Z1375⟩,⟨(R Z2319 u46 46),(R (R Z5837 u63 63) u127 127),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3430,Z6714,Z3430,Z3430⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R (R Z4708 u63 63) u127 127),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R (R Z5378 u90 90) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2596,Z6048,Z2596,Z2596⟩,⟨Z3642,(R Z6808 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3984,(R Z6995 u28 28),(R u65 Z71 65)⟩,⟨Z983,Z4877,Z983,Z983⟩,⟨(R Z1922 u117 117),Z5560,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2935 57),(R Z6308 u16 16),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4264 u90 90) u96 96),(R Z7298 u16 16),(R u71 Z326 71)⟩,⟨(R u71 Z1158 71),(R (R Z5144 u84 84) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2161 u46 46),Z5696,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3199 126),(R Z6516 u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u107 Z532 107),Z4490,(R (R Z7592 u28 28) u104 104),(R u107 Z532 107)⟩,⟨(R (R Z1443 u90 90) u96 96),Z5301,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u126 Z2380 126),Z5930,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3491,Z6740,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4767 u63 63) u84 84) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1735,(R (R Z5413 u90 90) u117 117),Z1735,Z1735⟩,⟨Z2656,(R Z6094 u116 116),Z2656,Z2656⟩,⟨Z3696,Z6830,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z165,(R Z4035 u117 117),(R Z7073 u16 16),Z165⟩,⟨Z1070,(R (R Z5060 u84 84) u96 96),Z1070,Z1070⟩,⟨Z1959,(R Z5592 u96 96),Z1959,Z1959⟩,⟨(R u121 Z2952 121),(R (R Z6344 u16 16) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4300 u90 90) u117 117),(R Z7411 u16 16),(R u71 Z362 71)⟩,⟨(R u120 Z1224 120),(R Z5181 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R (R Z5737 u63 63) u127 127),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3319,Z6580,Z3319,Z3319⟩⟩,⟨⟨(R u108 Z581 108),(R (R Z4551 u63 63) u127 127),(R (R Z7739 u28 28) u116 116),(R u108 Z581 108)⟩,⟨Z1499,(R Z5325 u90 90),Z1499,Z1499⟩,⟨(R u107 Z2438 107),Z5980,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3527,(R Z6764 u16 16),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z845 65),(R Z4794 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1760,Z5444,Z1760,Z1760⟩,⟨Z2680,Z6142,Z2680,Z2680⟩,⟨Z3759,Z6857,Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40833 ok40833)
