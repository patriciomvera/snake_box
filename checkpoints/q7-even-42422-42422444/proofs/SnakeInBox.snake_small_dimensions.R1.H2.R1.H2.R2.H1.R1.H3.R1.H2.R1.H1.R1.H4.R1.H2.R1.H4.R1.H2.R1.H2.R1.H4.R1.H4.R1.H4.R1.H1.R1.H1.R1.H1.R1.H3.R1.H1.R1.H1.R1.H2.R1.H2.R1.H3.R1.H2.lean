import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s38486 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (node (lf 12013887651) (lf 126456051843126) (lf 12013887651) (lf 12013887651)) (node (lf 58829979607107) (lf 134704670638088) (lf 58829979607107) (lf 58829979607107)) (node (lf 1630361895557480490) (lf 7969687071156861091852) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 112710479093893) (lf 125351036928007) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292621) (lf 15033253984) (lf 97318390292621) (lf 97318390292621)) (node (lf 8043744303020015894674) (lf 1130494776672829472) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2040053) (lf 972858889278717972) (lf 2040053) (lf 2040053))) (node (node (lf 116558232961156) (lf 8855446047466539712540) (lf 116558232961156) (lf 116558232961156)) (node (lf 11437512784544503578662) (lf 963875879145439290) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1117015867454570708) (lf 138004682702958) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3293455) (lf 828753601907441700) (lf 3293455) (lf 3293455))) (node (node (lf 121506840682645) (lf 1080983764853276712) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738356162593) (lf 1008918475173527628) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401054597152) (lf 855774093314916360) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3375437) (lf 1071964475802632260) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1335435) (lf 85769020735495) (lf 1335435) (lf 1335435)) (node (lf 56627600613411) (lf 1032250) (lf 56627600613411) (lf 56627600613411)) (node (lf 1495239061920104516) (lf 1103489670241091596) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 69826572574767) (lf 101164465651724) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1433745) (lf 774704900767809564) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 136355548954736) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834406084) (lf 1130507971080994852) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130743) (lf 8781397859094644441110) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214780949) (lf 94566456066088) (lf 2214780949) (lf 2214780949)) (node (lf 135802505322647) (lf 117656200593466) (lf 135802505322647) (lf 135802505322647)) (node (lf 9224362949183415074970) (lf 138004682096720) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178785) (lf 7969876235535350530084) (lf 3178785) (lf 3178785))) (node (node (lf 4228112407) (lf 117659287601196) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 1080980466318524500) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 1071950177184858120) (lf 15504007363) (lf 15504007363)) (node (lf 3490135) (lf 999906875724660804) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074183301) (lf 475147) (lf 11074183301) (lf 11074183301)) (node (lf 22542605918217) (lf 125358016593996) (lf 22542605918217) (lf 22542605918217)) (node (lf 6376005711) (lf 1130514567077117972) (lf 6376005711) (lf 6376005711)) (node (lf 1974385) (lf 6051252713483388846100) (lf 1974385) (lf 1974385))) (node (node (lf 5435957257) (lf 123155772080156) (lf 5435957257) (lf 5435957257)) (node (lf 16040452263) (lf 7896071254737473241142) (lf 16040452263) (lf 16040452263)) (node (lf 135804250415255) (lf 1103500667102363686) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007277) (lf 6051252716781923729434) (lf 2007277) (lf 2007277))) (node (node (lf 50031738740763) (lf 864791188308672552) (lf 50031738740763) (lf 50031738740763)) (node (lf 3959775259) (lf 136347898544186) (lf 3959775259) (lf 3959775259)) (node (lf 69825498701915) (lf 693635708220506120) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162411) (lf 7969876236634862157862) (lf 3162411) (lf 3162411))) (node (node (lf 4362346525) (lf 7822338316140471222316) (lf 4362346525) (lf 4362346525)) (node (lf 125908377182403) (lf 1080983765792981082) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074083391570215076) (lf 972885277557686280) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391845))) (node (node (node (lf 614411) (lf 15435874315) (lf 614411) (lf 614411)) (node (lf 783720904639398026) (lf 123159664394326) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 62128917192781) (lf 1130522263792844822) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023669) (lf 7969759133148945661972) (lf 2023669) (lf 2023669))) (node (node (lf 10403094675) (lf 8043645193033766928412) (lf 10403094675) (lf 10403094675)) (node (lf 106114751766673) (lf 8265105215404137693238) (lf 106114751766673) (lf 106114751766673)) (node (lf 729175) (lf 1130514568956166192) (lf 729175) (lf 729175)) (node (lf 3318163) (lf 7969732118148251156512) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236557) (lf 105561572507688) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216672799) (lf 1035933474525855808) (lf 69823216672799) (lf 69823216672799)) (node (lf 123710025162959) (lf 855766396733407240) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178813) (lf 8781623050071129653290) (lf 3178813) (lf 3178813))) (node (node (lf 8265006124671624773776) (lf 8855464070661142249516) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15436792002) (lf 137999044263944) (lf 15436792002) (lf 15436792002)) (node (lf 16577781927) (lf 6493920523659648335884) (lf 16577781927) (lf 16577781927)) (lf 3260783)))) (node (node (node (node (lf 548871) (lf 3187075) (lf 548871) (lf 548871)) (node (lf 55528357437477) (lf 12214845494) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291233317385788735498) (lf 1103463281961631756) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177901) (lf 720652911562194956) (lf 16175177901) (lf 16175177901))) (node (node (lf 7526974222789667537028) (lf 8456192011) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390243469) (lf 126459138850916) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531272257522515988) (lf 138001058627616) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8523817079) (lf 8781623037976501747732) (lf 8523817079) (lf 8523817079))) (node (node (lf 5838659603) (lf 85770363551772) (lf 5838659603) (lf 5838659603)) (node (lf 101717107957927) (lf 105560230330426) (lf 101717107957927) (lf 101717107957927)) (node (lf 136354476007636) (lf 1130522266477199422) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227927) (lf 7010528450110397169700) (lf 3227927) (lf 3227927))) (node (node (lf 990879889489084564) (lf 1080987063388209192) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115691323553) (lf 112158642618444) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709958095064) (lf 972867685371379720) (lf 123709958095064) (lf 123709958095064)) (node (lf 3490125) (lf 122058139484240) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597603) (lf 327687) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 119859653066816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130305886871749) (lf 1130525561656688652) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438291535) (lf 6124994653782087483412) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1695883) (lf 1008892084880736284) (lf 1695883) (lf 1695883)) (node (lf 7449468971) (lf 918834384642457654) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834291348) (lf 137999715794980) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2039929) (lf 855785094336987158) (lf 2039929) (lf 2039929))) (node (node (lf 5972959255) (lf 13690830888) (lf 5972959255) (lf 5972959255)) (node (lf 9076626847213796245654) (lf 1080983764853276730) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853197) (lf 666609712007053320) (lf 14832853197) (lf 14832853197)) (node (lf 3195173) (lf 828755801064947750) (lf 3195173) (lf 3195173))) (node (node (lf 10805829783) (lf 126455380754476) (lf 10805829783) (lf 10805829783)) (node (lf 15235375299) (lf 1008923971389489238) (lf 15235375299) (lf 15235375299)) (node (lf 195719848542276) (lf 972874282441244680) (lf 195719848542276) (lf 195719848542276)) (node (lf 3473755) (lf 8781623067663315697738) (lf 3473755) (lf 3473755)))) (node (node (node (lf 73735) (lf 13690830859) (lf 73735) (lf 73735)) (node (lf 1333088032240467976) (lf 136353133035596) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 7449862223) (lf 1130534358286712852) (lf 7449862223) (lf 7449862223)) (node (lf 1657386792661942320) (lf 7969714097152671875092) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10805715085) (lf 131951865233436) (lf 10805715085) (lf 10805715085)) (node (lf 35737416605737) (lf 864791191127326774) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967038103) (lf 1130500274902138922) (lf 14967038103) (lf 14967038103)) (node (lf 69826438225983) (lf 6272631660065350516762) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85232590957989897477251082) (lf 105557411708968) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 483373) (lf 9150539929242110165056) (lf 483373) (lf 483373)) (node (lf 52232909938767) (lf 792714901499052040) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309867) (lf 8781623047872106397734) (lf 3309867) (lf 3309867))) (node (node (lf 6510092321) (lf 918828889097732140) (lf 6510092321) (lf 6510092321)) (node (lf 125908377182341) (lf 8855473106447699329120) (lf 125908377182341) (lf 125908377182341)) (node (lf 1612353544697692198) (lf 972888576092618760) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3539301))) (node (node (node (lf 1663115) (lf 16107044871) (lf 1663115) (lf 1663115)) (node (lf 1417261) (lf 131955757547606) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 1130493676758532122) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 855785094202769428) (lf 2007219) (lf 2007219))) (node (node (lf 12013723795) (lf 9150503880653881835548) (lf 12013723795) (lf 12013723795)) (node (lf 864788446912544912) (lf 981884782781349942) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510288981) (lf 1130534360165761072) (lf 6510288981) (lf 6510288981)) (node (lf 3514795) (lf 7969759139746015428640) (lf 3514795) (lf 3514795))) (node (node (lf 1946378253) (lf 1026932871938015272) (lf 1946378253) (lf 1946378253)) (node (lf 96114251522628260181950494) (lf 105561572851776) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1008928926708973774) (lf 720660604922314760) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3350935) (lf 7969876242132420296752) (lf 3350935) (lf 3350935))) (node (node (lf 2617548835) (lf 94566456573996) (lf 2617548835) (lf 2617548835)) (node (lf 5436383241) (lf 137999849668616) (lf 5436383241) (lf 5436383241)) (node (lf 16712081637) (lf 7453151215494289850380) (lf 16712081637) (lf 16712081637)) (lf 3375473)))) (node (node (node (node (lf 548883) (lf 3383707) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 14362001466) (lf 125905692565637) (lf 125905692565637)) (node (lf 927853687049044106) (lf 1130491476795719692) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1080994217999302828) (lf 828753600296828940) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 253969) (lf 1008926172627337306) (lf 253969) (lf 253969)) (node (lf 792728653582860428) (lf 15301853284) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307530437) (lf 1130522264463933472) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800679) (lf 7969714098252183502870) (lf 8523800679) (lf 8523800679))) (node (node (lf 100615985488019) (lf 94561892663336) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505339063) (lf 981896874993221690) (lf 135802505339063) (lf 135802505339063)) (node (lf 1558297154224275482) (lf 1103500669115629636) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3490073) (lf 7010555471708161441828) (lf 3490073) (lf 3490073))) (node (node (lf 1302559) (lf 131948912394280) (lf 1302559) (lf 1302559)) (node (lf 106115624272032) (lf 9150548947436481200212) (lf 106115624272032) (lf 106115624272032)) (node (lf 123709823844512) (lf 882796790993436680) (lf 123709823844512) (lf 123709823844512)) (node (lf 3391829) (lf 1071978769453793374) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1409392645) (lf 9329000488) (lf 1409392645) (lf 1409392645)) (node (lf 127005875298467) (lf 12885770304) (lf 127005875298467) (lf 127005875298467)) (node (lf 1062970472097464516) (lf 1130491477332590612) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 110621361574202983892762670) (lf 7010438369321756573716) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 927837191354318986) (lf 8043555121041219354652) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 11879702699) (lf 1008906378532044854) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038939215151126) (lf 1130496976098770982) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 25233924184) (lf 999900282413105174) (lf 25233924184) (lf 25233924184))) (node (node (lf 5972860937) (lf 15033172008) (lf 5972860937) (lf 5972860937)) (node (lf 12886417590) (lf 123152416636986) (lf 12886417590) (lf 12886417590)) (node (lf 15101304989) (lf 765688905285599240) (lf 15101304989) (lf 15101304989)) (node (lf 3227943) (lf 855785095410728998) (lf 3227943) (lf 3227943))) (node (node (lf 12819095707) (lf 11543756844) (lf 12819095707) (lf 12819095707)) (node (lf 5704884293) (lf 1008926170412744794) (lf 5704884293) (lf 5704884293)) (node (lf 195719848296484) (lf 12348686344) (lf 195719848296484) (lf 195719848296484)) (lf 3342687))) (node (node (node (lf 2751602697) (lf 14362001419) (lf 2751602697) (lf 2751602697)) (node (lf 58827831877675) (lf 123159530176596) (lf 58827831877675) (lf 58827831877675)) (node (lf 1827023) (lf 1130494776001740822) (lf 1827023) (lf 1827023)) (node (lf 16175177905) (lf 828752501322055700) (lf 16175177905) (lf 16175177905))) (node (node (lf 1204243) (lf 7822239228152575868956) (lf 1204243) (lf 1204243)) (node (lf 62125695639569) (lf 8043699250522946633782) (lf 62125695639569) (lf 62125695639569)) (node (lf 53332287348821) (lf 1130511270018580522) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720444884026638398) (lf 882806692369694746) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 120407060603027) (lf 7114014760) (lf 120407060603027) (lf 120407060603027)) (node (lf 368669) (lf 9150566950839874437184) (lf 368669) (lf 368669)) (node (lf 69825364451359) (lf 81369229328392) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211569) (lf 7969786166841337839658) (lf 3211569) (lf 3211569))) (node (node (lf 123708011454623) (lf 9150539918246993887276) (lf 123708011454623) (lf 123708011454623)) (node (lf 1026937276495052932) (lf 9150666047623862812768) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577847527) (lf 999917870841004040) (lf 16577847527) (lf 16577847527)) (lf 3457383))) (node (node (node (lf 81000833945388945089052676) (lf 16644137080) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3020251173) (lf 125358956118106) (lf 3020251173) (lf 3020251173)) (node (lf 14698586323) (lf 138001058578458) (lf 14698586323) (lf 14698586323)) (node (lf 2023603) (lf 999900282278887444) (lf 2023603) (lf 2023603))) (node (node (lf 7748434236364146507923) (lf 8043744272225569259548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1080969475564863632) (lf 1026920779055136822) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8120967257) (lf 138002266783818) (lf 8120967257) (lf 8120967257)) (node (lf 3195149) (lf 972878685319921696) (lf 3195149) (lf 3195149))) (node (node (lf 1946329101) (lf 963886874261880872) (lf 1946329101) (lf 1946329101)) (node (lf 105565935550638) (lf 9150539935839179931724) (lf 105565935550638) (lf 105565935550638)) (node (lf 1008928926440472734) (lf 738678302235164680) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3424585) (lf 882809992917844030) (lf 3424585) (lf 3424585))) (node (node (lf 6644097059) (lf 12214288438) (lf 6644097059) (lf 6644097059)) (node (lf 180325813092360) (lf 16845832200) (lf 180325813092360) (lf 180325813092360)) (node (lf 16644882660) (lf 8781316788803793485836) (lf 16644882660) (lf 16644882660)) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (node (lf 125355399856260) (lf 15435874362) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388921925) (lf 1130496974353940492) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856929871) (lf 828759097855049740) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 647199) (lf 1117015860944044043) (lf 647199) (lf 647199)) (node (lf 1062946280693858444) (lf 15436071014) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510599237829) (lf 1130496975964553252) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986798647) (lf 7231862349700968775702) (lf 7986798647) (lf 7986798647))) (node (node (lf 117658348609682) (lf 1026915279751708712) (lf 117658348609682) (lf 117658348609682)) (node (lf 105015642841239) (lf 1117009263874179130) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245001371) (lf 1130525565817438282) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277083) (lf 101166076264484) (lf 3277083) (lf 3277083))) (node (node (lf 6375612447) (lf 11543199788) (lf 6375612447) (lf 6375612447)) (node (lf 5033730115) (lf 9150611997831264501844) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 792726996127137800) (lf 7181492323) (lf 7181492323)) (node (lf 3539285) (lf 8191327250706466537534) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630814725) (lf 981879286095626284) (lf 4630814725) (lf 4630814725)) (node (lf 126456052375714) (lf 116561923440716) (lf 126456052375714) (lf 126456052375714)) (node (lf 8707854107422429315212) (lf 1130500273425743892) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131957436235950) (lf 6051225691885624573972) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 3288473613) (lf 112160655638556) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 1116992771199549494) (lf 11745452199) (lf 11745452199)) (node (lf 14967054551) (lf 1130507971215212582) (lf 14967054551) (lf 14967054551)) (node (lf 1121531563521802424) (lf 7969903249436533407766) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1261056276323008520) (lf 16107044904) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 136352328261814) (lf 131948912394298) (lf 136352328261814) (lf 136352328261814)) (node (lf 8265136760400524181660) (lf 909804095508938760) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3408169) (lf 972878685722574886) (lf 3408169) (lf 3408169))) (node (node (lf 14966841503) (lf 981879282807029804) (lf 14966841503) (lf 14966841503)) (node (lf 5704818693) (lf 1035947768177016922) (lf 5704818693) (lf 5704818693)) (node (lf 15906676933) (lf 882809985133166600) (lf 15906676933) (lf 15906676933)) (lf 3473761))) (node (node (node (lf 1138699) (lf 15033171979) (lf 1138699) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 131955623329876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7583965263) (lf 138001058545686) (lf 7583965263) (lf 7583965263)) (node (lf 974899) (lf 828753600833699860) (lf 974899) (lf 974899))) (node (node (lf 5570224147) (lf 819740902544556060) (lf 5570224147) (lf 5570224147)) (node (lf 91882494649641645491159056) (lf 918834387998048310) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 6510288983) (lf 1130525563669954602) (lf 6510288983) (lf 6510288983)) (node (lf 3227907) (lf 6125057710773940551712) (lf 3227907) (lf 3227907))) (node (node (lf 981870491076804746) (lf 1008911876090232872) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 69823350956091) (lf 1008911878103760960) (lf 69823350956091) (lf 69823350956091)) (node (lf 105785658223678075989245982) (lf 738672804676943880) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3424567) (lf 7969876238833885413418) (lf 3424567) (lf 3424567))) (node (node (lf 123708011454609) (lf 8855419034664868462636) (lf 123708011454609) (lf 123708011454609)) (node (lf 15503909059) (lf 134699569741832) (lf 15503909059) (lf 15503909059)) (node (lf 16577781927) (lf 5903624713299868942348) (lf 16577781927) (lf 16577781927)) (lf 3441003))) (node (node (node (lf 95118293082253) (lf 100064014286859) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288702989) (lf 136354072559706) (lf 3288702989) (lf 3288702989)) (node (lf 14430134467) (lf 1130522264061280282) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 882786896194338836) (lf 1859795) (lf 1859795))) (node (node (lf 117108525670533) (lf 981870487788011548) (lf 117108525670533) (lf 117108525670533)) (node (lf 100067571941522) (lf 1080963974583681078) (lf 100067571941522) (lf 100067571941522)) (node (lf 123709622509781) (lf 138003206307928) (lf 123709622509781) (lf 123709622509781)) (node (lf 3162383) (lf 7969903254934091546656) (lf 3162383) (lf 3162383))) (node (node (lf 121506840682651) (lf 981902372551442472) (lf 121506840682651) (lf 121506840682651)) (node (lf 105015575691422) (lf 8855419052257054507084) (lf 105015575691422) (lf 105015575691422)) (node (lf 53332689952801) (lf 972865486348091400) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195211) (lf 909834889216999492) (lf 3195211) (lf 3195211))) (node (node (lf 15235063971) (lf 117659958689846) (lf 15235063971) (lf 15235063971)) (node (lf 50032947060803) (lf 134703730999304) (lf 50032947060803) (lf 50032947060803)) (node (lf 58830516477995) (lf 7969669056758351577100) (lf 58830516477995) (lf 58830516477995)) (lf 3252619))))) (node (node (node (node (node (lf 286725) (lf 3473785) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 12214681654) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 138003205521416) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13355938164155175485482) (lf 6051252709085342334988) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 112711552835717) (lf 7114014727) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304007577771) (lf 131956428636256) (lf 130304007577771) (lf 130304007577771)) (node (lf 1744981) (lf 1130496975696117792) (lf 1744981) (lf 1744981)) (node (lf 2007269) (lf 999880487445594132) (lf 2007269) (lf 2007269))) (node (node (lf 954848892909928580) (lf 9150593952646429409308) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11437512784544503578646) (lf 981890277923356730) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123159866687700) (lf 1130511271360757822) (lf 123159866687700) (lf 123159866687700)) (node (lf 3326223) (lf 7010510435711887654948) (lf 3326223) (lf 3326223))) (node (node (lf 121506840682637) (lf 119855223881768) (lf 121506840682637) (lf 121506840682637)) (node (lf 1441187619047604256) (lf 8855464088253328293964) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025212065) (lf 882795691481792520) (lf 123710025212065) (lf 123710025212065)) (node (lf 3391821) (lf 111063023091786) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597579) (lf 94560953106439) (lf 1597579) (lf 1597579)) (node (lf 56628003282983) (lf 112163071557696) (lf 56628003282983) (lf 56628003282983)) (node (lf 1495239061920104460) (lf 1130514566540247052) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 69826438324327) (lf 972878683977744396) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695889) (lf 10469310492) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 16107159664) (lf 7449485359) (lf 7449485359)) (node (lf 9003002018649834406036) (lf 1103489671851704356) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577781975) (lf 6494019608349008805910) (lf 16577781975) (lf 16577781975))) (node (node (lf 1543675913) (lf 12214255656) (lf 1543675913) (lf 1543675913)) (node (lf 7010591510958326464662) (lf 1008926169741606970) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 1130525566756962392) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211553) (lf 972867685371740196) (lf 3211553) (lf 3211553))) (node (node (lf 6375596055) (lf 119858310889516) (lf 6375596055) (lf 6375596055)) (node (lf 1663171) (lf 116556689129556) (lf 1663171) (lf 1663171)) (node (lf 15504007331) (lf 101166881308680) (lf 15504007331) (lf 15504007331)) (node (lf 3359067) (lf 1071964470836330564) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221666949) (lf 1138746) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663433) (lf 126457528238156) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449747535) (lf 134700107169812) (lf 7449747535) (lf 7449747535)) (node (lf 62129856716849) (lf 6125039689778361270292) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288604689) (lf 125354795368476) (lf 3288604689) (lf 3288604689)) (node (lf 16040583343) (lf 8043645207327418089526) (lf 16040583343) (lf 16040583343)) (node (lf 14967038163) (lf 1130522264866586662) (lf 14967038163) (lf 14967038163)) (node (lf 2007261) (lf 6125039693076896153626) (lf 2007261) (lf 2007261))) (node (node (lf 50031738707987) (lf 918834384642424872) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638576050203) (lf 8412634137495366893632) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701911) (lf 720657306387382280) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195179) (lf 972868784883367974) (lf 3195179) (lf 3195179))) (node (node (lf 6509830173) (lf 7896125292435443646508) (lf 6509830173) (lf 6509830173)) (node (lf 125908377247941) (lf 1117012562812010586) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 999906875724562440) (lf 1892455) (lf 1892455)) (lf 3424613))) (node (node (node (lf 1155211) (lf 868359) (lf 1155211) (lf 1155211)) (node (lf 95669055742090) (lf 125358687682646) (lf 95669055742090) (lf 95669055742090)) (node (lf 7584096337) (lf 1130525562327777302) (lf 7584096337) (lf 7584096337)) (node (lf 2056437) (lf 828759098391920660) (lf 2056437) (lf 2056437))) (node (node (lf 12013707411) (lf 8855301932278463594524) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607917) (lf 963870384271835190) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120901719) (lf 138000521101360) (lf 8120901719) (lf 8120901719)) (node (lf 3350935) (lf 6494001599448057430048) (lf 3350935) (lf 3350935))) (node (node (lf 2214830107) (lf 954875276826345512) (lf 2214830107) (lf 2214830107)) (node (lf 96111964126363120197550110) (lf 8855473088855513284672) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025162911) (lf 882787994900283400) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244351) (lf 855785096081817648) (lf 3244351) (lf 3244351))) (node (node (lf 1008911880453079184) (lf 9150620983040286703660) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15436792014) (lf 137999446966280) (lf 15436792014) (lf 15436792014)) (node (lf 16175128805) (lf 828743704692031500) (lf 16175128805) (lf 16175128805)) (lf 3285391)))) (node (node (node (node (lf 155659) (lf 3219847) (lf 155659) (lf 155659)) (node (lf 10773096719422698307588) (lf 12885426234) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 120410416455883) (lf 1130484879725854732) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906676941) (lf 7969714092754625363980) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046280383705464964) (lf 9329164346) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577765) (lf 15301689444) (lf 130304007577765) (lf 130304007577765)) (node (lf 1531270608053633044) (lf 1130507970812559392) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8121147495) (lf 7969687076654419230742) (lf 8121147495) (lf 8121147495))) (node (node (lf 3691241495) (lf 9150666010240467468316) (lf 3691241495) (lf 3691241495)) (node (lf 101717107957911) (lf 1080969471201902650) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794139) (lf 1130525565012131902) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 7969759141945038684196) (lf 3277079) (lf 3277079))) (node (node (lf 990879889489084556) (lf 123153758814248) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115288670369) (lf 9150666036628746534988) (lf 106115288670369) (lf 106115288670369)) (node (lf 1013431976714764448) (lf 1071946878649925640) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178833) (lf 130854232637520) (lf 3178833) (lf 3178833)))) (node (node (node (lf 873787397950750852) (lf 327691) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 88859811120682653817520134) (lf 123158187999296) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 112713566560397) (lf 1130534357749841932) (lf 112713566560397) (lf 112713566560397)) (node (lf 110620845065368920025317422) (lf 6272568606372032331796) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1433759) (lf 85769020833820) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 954863182198292534) (lf 4228243495) (lf 4228243495)) (node (lf 1761367) (lf 1103500666968145956) (lf 1761367) (lf 1761367)) (node (lf 206716307161176) (lf 882806692101259286) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5972877321) (lf 14227767336) (lf 5972877321) (lf 5972877321)) (node (lf 9076653869361651826838) (lf 1117012562409111610) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853149) (lf 693631310173929480) (lf 14832853149) (lf 14832853149)) (node (lf 3227941) (lf 8781415882289246978086) (lf 3227941) (lf 3227941))) (node (node (lf 12819112095) (lf 11543593004) (lf 12819112095) (lf 12819112095)) (node (lf 1613893) (lf 9150593984532266614870) (lf 1613893) (lf 1613893)) (node (lf 195719848542244) (lf 104465953177608) (lf 195719848542244) (lf 195719848542244)) (node (lf 3490139) (lf 999917870841004112) (lf 3490139) (lf 3490139)))) (node (node (node (lf 188423) (lf 13691347020) (lf 188423) (lf 188423)) (node (lf 1333091880732508168) (lf 13691240524) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1695947) (lf 1130488178931875862) (lf 1695947) (lf 1695947)) (node (lf 202317723467824) (lf 6125057704176870785044) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 11879456909) (lf 136349911810076) (lf 11879456909) (lf 11879456909)) (node (lf 62125695672361) (lf 9150449851752004452406) (lf 62125695672361) (lf 62125695672361)) (node (lf 16577650839) (lf 138001058709546) (lf 16577650839) (lf 16577650839)) (node (lf 1720444884563640414) (lf 6493992588950267789338) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 85232590957989897410068490) (lf 112155286781992) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 483357) (lf 954868682575216704) (lf 483357) (lf 483357)) (node (lf 69825364451415) (lf 101165002031112) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326251) (lf 828759099868315690) (lf 3326251) (lf 3326251))) (node (node (lf 87046201075363972919820304) (lf 9150503889449974857772) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1026937276964839618) (lf 1035951068054077536) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16040911075) (lf 118753162035208) (lf 16040911075) (lf 16040911075)) (lf 3359079))) (node (node (node (lf 1155085) (lf 16107044875) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 136353804124246) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 1130494776270176282) (lf 6107603027) (lf 6107603027)) (node (lf 2056439) (lf 882806691967041556) (lf 2056439) (lf 2056439))) (node (node (lf 14161207443) (lf 918820094346887196) (lf 14161207443) (lf 14161207443)) (node (lf 1080969475564880044) (lf 8855446061760190873654) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8120901717) (lf 134702926594110) (lf 8120901717) (lf 8120901717)) (node (lf 3547567) (lf 882806692772347936) (lf 3547567) (lf 3547567))) (node (node (lf 18143888187405) (lf 112157300195368) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691372719) (lf 1080969472141819968) (lf 106115691372719) (lf 106115691372719)) (node (lf 8265145767599913156766) (lf 101165404733448) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3440961) (lf 972874282441506864) (lf 3440961) (lf 3440961))) (node (node (lf 2885984291) (lf 9150666019036560490540) (lf 2885984291) (lf 2885984291)) (node (lf 5973254153) (lf 138000118136840) (lf 5973254153) (lf 5973254153)) (node (lf 136355549855972) (lf 666609716033650700) (lf 136355549855972) (lf 136355549855972)) (lf 3408241)))) (node (node (node (node (lf 548899) (lf 3408255) (lf 548899) (lf 548899)) (node (lf 94569074278532) (lf 14630469690) (lf 94569074278532) (lf 94569074278532)) (node (lf 981897982156300426) (lf 1103472078054785036) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1957999) (lf 828755799320117260) (lf 1957999) (lf 1957999))) (node (node (lf 253963) (lf 119856096428122) (lf 253963) (lf 253963)) (node (lf 1062946280693907620) (lf 15435907174) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311307530389) (lf 1130525562998865952) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523800663) (lf 6272631657866327261206) (lf 8523800663) (lf 8523800663))) (node (node (lf 118209782145171) (lf 918828887084204072) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107859607) (lf 1008918473160097850) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224209946) (lf 1130534361507938372) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522841) (lf 7969786163542802956324) (lf 3522841) (lf 3522841))) (node (node (lf 2214846491) (lf 8456585256) (lf 2214846491) (lf 2214846491)) (node (lf 106115624206496) (lf 8855446078252865290324) (lf 106115624206496) (lf 106115624206496)) (node (lf 1859683) (lf 91264834125832) (lf 1859683) (lf 1859683)) (node (lf 3424597) (lf 882809985938522174) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483134469) (lf 11543085067) (lf 2483134469) (lf 2483134469)) (node (lf 127005875364007) (lf 131954281152576) (lf 127005875364007) (lf 127005875364007)) (node (lf 990904631520952460) (lf 1130493676355878932) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507192058063) (lf 7453160227091591118868) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1187857) (lf 100066027552796) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 1026920777309962294) (lf 11879702695) (lf 11879702695)) (node (lf 12618104419557713788950) (lf 1130500274633703462) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16712130777) (lf 1071957876451164182) (lf 16712130777) (lf 16712130777))) (node (node (lf 5972959241) (lf 15301640232) (lf 5972959241) (lf 5972959241)) (node (lf 136352328261814) (lf 1117015860944044090) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832804045) (lf 792710503452475400) (lf 14832804045) (lf 14832804045)) (node (lf 3260711) (lf 882806693175001126) (lf 3260711) (lf 3260711))) (node (node (lf 14966579355) (lf 864785690750566444) (lf 14966579355) (lf 14966579355)) (node (lf 6778626117) (lf 8855446081551400173658) (lf 6778626117) (lf 6778626117)) (node (lf 15369789637) (lf 118759604551688) (lf 15369789637) (lf 15369789637)) (lf 3375457))) (node (node (node (lf 139273) (lf 14630469643) (lf 139273) (lf 139273)) (node (lf 58827831894059) (lf 125358553464916) (lf 58827831894059) (lf 58827831894059)) (node (lf 1958095) (lf 1130496975025029142) (lf 1958095) (lf 1958095)) (node (lf 132507124990128) (lf 738671708118220820) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1543675923) (lf 8043600157037493141532) (lf 1543675923) (lf 1543675923)) (node (lf 91880723694654925561987088) (lf 8265060179407863906358) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5973401685) (lf 1130514568553513002) (lf 5973401685) (lf 5973401685)) (node (lf 3187075) (lf 101165405175834) (lf 3187075) (lf 3187075))) (node (node (lf 711654513434574986) (lf 131948912001064) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1423172670513840156) (lf 981890280339488832) (lf 1423172670513840156) (lf 1423172670513840156)) (node (lf 69825364418639) (lf 972858889278226440) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244337) (lf 101166478917674) (lf 3244337) (lf 3244337))) (node (node (lf 106113677893777) (lf 9150548925446248644652) (lf 106113677893777) (lf 106113677893777)) (node (lf 8412670172895966150788) (lf 1080987064327864416) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1958119) (lf 1071975465952673800) (lf 1958119) (lf 1958119)) (lf 3539303))) (node (node (node (lf 81000834017446539126980612) (lf 1032199) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 126458467762266) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916739) (lf 1130507970409906202) (lf 14295916739) (lf 14295916739)) (node (lf 2056419) (lf 1071957876316946452) (lf 2056419) (lf 2056419))) (node (node (lf 1220629) (lf 8265105201110486532124) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 1035927976967716918) (lf 3959873587) (lf 3959873587)) (node (lf 794713) (lf 16443179088) (lf 794713) (lf 794713)) (node (lf 3244301) (lf 1071957877122252832) (lf 3244301) (lf 3244301))) (node (node (lf 10477894764999764770828) (lf 1008922871206674472) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 105565935550622) (lf 8043744298613848326220) (lf 105565935550622) (lf 105565935550622)) (node (lf 1004422578034032798) (lf 747685501624123400) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3457353) (lf 104465953325118) (lf 3457353) (lf 3457353))) (node (node (lf 11208532131) (lf 105565330604086) (lf 11208532131) (lf 11208532131)) (node (lf 180325813190664) (lf 138001460477960) (lf 180325813190664) (lf 180325813190664)) (node (lf 16644964582) (lf 6051207673089068548108) (lf 16644964582) (lf 16644964582)) (lf 3506545)))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (node (lf 1026915284114751620) (lf 868410) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921869) (lf 1130500272888872972) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856929839) (lf 7969786150348663422988) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 81605370723245044590002182) (lf 123153758814215) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 16107044970) (lf 1433647) (lf 1433647)) (node (lf 121510599237781) (lf 1130500274499485732) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986667575) (lf 7969732112650693017622) (lf 7986667575) (lf 7986667575))) (node (node (lf 117659959222418) (lf 1035922479140667432) (lf 117659959222418) (lf 117659959222418)) (node (lf 100617327796375) (lf 116556688949306) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 1130534361910591562) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293467) (lf 972878685588357156) (lf 3293467) (lf 3293467))) (node (node (lf 2080595991) (lf 105564659515436) (lf 2080595991) (lf 2080595991)) (node (lf 1614019) (lf 1035944469642133588) (lf 1614019) (lf 1614019)) (node (lf 15504023779) (lf 101166478606344) (lf 15504023779) (lf 15504023779)) (node (lf 3359063) (lf 909834882237677636) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10000375941) (lf 94567328989228) (lf 10000375941) (lf 10000375941)) (node (lf 126456052433063) (lf 117661435084876) (lf 126456052433063) (lf 126456052433063)) (node (lf 1062970472097415308) (lf 134702523645972) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 131957436039342) (lf 6125012668180596998164) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 5435957261) (lf 116558702215196) (lf 5435957261) (lf 5435957261)) (node (lf 12819226795) (lf 100064014319670) (lf 12819226795) (lf 12819226795)) (node (lf 122610110881943) (lf 1130514568285077542) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056411) (lf 972859988790345750) (lf 2056411) (lf 2056411))) (node (node (lf 1269787) (lf 16643981352) (lf 1269787) (lf 1269787)) (node (lf 16644571321) (lf 136347495776314) (lf 16644571321) (lf 16644571321)) (node (lf 1826911) (lf 76971182751752) (lf 1826911) (lf 1826911)) (node (lf 3424553) (lf 999900283486847014) (lf 3424553) (lf 3424553))) (node (node (lf 8191210140627843104918) (lf 94565114003500) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042086981) (lf 8855473103149164445786) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676901) (lf 972881979022753800) (lf 15906676901) (lf 15906676901)) (lf 3490145))) (node (node (node (lf 106507) (lf 15033524320) (lf 106507) (lf 106507)) (node (lf 90068884532267570048622602) (lf 136353669906516) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6510223437) (lf 1130507970141470742) (lf 6510223437) (lf 6510223437)) (node (lf 811091) (lf 747678907372978196) (lf 811091) (lf 811091))) (node (node (lf 3422773267) (lf 954848888547131420) (lf 3422773267) (lf 3422773267)) (node (lf 106114751783085) (lf 8265096208204882935862) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769431) (lf 1130534359763107882) (lf 66526963769431) (lf 66526963769431)) (node (lf 3252619) (lf 6493992592248802672672) (lf 3252619) (lf 3252619))) (node (node (lf 981871590588432522) (lf 1026926274868150312) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 69823350956087) (lf 1026926275271098432) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025195735) (lf 747680004065902600) (lf 123710025195735) (lf 123710025195735)) (node (lf 3473719) (lf 7969903260431649685546) (lf 3473719) (lf 3473719))) (node (node (lf 864779649745649808) (lf 9150566939844758159404) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15503909071) (lf 137998104625160) (lf 15503909071) (lf 15503909071)) (node (lf 1892519) (lf 6051198665889813790732) (lf 1892519) (lf 1892519)) (lf 3457387))) (node (node (node (lf 112710479126669) (lf 105557411708939) (lf 112710479126669) (lf 112710479126669)) (node (lf 3020201997) (lf 14630764634) (lf 3020201997) (lf 3020201997)) (node (lf 14430134419) (lf 1130525562596212762) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 7969876226739257507860) (lf 1859763) (lf 1859763))) (node (node (lf 85771907383428) (lf 9150566931048665137180) (lf 85771907383428) (lf 85771907383428)) (node (lf 1499191) (lf 1116992771602710582) (lf 1499191) (lf 1499191)) (node (lf 136903762043093) (lf 134705074077790) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211535) (lf 972865486348484640) (lf 3211535) (lf 3211535))) (node (node (lf 86322065875085) (lf 1008923970718318632) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 981896877409255500) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315920) (lf 765702099425329160) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260747) (lf 107764488208452) (lf 3260747) (lf 3260747))) (node (node (lf 11476983971) (lf 119858981978166) (lf 11476983971) (lf 11476983971)) (node (lf 58829040083011) (lf 138002265882632) (lf 58829040083011) (lf 58829040083011)) (node (lf 1630363545429098570) (lf 6051225687487578062860) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3375481))))) (node (node (node (node (node (lf 548869) (lf 3506553) (lf 548869) (lf 548869)) (node (lf 8338730055520019054755) (lf 131953610063926) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291179273090748661770) (lf 138003608223752) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177957) (lf 6125039685380314759180) (lf 16175177957) (lf 16175177957))) (node (node (lf 112711552966797) (lf 9329000506) (lf 112711552966797) (lf 112711552966797)) (node (lf 95119232770189) (lf 136354475212896) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972254741) (lf 1130500274231050272) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007253) (lf 1071938082557263892) (lf 2007253) (lf 2007253))) (node (node (lf 116558702747780) (lf 1008892086894460956) (lf 116558702747780) (lf 116558702747780)) (node (lf 11437512784544503480342) (lf 1008911876090232890) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 136354006221012) (lf 1130514569895690302) (lf 136354006221012) (lf 136354006221012)) (node (lf 3162391) (lf 7969741127546529169444) (lf 3162391) (lf 3162391))) (node (node (lf 121506572181645) (lf 1026943867054456872) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691389105) (lf 9150611993433217990732) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025179297) (lf 909817289648668680) (lf 123710025179297) (lf 123710025179297)) (node (lf 3440973) (lf 972888582535184458) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1335443) (lf 94560953106443) (lf 1335443) (lf 1335443)) (node (lf 56628540153895) (lf 116561118134336) (lf 56628540153895) (lf 56628540153895)) (node (lf 1495237412451287052) (lf 134699570298892) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 61030076833871) (lf 8781623033578455236620) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1302667) (lf 864776894657396764) (lf 1302667) (lf 1302667)) (node (lf 3154468903) (lf 16644030584) (lf 3154468903) (lf 3154468903)) (node (lf 9002984002601856041108) (lf 1130514568150859812) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577781943) (lf 7969759134248457289750) (lf 16577781943) (lf 16577781943))) (node (node (lf 5972877333) (lf 475176) (lf 5972877333) (lf 5972877333)) (node (lf 9076653869361651925158) (lf 1035947767908483130) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305051) (lf 1130534362850115672) (lf 15101305051) (lf 15101305051)) (node (lf 3293473) (lf 8191327236412815376420) (lf 3293473) (lf 3293473))) (node (node (lf 6375858207) (lf 123156845821996) (lf 6375858207) (lf 6375858207)) (node (lf 1728707) (lf 1080980467258097748) (lf 1728707) (lf 1728707)) (node (lf 1035953273856082082) (lf 882802288551657480) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391835) (lf 8781623064364780814404) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221798021) (lf 12885426183) (lf 13221798021) (lf 13221798021)) (node (lf 26940786647049) (lf 13691076684) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989323) (lf 137998642053140) (lf 6375989323) (lf 6375989323)) (node (lf 202317723713616) (lf 828750302298767380) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 5436088337) (lf 126454307012636) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 8265006136212335362102) (lf 1450033) (lf 1450033)) (node (lf 14430134423) (lf 1130525563401519142) (lf 14430134423) (lf 14430134423)) (node (lf 1941725) (lf 720660608143589402) (lf 1941725) (lf 1941725))) (node (node (lf 85231410240267290920763402) (lf 954863182198259752) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11584834533905444192282) (lf 9150503900445091135552) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 69825498701903) (lf 738671705165299720) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244331) (lf 1071947978161913894) (lf 3244331) (lf 3244331))) (node (node (lf 53328528777233) (lf 8265060173910305767468) (lf 53328528777233) (lf 53328528777233)) (node (lf 117111747289221) (lf 1026943868799320160) (lf 117111747289221) (lf 117111747289221)) (node (lf 1612353545167495266) (lf 1071964470836232200) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 3457381))) (node (node (node (lf 1269899) (lf 868363) (lf 1269899) (lf 1269899)) (node (lf 94569476931722) (lf 126458199326806) (lf 94569476931722) (lf 94569476931722)) (node (lf 101553901350691461298487312) (lf 1130534358420930582) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007267) (lf 792714903646765076) (lf 2007267) (lf 2007267))) (node (node (lf 14161191059) (lf 9150449837458353291292) (lf 14161191059) (lf 14161191059)) (node (lf 132503030833297) (lf 8265123229802647207990) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510288981) (lf 1130522265537675312) (lf 6510288981) (lf 6510288981)) (node (lf 3449251) (lf 828753601639006240) (lf 3449251) (lf 3449251))) (node (node (lf 15944730714125) (lf 981896874993221672) (lf 15944730714125) (lf 15944730714125)) (node (lf 96114251527134608856825886) (lf 1080969471202246720) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 122610245099727) (lf 82468740972552) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277119) (lf 101166881570864) (lf 3277119) (lf 3277119))) (node (node (lf 1008911880453062800) (lf 1080958476085968940) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 126458200178882) (lf 134701180551176) (lf 126458200178882) (lf 126458200178882)) (node (lf 16711999717) (lf 7010429357724455305228) (lf 16711999717) (lf 16711999717)) (lf 3309935)))) (node (node (node (node (lf 286731) (lf 3416479) (lf 286731) (lf 286731)) (node (lf 10773348923200854310916) (lf 13690830906) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 120410282221763) (lf 1130485979237498892) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676909) (lf 828752500785184780) (lf 15906676909) (lf 15906676909))) (node (node (lf 7527046286980976582794) (lf 1026926274868150279) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130304007577741) (lf 131956697071716) (lf 130304007577741) (lf 130304007577741)) (node (lf 1531272257522401300) (lf 1130514567882424352) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8121147479) (lf 6051252714582900473878) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838921751) (lf 1116978477951549468) (lf 5838921751) (lf 5838921751)) (node (lf 105015777091751) (lf 1116998268757737530) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 1130534361105285182) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293463) (lf 8781415881189735350308) (lf 3293463) (lf 3293463))) (node (node (lf 990878240020267148) (lf 1080989262411497512) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 869299194036617376) (lf 1117004866230616140) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123709958095008) (lf 101166210138120) (lf 123709958095008) (lf 123709958095008)) (node (lf 3342673) (lf 999917876880851032) (lf 3342673) (lf 3342673)))) (node (node (node (lf 872488965) (lf 1138728) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952419553286) (lf 125357211287616) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121509793800333) (lf 1130485979774369812) (lf 121509793800333) (lf 121509793800333)) (node (lf 110621361578709332567638062) (lf 6493929535256949604372) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1695903) (lf 85770363011100) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 963870381587251254) (lf 7449468967) (lf 7449468967)) (node (lf 52232775720983) (lf 1130525563267301412) (lf 52232775720983) (lf 52232775720983)) (node (lf 25233924214) (lf 101165136740374) (lf 25233924214) (lf 25233924214))) (node (node (lf 2214764553) (lf 14362001448) (lf 2214764553) (lf 2214764553)) (node (lf 9076653868811560468630) (lf 119855223881786) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305045) (lf 720652908340805640) (lf 15101305045) (lf 15101305045)) (node (lf 3162407) (lf 828759099599880230) (lf 3162407) (lf 3162407))) (node (node (lf 14966595743) (lf 131952938975276) (lf 14966595743) (lf 14966595743)) (node (lf 5167947843) (lf 1008923972731666518) (lf 5167947843) (lf 5167947843)) (node (lf 1603336999258325028) (lf 107764488110088) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3277151) (lf 1071975465952673872) (lf 3277151) (lf 3277151)))) (node (node (node (lf 319495) (lf 14227767307) (lf 319495) (lf 319495)) (node (lf 1333091880732491784) (lf 117661971955796) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14966972619) (lf 1130491477466808342) (lf 14966972619) (lf 14966972619)) (node (lf 16175194349) (lf 6272631656766815633428) (lf 16175194349) (lf 16175194349))) (node (node (lf 11879587985) (lf 10470015004) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446957) (lf 864791192469504054) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798002144061571222) (lf 1130507971483648042) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1720444884563640382) (lf 828753601236353050) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 87421711769747) (lf 119852807700520) (lf 87421711769747) (lf 87421711769747)) (node (lf 532525) (lf 963875881829974080) (lf 532525) (lf 532525)) (node (lf 52232909938719) (lf 855765297221763080) (lf 52232909938719) (lf 52232909938719)) (node (lf 3522861) (lf 7453277332776530870314) (lf 3522861) (lf 3522861))) (node (node (lf 106113677910173) (lf 7896161321232462676012) (lf 106113677910173) (lf 106113677910173)) (node (lf 954875284410613892) (lf 1080987063388291168) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1892579) (lf 122052099571720) (lf 1892579) (lf 1892579)) (lf 3408231))) (node (node (node (lf 42334217805837) (lf 16107266160) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288703019) (lf 14362329174) (lf 3288703019) (lf 3288703019)) (node (lf 6107619411) (lf 1130496975293464602) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 101165002522644) (lf 2023651) (lf 2023651))) (node (node (lf 12013756563) (lf 7896161312436369653788) (lf 12013756563) (lf 12013756563)) (node (lf 1080961229026328720) (lf 9150593966940080570422) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 729173) (lf 138001461477438) (lf 729173) (lf 729173)) (node (lf 3383707) (lf 909828290536620064) (lf 3383707) (lf 3383707))) (node (node (lf 2214830101) (lf 1080976068271767592) (lf 2214830101) (lf 2214830101)) (node (lf 106115691372703) (lf 1116998269160849472) (lf 106115691372703) (lf 106115691372703)) (node (lf 1008928926708973726) (lf 84667764260872) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3547567) (lf 8191327243009885143088) (lf 3547567) (lf 3547567))) (node (node (lf 2886000675) (lf 1080958477025542188) (lf 2886000675) (lf 2886000675)) (node (lf 5973352457) (lf 138000520839176) (lf 5973352457) (lf 5973352457)) (node (lf 136355549855972) (lf 7969660049559096819724) (lf 136355549855972) (lf 136355549855972)) (lf 3441009)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355869642914) (lf 15033172026) (lf 125355869642914) (lf 125355869642914)) (node (lf 981897982089117834) (lf 1130493675819008012) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856929895) (lf 7453250294686092181516) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 253959) (lf 119855223881735) (lf 253959) (lf 253959)) (node (lf 1062946280693907596) (lf 131956831289446) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510330785989) (lf 1130534359092019232) (lf 121510330785989) (lf 121510330785989)) (node (lf 8523800631) (lf 6493992586751244533782) (lf 8523800631) (lf 8523800631))) (node (node (lf 118209782210711) (lf 981879282806915112) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669479) (lf 1117004865827602490) (lf 135802102669479) (lf 135802102669479)) (node (lf 1558295504352788506) (lf 138002265931850) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162395) (lf 855785095276511268) (lf 3162395) (lf 3162395))) (node (node (lf 2214846487) (lf 131949851967528) (lf 2214846487) (lf 2214846487)) (node (lf 106115221553312) (lf 9150593983432754987092) (lf 106115221553312) (lf 106115221553312)) (node (lf 6913040483) (lf 972868784883023880) (lf 6913040483) (lf 6913040483)) (node (lf 3473749) (lf 7969876249829001691198) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630618117) (lf 11543863340) (lf 4630618117) (lf 4630618117)) (node (lf 100067236438178) (lf 136352327729216) (lf 100067236438178) (lf 100067236438178)) (node (lf 1062962225558880396) (lf 1130494775867523092) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192058031) (lf 7969669061156398088212) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1140957193) (lf 10469457948) (lf 1140957193) (lf 1140957193)) (node (lf 12819243183) (lf 100062672142390) (lf 12819243183) (lf 12819243183)) (node (lf 14564384979) (lf 134702523793446) (lf 14564384979) (lf 14564384979)) (node (lf 16712130745) (lf 7969849206241004863510) (lf 16712130745) (lf 16712130745))) (node (node (lf 1261056275651919880) (lf 15435874344) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 136352328261814) (lf 123153758814266) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832803997) (lf 101164465094664) (lf 14832803997) (lf 14832803997)) (node (lf 3309863) (lf 909828290939273254) (lf 3309863) (lf 3309863))) (node (node (lf 12819095703) (lf 918828887084318764) (lf 12819095703) (lf 12819095703)) (node (lf 5167947781) (lf 1008926171754922074) (lf 5167947781) (lf 5167947781)) (node (lf 15369789605) (lf 122058139484168) (lf 15369789605) (lf 15369789605)) (lf 3408225))) (node (node (node (lf 2751602697) (lf 14630871130) (lf 2751602697) (lf 2751602697)) (node (lf 58827831861283) (lf 126458065109076) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040845519) (lf 1130500273559961622) (lf 16040845519) (lf 16040845519)) (node (lf 974947) (lf 7969732111551181389844) (lf 974947) (lf 974947))) (node (node (lf 1812111379) (lf 8264961085922410414108) (lf 1812111379) (lf 1812111379)) (node (lf 91882494582086001678942224) (lf 8412634131997808754742) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526426882133) (lf 138000118448170) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195139) (lf 972878684917268506) (lf 3195139) (lf 3195139))) (node (node (lf 8043492070650799079562) (lf 8456192040) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564735) (lf 8855446067257749012544) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424664121374) (lf 693636807732150280) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309873) (lf 972878685991010346) (lf 3309873) (lf 3309873))) (node (node (lf 123705863938193) (lf 8265123224305089069100) (lf 123705863938193) (lf 123705863938193)) (node (lf 1026937276964839556) (lf 1117015861346893920) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040911015) (lf 5534689831825006821388) (lf 16040911015) (lf 16040911015)) (lf 3359083))) (node (node (node (lf 86321394720901) (lf 1032203) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288703013) (lf 14630600794) (lf 3288703013) (lf 3288703013)) (node (lf 14295916691) (lf 1130514567479771162) (lf 14295916691) (lf 14295916691)) (node (lf 2056403) (lf 7969849205141493235732) (lf 2056403) (lf 2056403))) (node (node (lf 5704491029) (lf 963856090620674076) (lf 5704491029) (lf 5704491029)) (node (lf 12282388643) (lf 1080963973644107830) (lf 12282388643) (lf 12282388643)) (node (lf 8120967257) (lf 16845832272) (lf 8120967257) (lf 8120967257)) (node (lf 3260685) (lf 7969849211738563002400) (lf 3260685) (lf 3260685))) (node (node (lf 88521223397525) (lf 1026937269984591912) (lf 88521223397525) (lf 88521223397525)) (node (lf 105565935485086) (lf 8855401037858544992332) (lf 105565935485086) (lf 105565935485086)) (node (lf 1843297) (lf 792721498568917000) (lf 1843297) (lf 1843297)) (node (lf 3490121) (lf 972881985465417790) (lf 3490121) (lf 3490121))) (node (node (lf 11476967587) (lf 112162400469046) (lf 11476967587) (lf 11476967587)) (node (lf 1477229061658411016) (lf 134703328296968) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 16644964580) (lf 6272568601973985820684) (lf 16644964580) (lf 16644964580)) (lf 3359091)))) (node (node (node (node (lf 1597573) (lf 10469212171) (lf 1597573) (lf 1597573)) (node (lf 125355869642884) (lf 16107044922) (lf 125355869642884) (lf 125355869642884)) (node (lf 42336231399437) (lf 138001058463756) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574823) (lf 882806691430170636) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1187979) (lf 123153758814219) (lf 1187979) (lf 1187979)) (node (lf 3288719403) (lf 16643981418) (lf 3288719403) (lf 3288719403)) (node (lf 119311307415701) (lf 134702523777060) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130791) (lf 828753600967917590) (lf 16712130791) (lf 16712130791))) (node (node (lf 117659959279767) (lf 94565113888808) (lf 117659959279767) (lf 117659959279767)) (node (lf 105015642742935) (lf 981902372551442490) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029675162) (lf 138003205521488) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326235) (lf 7969849213937586257956) (lf 3326235) (lf 3326235))) (node (node (lf 4228112411) (lf 112161729380396) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 8855473099850629562452) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 882798990016725000) (lf 15369789635) (lf 15369789635)) (node (lf 3408215) (lf 7969903274725300846660) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11074117765) (lf 12214255627) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981531652258) (lf 119860458373196) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1695823) (lf 138001058529300) (lf 1695823) (lf 1695823)) (node (lf 1080995317645164718) (lf 693635711844433940) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 2214731785) (lf 117658213859356) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 7527136373262611120182) (lf 16040452267) (lf 16040452267)) (node (lf 16577667287) (lf 134701315129382) (lf 16577667287) (lf 16577667287)) (node (lf 2056429) (lf 8191327228716233981974) (lf 2056429) (lf 2056429))) (node (node (lf 50029725442067) (lf 1032232) (lf 50029725442067) (lf 50029725442067)) (node (lf 4228341803) (lf 8456585274) (lf 4228341803) (lf 4228341803)) (node (lf 53332690034775) (lf 972854491231649800) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457321) (lf 1071957877524906022) (lf 3457321) (lf 3457321))) (node (node (lf 1318945) (lf 7527136367765052981292) (lf 1318945) (lf 1318945)) (node (lf 117111747289283) (lf 1080983764853407834) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369543845) (lf 909834881834975240) (lf 15369543845) (lf 15369543845)) (lf 3514795))) (node (node (node (lf 221195) (lf 15301640203) (lf 221195) (lf 221195)) (node (lf 90068884532267569981440010) (lf 14228111444) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7583965261) (lf 1130514567211335702) (lf 7583965261) (lf 7583965261)) (node (lf 811059) (lf 7969741118750436147220) (lf 811059) (lf 811059))) (node (node (lf 5570256915) (lf 981870486714007580) (lf 5570256915) (lf 5570256915)) (node (lf 132503030849709) (lf 9150539923744552026166) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510288983) (lf 138001058758704) (lf 6510288983) (lf 6510288983)) (node (lf 3285391) (lf 828752502127362080) (lf 3285391) (lf 3285391))) (node (node (lf 1286173) (lf 105560230330408) (lf 1286173) (lf 1286173)) (node (lf 69823216705591) (lf 8855464081656258527296) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025195727) (lf 792716001010696200) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522871) (lf 972870983906623530) (lf 3522871) (lf 3522871))) (node (node (lf 1008894837821505680) (lf 8855446056262632734764) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14362984642) (lf 137998641561608) (lf 14362984642) (lf 14362984642)) (node (lf 15504007335) (lf 6124985642184786214924) (lf 15504007335) (lf 15504007335)) (lf 3506539))) (node (node (node (lf 112711552868493) (lf 119852807700491) (lf 112711552868493) (lf 112711552868493)) (node (lf 11068262641749675245580) (lf 125359358771296) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14698569923) (lf 1130534358689366042) (lf 14698569923) (lf 14698569923)) (node (lf 1728691) (lf 909808493958610964) (lf 1728691) (lf 1728691))) (node (node (lf 954848892909928580) (lf 981870489130188828) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638307581975) (lf 918839882200645690) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930391) (lf 138003608961118) (lf 136904298930391) (lf 136904298930391)) (node (lf 3244303) (lf 8191327234213792120864) (lf 3244303) (lf 3244303))) (node (node (lf 121506572230797) (lf 1008926169741606952) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362592305) (lf 8486511192379956658252) (lf 4362592305) (lf 4362592305)) (node (lf 1585320401457315872) (lf 792723697592205320) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293515) (lf 972885284000301124) (lf 3293515) (lf 3293515))) (node (node (lf 12013854883) (lf 123157516910646) (lf 12013854883) (lf 12013854883)) (node (lf 58829979623499) (lf 16442327048) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545429098538) (lf 6125012663782550487052) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3408249))))) (node (node (node (node (node (lf 286727) (lf 3539321) (lf 286727) (lf 286727)) (node (lf 1351717) (lf 136351656640566) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385855918090) (lf 138004682096648) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175177933) (lf 828750301761896460) (lf 16175177933) (lf 16175177933))) (node (node (lf 6346382602072256233604) (lf 131948912001035) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739125901) (lf 15033417824) (lf 130303739125901) (lf 130303739125901)) (node (lf 1531272257522516036) (lf 134702523744288) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2023543) (lf 8191327227616722354196) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 1116978477548781596) (lf 1237015) (lf 1237015)) (node (lf 105015777091763) (lf 1026926274868150330) (lf 105015777091763) (lf 105015777091763)) (node (lf 136354476007638) (lf 138001460625470) (lf 136354476007638) (lf 136354476007638)) (node (lf 3211543) (lf 828755800930730020) (lf 3211543) (lf 3211543))) (node (node (lf 720662262378037388) (lf 123152416636968) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691389089) (lf 8855473095452583051340) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709890961569) (lf 90165322481672) (lf 123709890961569) (lf 123709890961569)) (node (lf 3457357) (lf 118759604551760) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597587) (lf 94567328481320) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 117660629778496) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1495239061920055308) (lf 137998105182220) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 69826438324303) (lf 5903633724897170210836) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1433739) (lf 954848888546983964) (lf 1433739) (lf 1433739)) (node (lf 4228243499) (lf 864791188308705334) (lf 4228243499) (lf 4228243499)) (node (lf 9003002017000365523092) (lf 134701180911652) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577650871) (lf 7969786155846221561878) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214780937) (lf 12885426216) (lf 2214780937) (lf 2214780937)) (node (lf 9076653869361651925142) (lf 119853881704506) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853205) (lf 1130534363252768862) (lf 14832853205) (lf 14832853205)) (node (lf 3178789) (lf 8781623046772594769956) (lf 3178789) (lf 3178789))) (node (node (lf 10805829787) (lf 125355869110316) (lf 10805829787) (lf 10805829787)) (node (lf 1859779) (lf 1117009264277127252) (lf 1859779) (lf 1859779)) (node (lf 1876069) (lf 96762392346632) (lf 1876069) (lf 1876069)) (node (lf 3440987) (lf 8191327257303536304202) (lf 3440987) (lf 3440987)))) (node (node (node (lf 882795696851353733) (lf 12885426187) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1333091880732508196) (lf 131955086458956) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 7449731147) (lf 1130525562193559572) (lf 7449731147) (lf 7449731147)) (node (lf 202317723713584) (lf 720657309608706068) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 5436219409) (lf 10469851164) (lf 5436219409) (lf 5436219409)) (node (lf 62125695688745) (lf 8412580088802280210486) (lf 62125695688745) (lf 62125695688745)) (node (lf 16577716439) (lf 1130534359494672422) (lf 16577716439) (lf 16577716439)) (node (lf 137455329968348) (lf 7969714100451206758426) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 85232590831888008332066826) (lf 100064014286888) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 532539) (lf 918839885556187200) (lf 532539) (lf 532539)) (node (lf 69825498701855) (lf 747678904554258440) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260715) (lf 8191327237512327004198) (lf 3260715) (lf 3260715))) (node (node (lf 4362346513) (lf 8412634126500250615852) (lf 4362346513) (lf 4362346513)) (node (lf 125907840311429) (lf 1035951066711900256) (lf 125907840311429) (lf 125907840311429)) (node (lf 13208400242012121219110) (lf 111056043720712) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3506533))) (node (node (node (lf 1400971) (lf 1138794) (lf 1400971) (lf 1400971)) (node (lf 95668988559498) (lf 14362165334) (lf 95668988559498) (lf 95668988559498)) (node (lf 1728595) (lf 1130491477735243802) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 7969786154746709934100) (lf 2007251) (lf 2007251))) (node (node (lf 10403111059) (lf 8265060165114212745244) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607889) (lf 981884781439172662) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526963769429) (lf 1130525564072607792) (lf 66526963769429) (lf 66526963769429)) (node (lf 3482023) (lf 7969741125347505913888) (lf 3482023) (lf 3482023))) (node (node (lf 1946378261) (lf 1008918473160097832) (lf 1946378261) (lf 1946378261)) (node (lf 96114251527134608588390430) (lf 1116998268758081600) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 122610245099679) (lf 972859988789870600) (lf 122610245099679) (lf 122610245099679)) (node (lf 3309887) (lf 882802289357127728) (lf 3309887) (lf 3309887))) (node (node (lf 1335331) (lf 1116987273641803820) (lf 1335331) (lf 1335331)) (node (lf 5973352517) (lf 137999715434504) (lf 5973352517) (lf 5973352517)) (node (lf 16712081639) (lf 7231790286609372577804) (lf 16712081639) (lf 16712081639)) (lf 3342703)))) (node (node (node (node (lf 286739) (lf 3359103) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 14227767354) (lf 125905692565667) (lf 125905692565667)) (node (lf 8043708269824413548682) (lf 1130488178260787212) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906480301) (lf 7969732107153134878732) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046286980775231620) (lf 105561572507659) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130303739076749) (lf 136354743648356) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510599237843) (lf 137999447359520) (lf 121510599237843) (lf 121510599237843)) (node (lf 8121147447) (lf 828750302432985110) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517546408279781031942) (lf 11543085096) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091735) (lf 105561572507706) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558297154224275530) (lf 134703328395332) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3424537) (lf 828759099465662500) (lf 3424537) (lf 3424537))) (node (node (lf 990879889489035404) (lf 126450951569448) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 106115624272048) (lf 8265105231896812109908) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709958062240) (lf 855775192826560520) (lf 123709958062240) (lf 123709958062240)) (node (lf 3375445) (lf 1071975470918910040) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2483101701) (lf 126453166161960) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 126456722931776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886822541) (lf 1130488178797658132) (lf 130305886822541) (lf 130305886822541)) (node (lf 110621361578709332299202606) (lf 828744804740546580) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1695919) (lf 94568469331996) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 981884780365168694) (lf 7449600047) (lf 7449600047)) (node (lf 12618104422856315822162) (lf 1130534359360454692) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 206716307161176) (lf 972878684648833046) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5972959253) (lf 14630469672) (lf 5972959253) (lf 5972959253)) (node (lf 136902151184567) (lf 1035951066443415610) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305037) (lf 738667307118723080) (lf 15101305037) (lf 15101305037)) (node (lf 3211559) (lf 7969786164642314584102) (lf 3211559) (lf 3211559))) (node (node (lf 10671579287) (lf 136350985551916) (lf 10671579287) (lf 10671579287)) (node (lf 5704818755) (lf 117656200757334) (lf 5704818755) (lf 5704818755)) (node (lf 1603336999258325028) (lf 111063023042568) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3318163))) (node (node (node (lf 1140924421) (lf 14228217940) (lf 1140924421) (lf 1140924421)) (node (lf 1400875) (lf 119860995244116) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 1130493676490096662) (lf 16040714443) (lf 16040714443)) (node (lf 16175194289) (lf 6493992585651732906004) (lf 16175194289) (lf 16175194289))) (node (node (lf 96767761850508) (lf 7084369465202851627036) (lf 96767761850508) (lf 96767761850508)) (node (lf 62126769446953) (lf 7822338321638029361206) (lf 62126769446953) (lf 62126769446953)) (node (lf 1777753) (lf 1103489672254357546) (lf 1777753) (lf 1777753)) (node (lf 1720444884563509310) (lf 7969759136447480545306) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 120407194837147) (lf 126450682773544) (lf 120407194837147) (lf 120407194837147)) (node (lf 532509) (lf 981890278997311552) (lf 532509) (lf 532509)) (node (lf 69825364451407) (lf 882786895388639240) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178801) (lf 792726998274670634) (lf 3178801) (lf 3178801))) (node (node (lf 123705863954589) (lf 8265096202707324796972) (lf 123705863954589) (lf 123705863954589)) (node (lf 1026932878448541828) (lf 123153758896224) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15504007335) (lf 130849266335752) (lf 15504007335) (lf 15504007335)) (lf 3424615))) (node (node (node (lf 80999653353768227677749252) (lf 16643981323) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 123159932829786) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430150867) (lf 1130500273828397082) (lf 14430150867) (lf 14430150867)) (node (lf 2023635) (lf 972878684514615316) (lf 2023635) (lf 2023635))) (node (node (lf 14161240211) (lf 8043735265026314502172) (lf 14161240211) (lf 14161240211)) (node (lf 1080969475564880016) (lf 1008906380545622070) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 8120901717) (lf 134703329247300) (lf 8120901717) (lf 8120901717)) (node (lf 3178765) (lf 101165807829024) (lf 3178765) (lf 3178765))) (node (node (lf 2214830093) (lf 1117004865827602472) (lf 2214830093) (lf 2214830093)) (node (lf 864796144030826654) (lf 8855392030659290234956) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926708908190) (lf 972862187813158920) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408201) (lf 8781623053369664536624) (lf 3408201) (lf 3408201))) (node (node (lf 3422871587) (lf 1116987274044571692) (lf 3422871587) (lf 3422871587)) (node (lf 180325813190724) (lf 16443179016) (lf 180325813190724) (lf 180325813190724)) (node (lf 16108011748) (lf 8191020978444014092300) (lf 16108011748) (lf 16108011748)) (lf 3457393)))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 1138821) (lf 1138821)) (node (lf 1026915284114751620) (lf 15301640250) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 1130494775330652172) (lf 1679437) (lf 1679437)) (node (lf 69826572574827) (lf 7969759128750899150860) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 385055) (lf 119856096591962) (lf 385055) (lf 385055)) (node (lf 1062944631225090188) (lf 136354877866086) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 117112149942421) (lf 1130494776941264932) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798679) (lf 828752501456273430) (lf 7986798679) (lf 7986798679))) (node (node (lf 100066162565266) (lf 1008900880973791272) (lf 100066162565266) (lf 100066162565266)) (node (lf 135802102669463) (lf 112158642372666) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245066907) (lf 1130522267282505802) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195163) (lf 882806693040783396) (lf 3195163) (lf 3195163))) (node (node (lf 4228128799) (lf 100067101294636) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 8855464092651374805076) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 1071947978161569800) (lf 7181475939) (lf 7181475939)) (node (lf 3490133) (lf 972881979022901310) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630683653) (lf 981879282806915079) (lf 4630683653) (lf 4630683653)) (node (lf 126455515504802) (lf 12885934144) (lf 126455515504802) (lf 126455515504802)) (node (lf 1062970472097464460) (lf 1130496974890811412) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 131957436235982) (lf 8781325800401094754324) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 2214731789) (lf 105563585773596) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 1080963973643714614) (lf 16040468655) (lf 16040468655)) (node (lf 119311441748119) (lf 138001058676774) (lf 119311441748119) (lf 119311441748119)) (node (lf 16711884985) (lf 7969876227838769135638) (lf 16711884985) (lf 16711884985))) (node (node (lf 1261056276323024904) (lf 868392) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 16644513974) (lf 125352782102586) (lf 16644513974) (lf 16644513974)) (node (lf 14832738461) (lf 882782497342062600) (lf 14832738461) (lf 14832738461)) (node (lf 3375401) (lf 101166210482214) (lf 3375401) (lf 3375401))) (node (node (lf 14966579351) (lf 954857684640153644) (lf 14966579351) (lf 14966579351)) (node (lf 6778691653) (lf 1026940570264436826) (lf 6778691653) (lf 6778691653)) (node (lf 125909316706469) (lf 130854232637448) (lf 125909316706469) (lf 125909316706469)) (lf 3440993))) (node (node (node (lf 335881) (lf 15033171975) (lf 335881) (lf 335881)) (node (lf 90067113590792198824411146) (lf 14227947604) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6510223439) (lf 134702523662358) (lf 6510223439) (lf 6510223439)) (node (lf 974931) (lf 6494001592850987663380) (lf 974931) (lf 974931))) (node (node (lf 1812127763) (lf 819740901202378780) (lf 1812127763) (lf 1812127763)) (node (lf 91882494649641645491191824) (lf 8855355989767643299894) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5973401685) (lf 1130522265135022122) (lf 5973401685) (lf 5973401685)) (node (lf 3219847) (lf 8781623041275036631066) (lf 3219847) (lf 3219847))) (node (node (lf 981871590655615114) (lf 981890277923356712) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 35738356244535) (lf 9150593972437638709312) (lf 35738356244535) (lf 35738356244535)) (node (lf 105785658228184424395685918) (lf 720658405899026440) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3359031) (lf 882798990822244394) (lf 3359031) (lf 3359031))) (node (node (lf 123708011454621) (lf 981879283881033772) (lf 123708011454621) (lf 123708011454621)) (node (lf 15503843523) (lf 136347898544234) (lf 15503843523) (lf 15503843523)) (node (lf 2023655) (lf 5682263784414951669772) (lf 2023655) (lf 2023655)) (lf 3391851))) (node (node (node (lf 95117487743109) (lf 864791188308672523) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055082509) (lf 131956025983066) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698602707) (lf 137999044706330) (lf 14698602707) (lf 14698602707)) (node (lf 2056371) (lf 7453367392674450538516) (lf 2056371) (lf 2056371))) (node (node (lf 117108525670547) (lf 8265123215508996046876) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388627) (lf 100064014712886) (lf 12282388627) (lf 12282388627)) (node (lf 991321) (lf 134704671424600) (lf 991321) (lf 991321)) (node (lf 3293453) (lf 7969876233336327274528) (lf 3293453) (lf 3293453))) (node (node (lf 88521223397517) (lf 116556688949288) (lf 88521223397517) (lf 88521223397517)) (node (lf 864796144030826654) (lf 8265123241897275113548) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690018385) (lf 101165807435784) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162443) (lf 1071961177267748926) (lf 3162443) (lf 3162443))) (node (node (lf 12013838499) (lf 116560447045686) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 138001863180296) (lf 1663051) (lf 1663051)) (node (lf 61030076604459) (lf 6493929530858903093260) (lf 61030076604459) (lf 61030076604459)) (lf 3391859)))) (node (node (node (node (lf 1204363) (lf 10470121500) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 16643981370) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 1130507969470382092) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574799) (lf 909828289194442764) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1302673) (lf 8456585227) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 1032298) (lf 3288719399) (lf 3288719399)) (node (lf 121510330671253) (lf 138001058660388) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130775) (lf 7969741119849947774998) (lf 16712130775) (lf 16712130775))) (node (node (lf 963870386419851410) (lf 1116987273641295912) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 135802505322663) (lf 117654858416186) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956933029609626) (lf 138003608223824) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3391773) (lf 882795692287361060) (lf 3391773) (lf 3391773))) (node (node (lf 6375596059) (lf 116559775957036) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 1035944470984310868) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 972870983906312200) (lf 15369789603) (lf 15369789603)) (node (lf 3424599) (lf 972885277557784644) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221601413) (lf 12214951990) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663461) (lf 123158993305676) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465227) (lf 1130507970007253012) (lf 5436465227) (lf 5436465227)) (node (lf 131407076245678) (lf 7969687075554907602964) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 3288473609) (lf 119857237147676) (lf 3288473609) (lf 3288473609)) (node (lf 12819226791) (lf 7822284278442500816950) (lf 12819226791) (lf 12819226791)) (node (lf 14564384919) (lf 137999850012710) (lf 14564384919) (lf 14564384919)) (node (lf 2056413) (lf 8781623039076013375510) (lf 2056413) (lf 2056413))) (node (node (lf 50031738724379) (lf 100059450884136) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341787) (lf 131949851967546) (lf 4228341787) (lf 4228341787)) (node (lf 53332690034767) (lf 675621309442588680) (lf 53332690034767) (lf 53332690034767)) (node (lf 3522857) (lf 882796791798988838) (lf 3522857) (lf 3522857))) (node (node (lf 53328528793629) (lf 8412580083304722071596) (lf 53328528793629) (lf 53328528793629)) (node (lf 125907840311491) (lf 119855224012890) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307497435301) (lf 107757508788232) (lf 130307497435301) (lf 130307497435301)) (lf 3375461))) (node (node (node (lf 352267) (lf 15301959780) (lf 352267) (lf 352267)) (node (lf 783720904639398026) (lf 119861129461846) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436448785) (lf 137998776270870) (lf 5436448785) (lf 5436448785)) (node (lf 1666396739890462770) (lf 6494019607249497178132) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10134659219) (lf 7822284264148849655836) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607919) (lf 954863185017077814) (lf 132504104607919) (lf 132504104607919)) (node (lf 8120901719) (lf 1130507971886301232) (lf 8120901719) (lf 8120901719)) (node (lf 3293443) (lf 7231862355198526914592) (lf 3293443) (lf 3293443))) (node (node (lf 18143888236565) (lf 1080969471201902632) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823216672815) (lf 1026926276613275712) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025195679) (lf 101165136265224) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391803) (lf 8191327239711350259754) (lf 3391803) (lf 3391803))) (node (node (lf 1008911880453079196) (lf 9150593961442522431532) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15436726466) (lf 137998775795720) (lf 15436726466) (lf 15436726466)) (node (lf 16040911015) (lf 6272559594774731063308) (lf 16040911015) (lf 16040911015)) (lf 3539307))) (node (node (node (lf 95118293049477) (lf 119856096297018) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292645) (lf 126458870415456) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569875) (lf 1130493677161185312) (lf 14698569875) (lf 14698569875)) (node (lf 9224480056518695862450) (lf 7969903248337021779988) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 116558702747794) (lf 8486511165991677591580) (lf 116558702747794) (lf 116558702747794)) (node (lf 11437260579116744491030) (lf 954868679756480570) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 136904298930389) (lf 134706147819630) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260687) (lf 6272640672762163413028) (lf 3260687) (lf 3260687))) (node (node (lf 88521223348365) (lf 119853881704488) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362592289) (lf 9150593979034708475980) (lf 4362592289) (lf 4362592289)) (node (lf 12986944728738332016672) (lf 101166075904008) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3342667) (lf 999906881764573252) (lf 3342667) (lf 3342667))) (node (node (lf 15235080355) (lf 125356540198966) (lf 15235080355) (lf 15235080355)) (node (lf 58829979639883) (lf 16844980232) (lf 58829979639883) (lf 58829979639883)) (node (lf 1630363545428901930) (lf 693631313797922828) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p38486 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x301c385812706e542fe1699001044d41de10e90bb215e325485f81b520ee319285fc21d21760ad48518374a17b202c38b50bb8d7a42e614a829900ce0aec85a5083843a1af404e809f01420dd41709083052a42de14c90b583ea099a841c21d013e02841ba82e119d20dec83980a3013a09a435d807d0192104c6908c95072a301c68d908f061a01240308cc7053e090c84150b383561aec2b98569015e075c1ba50b18e2e1dee40586fa8dbb051c38b87190dae1b7437d877b0136002420150af83560ad41c48374843b087468050ad8e321f8c3bd50ab8d7642a60328156a0fb41f40b08063185542061b88379056a0e5210ec21d2122420284ec09f05d142460d5838706e9420610e8c95180e42040da9078a1030de41879079824e319241cc1b120e10876055821d06e20e1c64a8c070e1704b40938c4918ca094e06f8116843b0284053909319b6087415a8ce904d632bc1378c2b007a021c1878c6504a605fc83c46638e161f8c3994253a122312210ed0811a020e14674821d04a6198c10a8caf047e331c41c830d06f1420610e883906e9087684e821c9073094c33182bf056a331c674823f042a32ba10ec6bb107220dc10e909319b6027c0dc81b5036206ac6938c6518fa035c840891ea14f3254852c3871a01428e1c28d00a127019c8494fed80d23fb2850c6e10e69427635d909c84a71aec48a8253213b06e40d88d2718fa0956286891e84a7247448888272126336c12982550cc6269c2cb8823104a1aec48a8921043a0d5484e837106ea0bec15f82b5198e33a411387310db61bf4850809b017e301a850c9e307fe1b442fd909f90261f5e40687d6a13b34041bd891d1222209c8498cdb04a6208c412821d070a33a484dd0831a4142661878116a12f1cd404d86e10e01422635d9088a1270aec131421da11e32548498c7d0336319484a8d00842b085400d821ca12b0c3c1c38370a127423c64a81910d7601940ab815b02ea039c6248c652123048c603508f83221aec0c9819518fa3194846c0652111025604b8095211707b4113437386e63192844c0e702b5421e169908581361d3c40486f8a1071aec06382d30e9e1b4c37c809b087e247a840cc7d192a41f44f1805d0d7614344eb89b904a6051c38b86d70df6026c83fc0c51a4141f60ae815f02c23124615907b8076021a4f1c6bb088a247e8048d1a8cc7278c1aa8663057e0ad46638ce913d6247c7e189208cc7198c1bc81b50356319483ccc9520ef049c603507593de32ba839c09f01420de2835c2bf13df07cc11a49e38cc6278a4f5c243180d278e1b88d010d6e0e1c6928c950266301a331c9e30cc61adc68049e783e608da3f7c8170c8e1b9e37387ee93c7278c6038057123d278e33184cf06aa1b944908057180d274e1ca83748dcb1a2482886cc8cc741ac33186e513cd198e33586630d7217941878d251a420f9c68987d5873641a2376c01d0052084a372d06b13de1bb44f585e313c61a442cc87d5102a1b943e785c48fab27bc1aa86cc8ddb1aec83589db13de0d5433a866b20e619143f486ed0faa203c36886cd0a76152c32a89d30bf6133428681b5022641c463e50739a4a0fb460350718d7641be032815aa0db1334228856ca0d713dc6924fc38d123f0a834c6750cd60f7c1f084510999419e1ef84510b1141961868d0086e70c3c680437186e602ac1b85063858618fc830c0ad06e9417e278846320391bae375875ca0bb1a1427d86b8a0b707f40ff867ea05314dc814505989121e5c35786e98dd22012828d051101d415e0e1857ca0ab1a2c35550538d121b3a828c6ed0ff61aba827c697095d41363508681065e1ae2825c6890d5d41267f9802a8f271e4c24449e1859e2782823c6950d9d41164088756a08715ec820c791101a1ed281fc46d0a2140f62358488a0770434181479390021e4a388c6e90e2140e602b84e11acd40de1c283870ca61b1435b85908f4720443d15035819a0ba2819c1d70b2140c63728759060540be3c7879b90221e6a816c2e705be02c2326c64d0d8d40ae01280270b4940a60e9807b0315409e34d84dd204b0434258425f8576097a811c2b904c14086299860b078610c280fc6cb0c8a203c40887e8a03b1aac80dc57b20331ffc40087b6a02f134c80ac469090d404e00c80270799404626484c301e1403e29681df03ba06ac1c7500d81c603ea805c3a31fb14026034844b07461052803c0df01f5401607d80250431400e16a90018e5a20243a74fff814602b40ee4ffd87be1a8c1ee4ffb88963fe61ef8ff78b9a175c33f4ff5815200aa7f9c1f703f219fa7f8c44b07b93fbe0348c051fdb113420a4feb8d6e14227f4c45501613f9e29784369fcb19b433c84cc9fc710fc2324fe1835207720f2c52f0875077e0f2809f03bd3f7e30786c69fbb17d42f7869d0d713f6e066838b05dd18f615b863c9fb301a4225840e9faf2fec2868c049fab06b40ee85830d8d15b61cd83de8ad315b405685689fa719d43338fd18a6e1b1a7e7c3fd0bfd3f3635685ab1f971ff43e0c80d0f813f2629786c69f8f0ff428a4fc581ca03bc0c44fc38d5a1b343fd8fc19022203a7dfc68d09c61aba7dec0ef02a93eee27886b09f7311cc23a802a9f6f186430d809a9f6b07ec15c823c9f6714f47d8c46d0a1d3ebe26c845b07dd2dfe22e846316fd) (ReplayFast.packedGroup 6 0x1bc2886d08505a9442e17d908aa2131aec4585107897e1622882cfc10f7d440e86e8d1ea203187430a8bbea1ff00f404350fd80be01340f690e504b243ee39790f990161d0a870d0e10e6143de0eb8394a1eb013487250dd88a24372879ccbb17f6439405f9002a1e3064c0b0809b00e243be37c88090ddd43b605c827705a91b8e04d86e30e0543ae37e809aa1d306d441d837506f20dec17d82d90e9e1b4c37c872d013608b40a08c6aa1cf079c13350e583da08a286fc6770cd60ca41ca8370a1bb1aec85650dba0e20aec863c02504cd431615d826699bb0bec66e8370a183429464250ad899215ca66ec38719b9422635d84472012338241dc06521111c1602f826f0172435a1b9c3732176424c10e87051076332a60ec0d101ae20e4636483b843a0dcc382883b072a0dc418e90da9163402463a483b916208741b9870521760afc0d5837506f20c7441d8c1c93232644128895293db437404d483b98b209bc154805f2182066c41d49dda1be27662218bfe9077012c05c826f06f60aa402f883b13b202c421e90ac93b31af435d80a303b2194c67a856f0c8633f44f689d90a82277241dc069107617dc67850c186f631c483890ab003200940ae8213193e02e401990c1214701bc1698b638de2263e4058750916308741b98cdd0e0b42ec84982bf0d7e1aec186909106e20de411a837b014a02b40c881b9036200a40f381f303161054382898f190a31bc60d8c9b1992339c67081610a1a09cc458498f809620dc4c790c504d609bc60a498f8096329486390a2906f1afc0c586bb183232646368c8319a6336413b81610a1a22c2382c1b5014a424c4c78c5286e70afc1b981f3106e1c140da81ab21b5257e5b58b650c462d8a4aec95d12c2185c4af50e38e1243863fc86fca1b731645f8812719111c1615f89d306e6018c853821d06ea0de4058837b072a0c74852870504d2434486d8cdd054610f462c804b21c202fc856c09b0df21b4c3a790ad05ad4386025843d21bf0a8c8618bff0136190c86ec70105ae1d563708754a1b731640cd8c70a1b3436463d81a3189543660cd819f18c5435e15186bb05a6421c3a7800700961b4c62987412012096486ac5f718b9434602e805f18d9430e06380bf17fd1c160f9803d04250dce15f8063214e08741b9837506f20dec186831d13a60e5405890a521861c146658c5919ba31c4154819b21a1434e31189a8a1a3017421e804b210e031c67a50cf98de066c62a50cd98da066c629470599ba1c1464f50c980c605fc83d470584d6332a36ec8090e090dce1b982bf036a06ac86486dd046a0c3486050c9989e31fc0938be68dbb06ac0da86dd190a31540938bec8dbb087415f8063214e0dcc36e81ab036a06e40c8826b106e4324865c0c3018e323a864c2a900be43243a786d30df2316467e804b0892026a864c2a905aa42b63218cf4a0ef0afc41bc30d04691b7615f8235061a332a1b9c6bd057e018c8538293043a1aec00d8025005220e441b90c3013e02b40c881b90356022c0438415082e05741b981b50db90dce012883903ce1af415f90a70526017c154907700960dcc8638c6f19ce338406b84490a1a17dc20390ad028d1c663f18718a18f09141358bfb218b0aa402f86bb088e17dc4eb82590e861b5c37d809b0186319c2868c9286e7326c6348c7f195a329406b80c306e5430e15f8379061a327c860ccdd048a2fc283bc6bd057e429c149898f06f20c3418e8c58931f009441c80290d7602b40dc81b5082a31546278c4b18ba318c13585f70a1a275a36ec6dd18a520de35e82bf00c6429c149821d106e0c34118891b131e253c66549d3813e03244e9498f8d7a263c4c9861d0ca626424a7c25112aa188c4a7491b923a2484311891a906f009441c802900361af415f8063214e0a4c35d837120e60de41bd808b010e02b40c881b9036a06ac20b815d082a41dc62a8c53189a318c6278c4b18ba0a8c02f80c3089214341358837210d41de35e829300961b7483b90a38552017c6708ca5191a346413580c30892421a83bc5f7123a0d244a846dd990633246368cd919a6030c151805d01ae0dce224850d0db9087635e821d20ee018c1b99065057e428c14990a783f6099a851d0651a02423e1c2830d06e141961b98caf198e41941208c06a0cb0dcc6578cc703d2013410e82690d7a419404880970322423c64a90af19d20a4c15d837906ea420e17d837b217d41fe80082d2a0cb0dcc6578cc703d2013483b8063210608748328ce9056a0a0466d805f054a41fc851837905f6089c39887f90dfa02c421e809aa147087483b828119b60a9402f804d0372349c4f1809b0dfa1b6c398908b05f6428a83fd06519d242bc83f8c94a147428c1b8506586e632bc66381e920ee018c10e82690d7a0b1414982bb04ce009441c8c7d00ba41944f580c3192a42446805065857641dc0319083087a278c05881b91a4d27ae14f804d0136421c37e837b0db60dc439882fb044d0dce83b821d04d20a141448cdb19d2017c14e8373032206e40da81ab1a4e319464a89e30096030c04d86fd0db61cc48328cc713d6421c845837b05f60dc2832c2bf03e6419411a470b857e0ca21b9c70b20ee301c1b98c952106429c0ed817f18923404091830f18c9429e1b990a6a14b05dc855470b86e63254852837086e7)) (q (ReplayFast.packedGroup 6 0x20e41bc802500320c345f48213048a325a0a6c0e11071025604f80a520f5024e04a80930586424484990cb029a006441c90d113d2257c412824311f22f8c5ef804113af04845ee414d829a275c4f4c1b52131275e849814d1072434404982c32122432c04a829f009a257c412824317c62f7c0948c030d6e0cec1bd85d30c7218fc320843d13d9257e5f588378db6320a412c2c3053e01340f689eb087a18fc31d85c30c82400c872414d81260b0c84890cb012a0a7c10f804d21261aec012801f004e209404f80ad037218fc31d84150b8619040a681b1010e434410988f9106e1aec48a891d221a0ffc879414d803e009c35d80ad082a009414f821f009a0534868821311f2245448e910d07fe257a412c027003e009404982c32122432c04a829f043e013484986bb06ea0dec10988f9122a24744129087087a0ffc31f863b082a170c320895fa1e6334a04ac0930586424414f909303220244579837906ea0bec187837b183a41c40128019042623e483f8094923732340ca8c5c8127253c0498191053e013484986bb1236275c48e89bb13d2090c47c81410aa22fac5f081ed20e209640128019004e03440708745042e3fbc5ee87f90b7a2fec36c8bf7073200dc00a491b929e064410e829f043e013484986bb12be2bcc2fb8af5183a41c40128019042623e448d4c1da226312c0c98c4c95eb0874849894f12be2bcc2fb81910d760c3c41d8379015e44240cf8193215a324a579c1911906064c0ca8c6d1076314a4afc94f0126024410e9093212a424405380af12be43345f582432229257e14f821f009a1aec2fb895f0486246e48d89210b86276630b900921e5257e0c886bb17be2fec0cd841517c2009c838494f858a1b5a314c04d0dfe1ccc04d8629045d22ae12c882181361dec3a1474190121d02384c8ab15ea3062370d0091a291b5e384821d00b220844a789d9043a01644108709129e030c02682a3183a2fac02f809b0da61bec38086d70dc21d0c3f282a30d7a44d416482cb222e2fec2fb862b0b860894329895f15e60cbc2f9513583da017c12c85f70e41307603382bb04c6099c13490bb050a00940f388f9107227ac02e8be0929f030c121894f00ce0aec1338025005220e460e912300ba049c6254c1d8d7610f42218447082a34524a7cc1d129e44ce22391172263049c62e512d8d7640246694c1d80be1b6a4a7c24301861b4c36dc12718a51b4e02682a301361bf436d87310df21b4c3a781ed21ca422c4f585c305f6253c1b8899306f6187416c470980b2087435d870921962f8c1218c1d225340246464c1d809a0a8c030844701361be437e86d30db61d3c3988c1d1906448e03382bb04c6099c13481e713d5307602682a30bee422c872899305f618741b8837b05b11c260d59091070e02840ed87090886111c88b8d148e131aec804838706e20bec84882bb009a0a8c3848bfb19a602fc121805f0136438484549e58ff21cc2384c15d070e0dc417d9091057602bc0d588210546018438490a5218627941218bdf17c2035c02686bb0136279487186fb048612ac36b8be10ae61c5c7eb81468e1301840ae81ab009a0a8c86d809b0df61bf436b86db0e861cc48918c53183a1c240ba911aa247018402682a303da422c2fb824304b209bc5ed511b98a630dc0918beaa1b702fc05c8bda93cb4344026809b0dfa1b6c398908b18a630743848cd291f308fc1218be6915709dc1378c98904306d4187909506f2029c05782bb1042320c08b80df186e04b45f5482190762084633883b022e037c617812d17c1208641d86bf0d76045c08e802701be10540c488f910422f744558c4091f31aec5f18c8d1157090c2fb895112fe04fc45548218d76057c096812f17f6300c2fb84bb1fae23e2390c6bb20122fea02cc21d05460dcc890805913ca06d4187909506e20de41bd80a7015e0aec6588117107631ac6408193224e1afc35d802701be105461a81891976057c2fb882111f2026c28686f9198a1b4c2b787210aea072a4f2c37300b2448410e86bd0d76314488d8191032a066c6408c6b2122019483890a5015e0aec01390bb182e194c65f8cb1082a09bc3218cbb0bee279202cc05900ba017c6358cb10362436a88dd12306e6314488d804b043a449c15186bd0d76026c38086e10fca44b46589129190206ac8488387015e0dc417d90e3095615cc6629009197617dc3298cbf0c8618b42a58bbca25f17dc65d512d80ce0aec13381f5192e09145f4512386e631448918cb105764444895512386e63144891912b990244a60938be8a24b402465d512380be0dcc88d821d054606ac8488387015e0dc417d9121224644948719127888632fa892c6bb0336068c6358cc5215605d42b78585186a049466150e38096026c871810ea2471aec2558573198a402465d85f712fe152c4c95121817e2fa288dc0d101ae446a88fc0c7013544761ce843aa23720e46355119815a0de288bc6bb20112d865b0895f0c3a2da2384c0610d764334636809b0df61bf436b86db0e2e1c240a3810f0a1a12ac2b98cd8a22b424c0d8907101c230dc855815d009a0a8c1c390a506e2306417d803100de1bbc37886d30dae1cb43a8822d05aa185430e89e8a22706540cd8c6695eb09ac60a4af395ee2bd430e8af2a22319dc33581ab21220ca41bc510f9016) (q (ReplayFast.packedGroup 6 0x1c04117809b0b8611244f182b70c7d465e8cb8c7ca2eb07d48ba519b882a32928ccc1b7097604628cbc34319b5460e0ce805d2305465610c919383ea0a528c8c64f1fb5463e06f89e8a31b0e4c19d518b8c9e0bba8c4c0630502098a8c3c2b7230b193c31d518386c605143b387af0e354606877809aa2ff00f414281f5042545f637d809aa1630d0c04d90b1028945ee1c5833aa2f333241a18cdea2ef019c8a6517580ce09fc13251638246458a8a1c30d072541de0f99076a283450c8a0517181be06d408b5167824630f28b2c0bd016a321463f914f182130ce1a1825696cf11b429e8510967706c444fc2b506e91dae23584868e77017c12b4247926e042c8b38a9f22be30cc8b29171048e227a1c1c3471435091e41d80650cee19ac35e81bd034e429489c8327065a087c8a68295058a03341c582b305de08dc2f382470e7e1cec3b68801100e1dac36b8b6716760d641c151659866457c032889f034e41c4852802522c930ce619889e82af019435f86bb05660ba404f80cb02ae45ce83880e1031d30ce8af883b22ce45cc62780650d76069c0ab8175024630ca8b9d15f021645b41099171907619dc335802503e620e4196516f826204ac616516d80ca1afc35d8019008200f40ac815b034e063a8b3d167113d429e8538a1aa2cf459c8b5c3491435459e8af8065040e069c8529071004a26ac8b2c6bd05320a5c8b0c2b104cd429e1a38a30913f01248af883b00ca042c17d89370d7619dc335916106f645940558191036206cc19690a700a2459c5df889f22d604b40938c2d2276318c62980e1054e05641b3815d0ece1ebc3808725013614fc0e5516b8092322c6498c83054e0d9c3b391698f5e1c0404d8445222e32328b3c1b1036602b405591671916324c36485df1929459e41d81b1036602b405581272276318c3648c650bbf177c31f51659242457a3afc80d0ebd248603286bb02ae1afc83880e1031e01ac41d8921185a458e0968c4ca2c3457c41d810b0cee19ac8b08327065206c415f8374a2c3457c41d915ba286456c8a0515f97c2457602b8936a2b71adc19d51598e92455e3d786f6a2ab030463b515398d24546065828905d1453e03180cb051243fa3c6d0af18dd1b8e371878ca29b07ec15c8266a297295c07a88c6a29320ec05681b30c76318c3648c64a28f0acc11a473d8fe21cf28a2c7e30dfd450e8a18c4d02662f7a8a1c12b02522f8a8a0cc611922049c601410b9406286c085835d153d420635b8336a0b311ac27790588dd31ba43cb4c2fa03215f240dc24518d1042e0858a1a8f4b0e141b8410b8216280a36bc6890d59042e1a38a310dae042c67687a518e2203e0d590af1072429401280192176084a3d2d081036231c2085c9370f4a0e144078379014e0afc161805910360534085481b98de090c5f0480f8f4a0e1c0d881b518ce312c0938be08f4b1b5c49b913b18e61e9466f838b1916049c5f947a580ca1aec35e82c50726069c0ad90a5004a0064109829517e6099c12182b91971016602c8cb28ebb176c11d46d7868e1b5c5184757901a1e9236bca9f0dae2a743ab86bb14ea1a5435f875d0eda206c367834b0a76152c2a088c714ce2a040eb84fd0b151d5e179875710221efc35d8a750d2a24dc35e83030602041c1128a930bca2a2c4079047102620343af87a5068a0d241a5824f0a2226ac46382970cb602142d483b31489203e35d8a750cd619d461747578d7629d434a866b0cea1d5c40783030d9e041c617c53b0a961504533914115011b5e34a86bf0d7629d435687fb1022203c829834b0a7615044638a8103ae1632085c83b0d7e1aec1c383850362055c1bc818f058601ac617810b12421b5c5f64c2f989a30bc0968bdea28313f4266513f8afa406435747ff90021ffa89ec701013544ee639883b18b544e685790ba985f44e40da883b061e045c06f8c2ea273312c0a68c2ca26f316489ac83b18e144ae3d087bd10311e464068790a213099c6664af786f62bdc8848b3c9673190c59c512195ee2c2288ac04d2116089c8738c6ca2270e146384af795ee0d5c1ae8b6895ef2bdc1ac8ac8a2130d6c55a50e983ae0e4a86fc6930a861b3a866d1171a09432668284471a1942560329094a13306c41bc509584ca098c01280ab20e142460f38264907706bc41d507b80ca1aec070817b02b13f5e06490c89243049c0918c31214a302a48ac811101e414a049c093121d208e63685f718e9024e162882306e6024c48a4823812642444118915996e090c5f848a19fae2f82411d09320f619ac33b82c306f2024c84883291076434480182c506ea0e541bd86bb1242244448a88271046425431f863b0162170c32080b303a6076487488a10ade153c09f8c7aa12b10f422784550aa2421c0638d1f1a2a143463b45518282154463d5091858641ec1bc809321260c742ea86390c7e08dc320843d08aa009441c90d121b20de418e837506f631640258ccb19ea0a7406389eca0f70b0c04982c5015a06d40d5863f0bbe437a801c29d053e32c24afc4550add024e162809300b20b0c4f5909112be0c348958c5092bf024c1628059121e257c161909113d6307484990d10d760dc41bc837b015a06e431f863b0c8217546288cb122423314025829d13da2bd6222912493d706d4187837892bf0b1402c82c30362) (ReplayFast.packedGroup 6 0x1aec8048c8d07fe323c060809b0dfa1fe43988057239121e663d81ad18cd14fe57b82fd233a0aac1bd83fb015a02ac29f88790d9246e463e487987f6064405580a500921aec35e8879192e14f42a48aef2012236463a809b07fa1bf456c87f91fce1cc443d9114992f21e41fd819100921afc35d86bd201231d422283fd15b2236404d90e30dfa003c3fc8731044e21ec21b48d987f6455229fc355020e0fec29d81bb233a064402e80d7224a0d6409f88d9039e2bbc29e853f192d449606b805d03222aec2a7854b192f014c8714af5824e041c1fd80ab0d7619dc3358c6b190244440d6832d1972331457a9125182f1aec8ce835706b62cb257ac127190206b46628af50156041c8888cb90cee19ac19683fb18d601740c880ad014a012435d91cb198e18ec3208c171962099c131802904d2105465d850d15860b8c65980bf054227b2561c6bb15862d4c1ae8b02982f049c64081ad198a02ac083911119720fec63586bb0686305c8928b02982f02ac08381271902444465c82a7015a472c663863b0c8206b46628af5039a305c659838b196d305e1fd8c6b00ba064404f80a5009202fc4f6826904de09ac60b90ff192d472e0938c81035a33140558107222232e41fd8c6b0d761b248e58cb106862cb4892c50d2249472e0938c81035a33140558107222232e436482af15ea0fec635805d032202b405280490d76099c131802903ea09a420a8c97197614345a98cb7071632cc05f91caa3ab170c1f151cda012208a8dbc34306c5442605580a503ce07b48844d03820e0fec0dd8d0707da340c25c8d089a0702b41f48d0322db0e6c1ee5153805a454a8b1c5c30c7d454e0b0806e9863336c8ba8cae90f70fec05582430482454c63743fb834e0fec43d91cd015a02ac8bb91d522c646dc618516380be01848964c31a2ee21ec0d38c31024e320a618c87b034e06c441d8191014a012435d91d722c6049c64591d918620a9c01680e10136056437c815d10121bbc037826904e645b463f51df854e0a7466f51dd854e0aa42ef8d0ca3b70d1c59651d9982241ec61851d7834e46f28b6c1f322da084a8eac87b034e06cc8dd51d1a3a2474e8048d18a3a302b405584470bbe349a8e7c5f71a3147360938c80a397091484351b98ba618fa57ac6bb15e946de22485df13c546b61578cdaa2d30e0416c5149a2ee32644f7c0ab13dd41d617d80ab20e921ee1fd813b048e20ec628917718a6445c62e85f718ca1cce05680ab0bbd0fee09d8247034e06cc0d8883b032202b405580a500921aec33b866b043e0cb443d8733189a316c63180bd055646cc8a491b72372026c60686f90df61bf4016880910161fe437786d50e62439c1208c4f22ea314c0f683fb045e05642e1815d0c7e01bc63282510d922aea873c0ab014a422c11390e718a5452641d81b10e66316c15581a7189a02f443d86770cd6087c196813b048e01241c98c5504860e0443b91488e67069c3999169017a432c64251698e66069c8b48243024e32128b4c87b034e06cc41d8191009246b41559163024e30c4649907b1822016c8e491690e69472605580a52116089c8e3d0e719051cce0d381b30e6646ee0938c92982b11244f147338e6646b443d883b036219dc335821f065a049c60a8946a1c343841164c15834e02b405591ba8e6704ec12381b104821ccc60a8c2d19413056055809f0e660bbc60a81a7024e47163278c94a33b1aec5748359155d30560d382410276091c05581b310f620ec0d886770cd6087c196809f0e660bbc60a85f7034e1aec0939128982b1afc8df8c1522ea472466c4c158d7e32b43278caf238e32a2399c1a7048246f443d883b036219dc335821f065a06cc0c880ad01560294024837b235a0aac39991bf238a326465690952312099c1718c1503ce18ec02d919d195e1b241b351c5834e06cc35f917519b247148e4c64f19b633548e3c58d0d9215e457751c5a2ea0644056809f01560bb431d828919b6306422486c900b6470e04d83670dfe47063f18764a37f320c8ba8c7ea37b02f40608c8e8e670aac43d813b048e069c0d98191015a02ac02487330fc61d941b38127192646ee36491afa30a32528d6c1a7036246b243dd1af10f544762fb90091a0930b68ba8ccd015a027c05580a50d7e1aec35e82ef22a2193c68685f71a0a104c88e841490f704ec12381a7036220ec0248c4d18b602f41558c2d072646a41218381229221ec1ae888ea29320ec0d38c4d0362316c1c081b318c646cc0c880ab0136421c37c8269101242543a78c5305b209443209149161d30b641d81b318c646cc0d88c5b0556069c62680bd032202b405580a500921aec8db809b0df2202437791b9181a00b48b18c2d01c205640ae8071082e104c62e841b18bd0fee41d81a7189a02b405286bb004e03440708415002a30b462e83fb02d601c28dcc83b034e313483d812d185946de02f805b18a646d68c48c0ca3671aec22291b1a01231728d7c1a703620bf48d6c127191546ae22290cca353337c17e8c548e670a940f6805f0dfe1ccc04d822f0b86189431f89e31a4d469e15a9098a34b2bdc584477b802a026c3bd86d48e931ebc3a450b58c9e18e264dcc9b1992019c85a51a3861e1e928d0cc8b070a0cea8cfc1ed233a0d8c1b383430d92461c63e519d8ec61d9c3fc87af0e62)))) (q (q (ReplayFast.packedGroup 6 0x14fc39a87af0e02026c1ff911718b914fe155822706ae0d6c4aa41bb809e06dc628855307f6312c02e81b918b60aac0d68c4d017a19dc335832d032202b405580490d7606ec11485c30c5218fc62a8c6520123174223809b0df21bec404880b0dde1d0c29f8c53068617dc12e46298aa60fec625805d189a02f462d819100920b141c99121185a31943128b608aa702ac05281e703da099c62941bb8092013c0db81b918b60fec6258c51035a313405e81bb00ba0aac33b866b065a064405680ab0e6a1cb43d788090e021d3c2a991a907260b6489086411f6e18ec6324553836e013c0d68c4d017a0fec625805d18a206e462d82ab0322012439a87af0e02026c39887f90ec61d1437b80ad015614fc62981ed06860d9412e8627230a319229fc3fb036e312c02e81ad189a02f405580a504c646241349153181906ee02e82ab032202b405580a50d76439c39a87310f5e1fe4380876301360d8c1a18c5304ce00a420a8c5d087e317a027c1910156012433b866b020e049c57a853f009e0d5415582fd065a18a4410871b0aa602d40dd81ad10f64724608873123121fe46418763236d06ee17e8355020e0fec0dd887701ae0bf415580ad0156029402486df0686074411682270b86079c0f4863f04ce326c64c8cdb18321b248a781cd159907460c886bb0e6a1cc43d787f90e1a1d8c08783670a86152c56181d115c9154e17e86291042035c02e82ab06aa041c1fd81910092255c0dd8877119e07a411387350e621ebc3fc87010e1a1d8c04d810f0aa60d9a4abc19105fa0aac314882100ba02b40558049035a21ec8e487350f5e1c0404d91af127f1aec223912890ef0d541fd81bb19fa339c1c58ac322ae2a9a38dc12715ea14fc02782fd020e19dc3358355065a18a441082ab00920b1405f871b10ee21ec49f8d2690f70bf4314882106aa06b41c98ac310f62b2249fc05d0556255c66c8343127d255e0c880ad0156029435d826704c600a41348415210e111c68c487780920aac17e8629017e1c6c410805d07f6064405580a50dbe21dc3648449238521de84d919704d2098a38dc0ad015618fc31d85c30c821c6c116482185560fec0c880ad0156029443c91150e5a1cc440487f90e9e1d8c1b386c918fa18ec32091a118de02fc16c462985fa0aac1fd8191015a012412182410c52319c43c8c7118de31a41c5917522aa21dc8cf8c6c8c53090412182fd0556064405680ab009201744108c85237a46fc0f6834315760d8c3b187650ff21f8c3988629045e458c64a48218482090c17e82ab035a233c4108cfd0716339a467c0ab0dbe0d0c64d870507162b0c566813f0a82233c0e78ac48e0b332c8ba8c9e8dbf1aec8928aae809f2bd4093810707f602ac648919d009e322c639805d0dbe090c1208ced19be0e2c4b246df87f6013c639812719162bd408386770cd60cb40558c91233a14fc36f8ced0e0a255a8d0c0ad015646124abc3fb12ae31ca87fc5f71999255e35d90091a0a14344ab4b61855a012405f809b0df21bf440487f90e9e1cc416c82290c8218542e18b608e0b0fec639805d2212064404f80ab014a01240e6838b235202fc14f8c2d1a1a1124843826904c63334382826b183e43fc6504c2d853e02b4055863f0c76170c32082290e37400416c404f8156041c0938c91233a14fc57a83fb015a4444633871b009e30b414f82a5055a32146418c9521260b8c31d4c2d87f6319c02e8191015a02ac052804919120e1464280bf185a325431f863b0b86190416c87530ff21cc411490e5238d30b6642844922461b4c641471b87f6319c06b805d0322027c05582430482322464291bf0f4a0e14616453f824e041c1fd80ab0a7e324438d8c732222319a648c1ad0372322a38dc0d700ba14fc1bd8af5024e041c0c8809f0156467438d8243048225948888371191232148df8c2d85f60bbc8de82a5238a112487184ad19221adc8d049658322027c05580492212337c65082e905de45d48a8864f185a09a46668c1f1a1a0a9405a844911551c6e0558107024e14fc8ce837b15ea02b405286bf0d7619dc33586bd009e0cb436f871b053e0a948d48ccd04ce46240148c1f082a341c21b8d05083614344b2471b99da442406b837b020e01248eb82290e6a1ebc88b8d050a1a1c6a8ebc0ad0cd619d42e183e3099a0cd635b83348e3701740c8871b22cb0d3c0a34943901a1fde3fb865e8dbf442402e819100921aec36f82270e6a1ebc38090091a0a111404d80c11a0d1b7e05680ab014a1afc35d86bd053e0a9466f8ccd04ce46240148c1f082a341c21b8d050836250a027caf5024e041c05586bf0d761af4888837105f6445c646850d009e0a7c1528c85190646246088c8f086e106c4b2404f8092035c88b8c8d0a1a111402e8191015a472439a87af0e021b7c386871b0136043c0a390cb009e12ac0ae916503d20f741cb8014a33b342c8888c928a7f0dec57a8127020e0fec33b866b06aa0bf4196919d15ee14fc43c887b1042325a8e5c1f50531455e02e82ab015602940248343027e336413382632312079c1348c29044e02d4016806f22ae1cd264bc94711b30d6449f482180ba0aac0c8809f01560124121824119ce32b417482ef22ea4544327826919b230a46938d1f03da0d0c05a84431042095a43dc2fd055606b402e81910092) (q (ReplayFast.packedGroup 6 0x314c1a18c4a90370fec027917721a20dcc43d81910092026c37f87e30eca25741b382fb06ca1be4404874f0352187c4f186bd103645244f7824505260b4c38481231fae30da40dc3fb009e45dc86881910686091c12889ef1036435a4f1c3fb009e45dc86881910092325466d9197035a349c4f1809b0df21bfc40487e30e9e1d941b1907515eb091413582d292bb01241fd804f0c3e0dcc8bb887b06fa25724c8c6bb0d9226440d6912893231aec8e9493f8d7624fc22481ad23a525768bb90d1032232446458c731a1606a48d58c5b0136035c37d880b0e2e433428691648c3f013c8bb80ad0156029435d86bd037a30b431d8373072626444ae861f07020b3c6868ccd15ea00a40f98415052634142fb891c95eb013c05589658bb608da30fcc2d009e02b4055863b06e606f41c9899112ba45dc43d83fb0d7a259430f8c7d19b62bd414981f3009e02ac11a8d01062641e230fc3fb009e45dc8688191015a02ac05280490d76187c8438245161608d48a49121005207cc2fb919a96170fec027917721a20644024861f01361bfc3f18765037a0bec1b383630c2e457c1a18ccb0626456a4b2c3fb009e45dc86881910092343430f8965210d187e30c861f16d1257605680ab0c760b341658b0b12ba3432585c2cb059a252416582cd015a02ac31d83fb009e45dc4ae9196932306f402780ad015630b431d8373072645dc64c899116d62c2c5b2825119b633343648cd90db706dc36d4991a2ee0e041648991199932660279177015a02ac616863b06e621ec0de839307f606440248c9921a227b45b58b0b16ca189c8cb8d0c99330e046868c99088e433264cc38107f6013c8bb90d1032201248868965848a25940938c5a985b1af460c86529847342c0db8c5a98331ccc0274b618df2026a57ac381068626ca4b2cca119da0c4c4f7487ba3be0a84666471b8d76111445846298882111468a404f815a02ac8dc804e83770d0c591404f809e06d40dd825584aa0ab41578cb884ab331c1558d0c83771c6c02781a9036a06ec1fd8191015602940248629198e31f464a8d0d1a4e278c02e809b0dfa1fe4398825519b6099c0f381f5195e0904113813305f634048408d2484ab0fec63e805d032201244f1809b0df6202c3a18717013e1aec1a181ed04ae09a483e8255029118a638d804f036a06ec1fd86bb0c5233146858c7b10f633641a189651593111c8e9496590f633640f683fb18f601740c880490d76026c37d880b0e8609744abc5f723a521ee1fd8c7b00ba064405680ab014a012435d82670052079c0fa8415195a3464120844712c918a638d804f035206d435d8957072618a4564887b15ea320465c8cbb19661b245b04af58156306457a82430482326a60cc1b503520e4c05580a50d76079c0f4910904ce326c3648c8319a62d861c0850d16a52bd622481910092017404d86ff0fc61eb437e87f90e621be4404874f036a06a41c986f7044e0bec60c86c915ea2d84646850d182d30662e18449032202b405580a51a0a333466f850d04ce098c014826907ca0b54255861d0ab12bd63648b6107022bd460b4b6180ba112435d8b5316c22bd62868ce09593013c0da81a9072611241fd8191015602946358c7318ce31bc63686c904860e04133888f03ce2d82314c04f036a06a44ab839308920fec0c8805f0c5231ac6398c6718de07b4121838116c1255e224871b07f61aec4ab824718d647341fd8191015a02ac052804904ce46248ba802903ce303c634805b12fb09044b2c7450ded255e224871b009e06a40da819101560294024805d01361bf437f87f90fc61cc43d6862910f6255c6408c8b191a320c8df86c90a1a099c1208559004a472425582fb0235255e224871b0322012402e809b0c5221ec37f87e30f5a1be440486ef009e06d405580a512ca1b244ab850d19a6098c8c4826922a6308a4b2c05d015602946668263231209a48a98c1e92af013c0d481910aaa15e466a83fb01561afc35d91890316070c47e48cf867e2cb243dc0ad0156029435d83f7082a00a4133912c8c53112438d81910092017404d86ff0fc61d9402781a9036a1aec80481910d761b7c43b86291a0921de364834306fe0d9236fc6bb0dbe322a410c5f7164d1c6e02781a923791b7e64683430bee1434593404f8376013c1fd8191015602940248c4b18a2318c02e855323661b7c6298267005207d462782410e36319415688210dee02fc05a91b518a9208605687458b860f7a38dc04f07f6312c0dd8c63014a02b435d80ab0dbe314c1338029082a31742868c5103ea313c12091b30aa601740c880490d7e18fc2e1871b0dee0aac62d9111189a317c2c6857912f91bde84b82288dbf013c0dd8c63236631442a983fb189601740c880ad0156012415286df18ca18fc2e186f704521cd43d7870101361c6e0608c5e8def090c8d08c548dbf013c0dd8c6307f6312c35d911718ba18a6286853f8bee0d0459341bb809e06dc62881bb048631548d083fb189606e462d8241189e45d462983430aa6017415581ad189a02f40c880490a7e319435d825d0e86202c80486fb18ba111c04d453f836e013c62881bb048631548d08c650482313c8ba8c530d7617dc8d841bb809e06dc62881b918b606b462686770cd60cb40dd8af7182e154c1fd8c4b00ba0aac05e81910092) (ReplayFast.packedGroup 6 0x21e40938c8c90ef345468d86bd06861b2444580b110ee03344bec65319c2190c59f48779a2a1afc2c68c8d0af22cd21b2c2a9009e32ec1b28d0506f20dd417d887686cb32ec0f682a9033e01741a186c904ae0d341b2475d8092019c8a68267197600a40f381f5055a25f465246df8a1a345406083fb1a3630540cf805d009e012405186df19a60aa404d86fd0dfe1fe43f187310eca1d74611837906ea0bec43b8cbb061a33c243bc0492116090c678838519c11d762868d1b0552067c1a186c906d20bec3ae87038686067c15486c906d20bec1b2837b0a1a1afc65d887705fa323443c811d220e078a36fc0a907f6143468d8c15033e01740278049229a099c65d802503ce07d41568ca50136090437e87f90e62089c17d811706f221e417e8d0487f71aec80486df1a3201740248d1f018210fc1fd80af05360adc16082c3057a339c6628d0b19b2090c0f6819d0e05306631b864104da4432608c24305b240048454b69870a33f24f1c0bf016a306a36fc3fb05820adc14d80af0a1a067c02e86bb0dbe40240248d1519c232ec060844103da090c381c09b0dee1be42e188090c6e1d3c320826d05a91b7e1fd82bd0a1a44b21fdc45323710d06135809280db114c31f404f80a6013c05680ab0d7601b480485df13c501b61fd804f22ee43440c880ad015601240368341035206ac0d68b0b0dbe026c37d880b0e2e1d0c3bc85df0e06051c6088b688e071aec8048c190db61c0c64f46db98ca1b6c6864c1998a61c0e06b834b02951b6e06b834302950d0603683fb009e45dc8688191015a02ac02486bb068206e40db8b0b18321c0c80486db18221c5c40586fb013630b48648343165a2c9c0938627192930460a3814901ae0d0c62d470398320d040dc806d0d761c0c623900921920d0c5968b270c4e3042623c703183202ac056804f068206e458581b700da0fec8bb90d10322027c02486bb01361bec40587170e861de46239009193e035c0a583431a05327e62d8c5d08021022381c6db0683013c8bb8703183202ac0568b0b043a0aa41a0908f19951c0e60c804f06821b7c03683fb22ee43440c8804901361c0c84781b5193332240938c588e071bfc3f187ad0df6202c3bc87430e2e43440c886bb0e0605240a3801119320d0c68690090812341264cc6ff0fc61eb46668c8319b2336c36485550af23352381c191013e029435d815d0e06311c64c8c8b2012057c0b08d05187e307c2fb803b080e105c0444c998d760d0c5968b272012324636491ce988f3254686907d068609a40a5800f04ad1c0e6668c8319b2336c36481c30aa90256381809a80db0fec027917721a2064405680ab00921aec03681a9035606b46118b0b16d61b7c1a1809b0df61bfc40587e30e2e1d0c3b28c192012025443c8c4701ae0512623c34304b63464364834f06c9096e1a185f706a2096a43ccc630a1a317204acd270a1a247a036c04f015a02ac35d8095037206dc585806d2012177c616812710f130b6632844718b927be8bb85df13dd2c2e8ee9177199a177c40d406d80da02540db83fb009e45dc8688191015a02ac02486bb01361bec40587170e8640242ef86db1616051400780d704ba43546324b0b812a1b6c0dc853b06862c2c64546db809e45dc36d8c8280db02540db806d183230b443cc879192930b68998c11923e2d9621f8d2093df44b42238cda80db02540dc804f22ee3064036895790362d92036c095036e306409f815d07f6013c8bb90d10322027c05280490d76026c37d880b0e2e1d0c3bc89572012058c64a8c91191a10042fb840504b6105c0368269011a30424abc04f22ee20da04ac09512ae46ec6314957812a1aec28690092262323204ac04f0dbe45dc5b583fb21a2064402486bb036a308c1a182a70136025437d880b0e2e1d0c60c8145001e095c12e826913de255c69349ef87f6013c8bb90d10322012404d86ff0fc61d941a0809f0156143448f86c913de0d9236fc0ad01561aec2ef8c1523a102560ae804f22ee2dac0da8c23054e0d0c1fd90d10322012435d809b0df61bfc40587e30e861d9460c86df1a4e324c804815f02c234646238c290bee0254134825a8dbf308c15383430d76143448f86c906ca070480486de923f1aec48f4c238d76342c804850d1a092dae896850d19b12da606b8c5296cb33341548d0c9617049c6114af5893a14224f7c37b05d1278e027917707f62646123895d904631f2204c5f708111b6e02791770db524fe35d86c90a1a23f240dc2a723591cce8478cfc8683013c1a0881b19be1ccc1b9481b809e0d0440d90890e6633a240dc04f22ee0d0466482a707f631bc1a190d1032202b405580490d76026c37d880b0e2e1d0c8048ce10bbe33a430fc5f704ba096c00783510289100615383430022004c0a5840104b90d0602787330c3e0fec027917721a20644024837310f6206c6488c8b18e634346668d0b035221e462d809b01ae1bec866880b0a1a1c5c1a0814a90372574027917706e621ec30f83fb13c621e440d8c6719060e4c1a18b0f161217dc4c84879888e24fa40dc1ad0c3e013c1b9917710f625744f183fb21a20644024809b0df21bfc40487e30e9e1d9440d86c910f233641a1836305f627bc57a8cac90370fec027917721a20dcc43d81910092026c37f87e30eca06a44ae83651036))) (q (ReplayFast.packedGroup 6 0x1afc35d86bd0f161b242aa845b08062dec896825b086d1e2e68c8cd90806096c20d8c288e0b012409e8453087a01740ce825501362cfc02786fb10161c5c37f87e30f5a1aec61583ed0e021ebc3f286fd0ff21cc435f83970022004c0a583430f1612ac1f085c3045208bc12082fb06ba0d5c3828ac30c5e0e2c231858d17691e2e0ce843d015e02a41b2855918c633646918267097e1e2a59fc6fb10161d0c38b819d00ba247c6188401167d30ae35d8cc5198e233e36488ce967f1bec40587790e2e067421e80a3015204f402e891f1862100c1a184170832106c0a48d131856057401f80888ab31b242ac41bb8d7e163409e86bb1a4e3254618857903751e2e01281188da7170c85a413d8f162cfc84086d3027a439c15f85df06e504f666b86bb027a013c840856f0ae61e2c86686bf19b91b4e66b813d0a764494884912900ba013c35d8cbf19c6340c12190090336345422386d322463352894d109027a013c8409114a24b42043c58703220e439e3c58d0719af420466b8c8d21ce0dcc88450e7a10204f435d804f0ae615bc35f9109215e337625c859099af1aec09e804f210215bc2b984ab0f161afc35e90e70e06110c88491150ca641d486e84b90b22444415d8cdd0c86335c0cd814118a2090c4a94cd78886017466183ed04861b4c66b4cdd80ba04ec8678c5501ae337487151158d7615bc2b986bf0cee19ac15a90af06ea0de42c8838509760ca2884c13d0d76013c84085730f16342686e84b918b604ac68450e7a102439c883c2c32371439e09e86bb009e42042b9878b09720fb46844c8b8276064c60e8c8b21af0c741bc50d5a2ee3352866d0af1a0d432635d909b80d21052840c451027933d61ba838519e941d615182ad19651e2e09e804f0f1602cc05f80b50182338c7f18343184e018c2289001222e41d283ec2fd20f317dc55a507588a20d5429d86770cd634548818d03197e0cb417e9187156a17dc6905001856602c27f1cc2704b6335230fc7170e86187a7dbc4431a3b323448f478b8d7640243c54d1780d21aec20a839d08261af415980b1019607923c5c13d009e1aec3c5843d0ae6347486e84b91a2e317268ec13d0f1610fc35d804f087a15cc29d804f0972340c0958d1c995b0e04584478b995a0a9c0ce813d00ba013c02486bb01361bec40587170e861e2c30f90dd08a231742b984b91a2f04ac68b478b995a0a9c09e804f0d7611442b984ab19fa3234661878b06ca437462e4cfd8d76013c228857319fa12e40958d249a1b0acc8c2478b8d7604f402784510ade15d42b984ab195a0a9c02e819d0092026c37d880b0e861be4404878b068614ec66181ed04ba0ff41b28cfd0ba618dc3208fe31a07440c62f4cfda1ba31921b2c19d00ba0d92678c35104ad187e1a182a7033a017430f4cada22e32b46788443088e3452678c13d009e1aec678917721ba11446298573097204ac66b4cf1995a04f46528cf1027a067402e8cfd1987013c35d90dd08a231442b984b90256330a67ec067055e012404d86f910121d3c02786bb19fa02bc2b990dd097233941218d0304ca09a41be82d29a071bf43fc8731009200a40f382290b8641a2672cce50256315267ec067009e1afc35d86bd04c6099c0fa829908a215cc2b780b1097203242c84cf180ce04f402782b119971afc35d84510ae615bc05884b9019a1642652c2af00ba067402786bb196243742288ca518a532b609e8c471a362d9466d8067229a331c1aa8255033a017402786bb21ba11446328ca58ae6035c17e84ab21c530c637e87f90e62336c033914d198e0d5412a804f009230c4158824103d2099c113802505f60bf408b8c64991b0b042ef4c478d76013c22a857321ba12e42a88b6999ae04ac629473385420aac6594551857a46e21fdc455230d0d9606b82fd21c504f688b8365027a030468f425b8562462209ec3fb06ca349c68c8447027a342c12d8cd90bee1544662873306e515461fd83651a4e096c66c805d02760fe4673824313261b4c2a8895087f3013c15a8b6906e9096e02e804f0092019c8a682bb21263314133837906ea09a415681e703ea0bec1bd8cad0482089c39a872d0f5e2024380874f01360b4c0c98ce7215e324a09ec3fb06ca349c223805d00920674157809b0df6202c38b8743027a45dc66c85f70686096c12e800f028904f61fd83651a4e111c02e819d00920abc04d86fb10161d0c662813d19b217dc1a181ed04b904f61b28cc507f6349c223805d033a0124157809b027a339c12183f90c86347a1fcc2af01361be4404874f06fa0b6209ec0670df6202c36a86f910121bbc1b2805d00920ac48c4826304ce30a413481e7005a1b7c03783f9027a0052611d08f19e9306e05182ee967f02f405f80c11a0e338c8578c8e92fb016465b488b873a032c21d43658d7640241b24703843a343236fc02d00e50d961fd850d1a3630540cf805d009e012468a80c106ca0a6c04d86ff0fc61d9436f8cd30e06341415f82b51976338443bc2430da51c0e050850d1a2a346c35e83430d921c0c159897c8e0714343818d1a8dbf345468d86bd05760ac4682865319c21b24321833f167d0d962868d1501820fec68d8c15033e017402780490dbe1d7466982a901361bec37e86ff10161fe43f187430e621d941b288771a0a0de41b9831d215e) (q (ReplayFast.packedGroup 6 0x2b9e09e80db00221af43298451015e02a4573826704c6079c1348b3f198e1fdc6624b3f80ba012404d86fd0ff21cc409e8243210e089c17d8c1695cf0174024809b0df6202c3bc87430e2e004435e80db0ca604f409d86bb0a7e1fdc200c91f19b6465c2008b2908ba100a3fbc6bb0c861b245e0472780221af406d8653027a1aec66f8ce915ce1fdc5b48ce70d921c9c59f4b69809e1aec2b984c90972339259fc19d00ba0124157809b0e021ebc3f286ff0fc61eb409e86c90aaa118c31747f78022019c8a68cb3049e0abc0ce813d00ba012435d80af08a2099c64d8ce703ce090436486f70e4f2efc30a8bc081b7036c229910681b7036c2fcc4531919036e02786bb08a6036c06ec19d03361c9a06dc5f908a604f402e80490d76036c65c90090aa2090c14f8d05199a026c37d85d3101618fc31b87170ef2029c0508641221a09a4137826b183e328401e808b010e105c0ae840704a2052206dc5f90c2604f402e80490d760a8404d86fb10161c5c3fb8343164e2cb40a580dd01b6174c59285990d2217144a1c9430f991fde22985510ba60fa41ef839b19a117e63098011027a017402486bb19be067480484530aa233846468cc922f21ccc5938b2d0ba6026c2fc8b250df61a4440585c50e2e1f340a5880d01ba036c3fb4b1d8c86225a585cd050bee2ef2573c6bb22f233a45938b2d13df185c59448978d762f045de86231775177e12a907520c9102680182a5196506ee1a1894c8023013c0089177056606ec21e840913de177c60a88970e06111c5734897982a04f402786bb112e14fa573c6bb1a3e345468b856e881310f4221843f1a3906ee00882b3009e06ec204819d219a322a564c6bb06861b2459644098376004461184089127115468f4409837600448bb813d00920174683840919a906ee00882b3009e1aec44981bb033a066c64590af0e4f0fe48568c5a837706ec008804f05662b220ddc89300220acc09e804f0d7606ec6468ae70e06342c8048ccb0e4e3412573c2b322ee04f402786bb0a7e15cc4108897868621fc6654821899212e45b4453f8d76336469390090686208468c41bb80ba0124449801105662c2c04d9177027a1aec44b81bb0a7d225e4498d0d002106ee4498011056645dc09e813b009e1aec0dd80cd016221fc44b86c9232d06ee37f87e30f5a14ec0089177027a1aec0dd86c9165a15541a185791905224e00882b3009e224c564d0af06f2423c18e8c98919f1aec5968b230a862c72449c89308a20fe2449c01122ee114c09e86bb112614fe6668703201214fc6824893802245dc229895700ba012404d813d0d762cfc448889306862c9c59686230bb62c92449c45119b1224635d88ce88130d0c153809b0df6202c38b87430292052c0078cf087f306740cf8d0a8023013c33b866b00220ad41ba8379070a0ca41fc843d0812461c60a9102881310f488a878a87f32b244498011056a013c1ba90af027a1afc35d91150b1a0fe46408cc50af22ed45d88891205a18ec5d9861704390fe68578409056a0d541fc91850e05224e4498ac98022013c15a8cf4912702a400882b5009e42bc4498ccb0811224e0088453043a02a415a804f06ea0e1465b82b5009e332c1fcc93f009e0ad41bc82fb215e1afc2c6889307f124fe02782b506ea0e148578c889127017402482ad027a1aec2bc8bb51762188c02b875da1c2026a204c19f0326324a008c0110812341a393c6bb00ce43fc4494409802204f402786bb0cee19ac204843d0e4e461c80490dd065a30b4690912705fa2ba43138ae68e4f1aec3938c151592349a393c43d230d10262048cc308120044228804f230e095435d8573095614ec1b28d02881300442049187027a1aec8048d210e4e0d0c5938c9116591c9e35d9009033a017468f8727225a0ac43ae4727827a013c35d86c9112e1c9c05882b119a91c9e09d86bf019603347f18c8f0316058449f4409833a004409e805d00921aec05480af08a6095404d86f910121c9c68f8cbf1a421b24596834319aa3f8c8ba826704c600b465481e704d2090410540118812004402786bb08a234242b94c9f90161de2204c409087a110c21f9187123d10260ce8011027a017402780490d7e1aec20485730ade12ac8c3825501361bec40587170e861de467e8cc32012437425c8365193e164465280cd1853019c15880b096f701a4209440988a2004609e805d00921aec008878b0812342c65c819f201234148c382550e06026c37d880b0ef22dec614478b8d76110421f91d288130674008813d00ba013c02486bb230e095404d86ff0fc61eb42048cc5198e1b2459688970aaa0d0c2bc8cb119020ac406680b088131aec804805d033a012404d86fb10161de409e83ed21021e2c1a18b2d0812067402e813d0df6202c38b83430296034402786db1a4a30c625f81188f171bfc3f187ad0df6202c3bc819d027a01743c58c30a10301740ce804916f70e5c00983df0b86015c37b440988122dea66bc06704c630ae17280b08e0b03340ee4011827a017402486bb087a1c14685819f2012114c68282550e06026c37d880b0e2e1de4614801102960d2c0a34c298812100c666841b04b6307a382c43d027a017402486bb033a114c12a809b0df61bfc40587e30ef21eb48048b3f0e0a1e2c1a18409165a2dee3648d188f17) (ReplayFast.packedGroup 6 0x313c1428c0c911731540918c3890f71aec032804f02b6038441d889710411fde008804f18fa206c6378c7518d6018422387f70342014486e8c4a8fef090c05f80670022091c024809b0df21bf437f88090ff21f8c3a787310f5a21ec62582fd0eba089c30a81e70fed21ee12180bf00ce004402790dd18f61b2443d802504ca09a416a864318ed21ee008804f21ba31ec08c84ab097e155c2798c788db71b6c632471b99c233242fb8ce88aa3114c64680dd08a61544032804f0d76056c01385d307bd15463998011009e1aec63a8c6b0aa215cc26484b9189604ac63c455180221544636806118de090c05f804900a231ec38d85d318311c9e02780bd017e43044f144158d760194027815b01c220ec44944138baa08da06ec011048e1aec0a484130e06447420980dd05623332209c149009e1afc35d86bd0e4e21ec8bb82b3027a206c0348413082a222c800487b8d7640240a482550e4e013c43d813d05621aec032804f02b6038441d88911046225e35d8065009e056c070883b0022091c2fb8893986e048c62948918d760194027815b01c220ec410487b8022091c027804918fa31ac63a881b00c2111c033917504b60ac466b8ccb18d2303c0288c7b03d2090405a86c90dee209630a8994827b1afc35d813c903700444c8472780221c9c05780a90292013c35d882518ed1c9e05780a90292004402786bb08a2014443d917710361c9c43fc15b004a259243dc01108a201440a48255015e02a402786bb0e4e209641d815b004a038413390090022091c88d88210bee208e62e812318812086632872d82463122393c0c1087a02bc0548011048e012435d8c7d2012208c63a917504b6098c0308c69181e09a404d802f083643bc03946db8bee314a29fc2ab196104f603290ab02b6038409e80b08293114c8c3413d819603340c740dd8022013c35d8c73199a0194863815a80a306840d28c63107631ea008c011017e03046718051002202f449f40518022030405a80bf027a1aec6718d071fc60d0c4a680510023004436d40db80923042008c01101b6037429f8149087a026409e805d0d76338c6468cbf048620944a6825112fd05260a48ce28a7f14fc36d470187022c0a29fc53f01ba10f406d813d009e1aec33b866b1a0e32341a18cbf201234542228d0322060bf41968aae8dc3305c561453f8a7e1b6e06e80db0d76348422386e08bf34224674453f81ba10048968445188e3362200c43d0aa10376008813d080203742fc821d06e6177c36d853f00921aec4a6898312fe188c12885f713b11b6e06e840101b6052666a82bb029117e606d86db0bf232fa36dc4010db60a7402780dd05860de417d837506f6036c02e80490486422c39a872d0f5e2024380874f01360b640cf8641112618ea36dc0dd0586100406d8149809e0de417d837506f6012466a8067229a424c1338cbf04d2079c121829f217d037606d8d0701ba052406d8011027a0d0c35d8b2d164e1af432989ef1a41037606e917701b633520a4c0db0e4e01740248401002203748bb887b01361bec40587430e2e435468380db027a017435d834310fe052c0a4800f01aa057412b826904de09ac6228c271952323402080a3010d037606d87270802017402480dd04aa026c37c86fb0dfa202440587f90e9e1c5c39888211a0e04f412a86bb06862c9c88b86db225e331a36dc0db0e4e017409e83430296034435d8b2d009e0124121908b21ca0bec44881170db5208606d8d0701b632fc06d872700ba012406e82550802004409e82431041224635d86230c3a2c9c1ac82d890431aec35e8cd50ca6348441085c32202225a410c06701361be4404874f0eba1bdc17d81e7182e099413482d28fef0994134910c8e4f067468340dd8e4e100406d813d0d7632fc06e8d068e4f100406d8cbf19aa341c1558067057a099c131819d03ce09a459f440181b6004467140db827a013c35d86770cd6036c21e8443087e1e2c48f8fb7220e402486e8d051976311c1968c5d03770d0c17e8aae81bb090c0dd40db802204f435d86bd01b6194c06e837320ca100432189810a7f090c4be44018022036c06e837320ca177c35e865300ba04ec02780491966100404d819f219e43746734401809e012437d86fd10161fe43bc87310802332403382bb04ce0de464d81e705f6090411344018d764024670813d00ba17dc203845d1779037600886bd01b6194c09e804f0d761c9c44880dd22ee2c2c20086430fee2ca429f8343104215ca200c0db01ba45dc4ab805d009204f400886bd0ca61c9c585819d01361bec40587790e861c5c09d86bb08010376448804f0d76037406d82550e4e004435e8653027a01740248ae70e0632e45858643163a090c03385c3221a1bdc134909095cf036c12a805d0092026c37c88090e9e1c9c00886bd0ca604f435d8ae70c861fdc5e08b2906b20b641218cc319892b9e06d82551122331c1f683e91a4a344c1cd83dd095612fc1b28c6491231c9c00886bd01b6194c09e8ae722ee255c585819d11212c2e35d8703199a190c8048b0a91230174024809b0df6202c3bc87430e2e45dc00886bd01b6194c09e813b0d76114429f889108012b9e22883f90d7604f406d80110d7a194c393900904aa02bc054805d00922b9c3818cb91a0a190c1218bbd221a17dc13482631999))))) (q (q (q (ReplayFast.packedGroup 6 0xd0c65641d18cee19ac38d917919d22cf458486c915ee339c86e832c828b1c34027814500ce0af413381f5063a079c39986770cd602b40d4863f065a170c38081ad0352000c5f488a1180a23e45ef804d182e08a406b82fd03a11c3635e804f028a019c15e826304ce07d414c831d0192114c058431d809e051403382bd04c6099c0fa82690e66067402e800308022fb40018be917c6432c47c804d0702421a0a2c145063a06a40d6815b82b6024218ec145009e19dc3358393063a06dc19680910686000c5f48bed17c62f7c1c082fd154d0516001814517f51c060018bec8a7f1bfc04d431d809e0e4c12bc0030d762fac5f68be311420d0c3804145809e051212ac43f223d091e1fe89b4828b1ccc0ce805d00062fa45ff8beb17da0134063843f068607b404d86fb0dfe202c3f187170e861d9412b826904de09ac5ed8be700c600f41238fd701922f7404380d502ba0512123c343033a000c35f86bb17c614fc1c084550ade15cc8db859105fa12ec5ef404f8376000c5f9800317f61c3412a804f0d7e19dc335831d065a1c9c0d6824722ea096c0c5805d00061aec5f48bdf180e2f8c5f38bdb009a0bf4223803302c202dc46b90f107fa234a123c6770cd60c74196870d048d1c9e33b866b063a0cb4386821d80061aec5f48bdf180e228460282fd04391c368d0804e8813025c04d431d809e06a40db840922ea096c02e800317d22f6c6028bff17c6025c5f3804d0556111420d831c8813013c0db81a908121c2435f858d0d7633546418b6b19b215e45728bb506ba2c8a384c3430a7f1afc2c680030d7622846028bff17c615e459144158d762ad455783fd1551102602781b70d7e06a42c68115000622846028beb0686233a1fdc34320f1091e0018beb0686091a18ec03321e1013e02781bb80062f82027c04f0293000c5f9404f80ba06ec02780670562098c134825b22ea06740018bfb0006301c2238be9009a05220ddc04f08a60ac466b863a8293000c5f48bff17ce2f6c1558033083602ec09ed18100e5013e0278149027a06740cd83f921ba316a0a4c14918e60fec028414987f60fe2027c003029206ec09e809117e619dc335832d009e1aec1a1831d1976317468d804d03da035c17e8abb156a1b243118d19045e11442b9873509561ebc386810e863b0d0c33b866b065a091e0018be917be41f4603421d8d922ba20ddc00317c2052404883fb02b719dc335832d00061aec5f48bdf17e622840dd41498122052406e813d92ba457a06ec0030d762fcc5fd8c07068617dc59390dd1141036e0018bfa812f000c5f180c517fd02460018bea809f013c15382a51971013e29f8ccc80230adc8c54003809e000c2048011057e0de418e809101b642bc60e8097089a04f206dc0910022037400140918006004402782bf06f20c341ba91770122036c1ca90a52176056c049880f0e11056e008800301b60dcc027809100ca0afc855837506f20c341ca81d30162115418e840918aa068c67340db8122000c008804f057e0de418e9177215e04f420a809708aa0872048c0030022013c15f8379063a45dc20490d90aa2206a008c6bb2012000c02786bb012201940ad8025218a1aec0488065009e056c00c802510761cb40018011048e036c10e871b082a429485d809304261c2220ac4090022091c57985f71235036e001883b0586444404b8455220d025e41d8409012e049c0d18c92812f31340cc8c6281231cb42048091012e000c008804f009231ac637824301b6019c84982bb04ce09a41ba837903ce420a06dc0110812024404b8003009e206c63682c306ea0de41bd82fb01b61904229863a81bb03741b94409a22e000c2048415029a000c02782bf06f20c348b38003009e0afc1bc830d002244da20ac0030812013c15f8379061a00446384409800619dc3358409082a20ec39386259676469c1c28328882b02fc05e800300221e3463344098006013c35d86770cd6105414d837506f21894032883b02b644441948025070a099c20488368c4b000c027829b06ea0044635829f222631ba20ac003009e1aec3fb806502b6009486284150e5a000c00882470092208410e871b088e449c31286190c4e44b4121895504a243ca410c415087a441c00144158fee000c41082bb082a017c0308cd2882b0044123872d00061fdc41082bb05861c6c10e84150bee21dc65d4821809e20ec001911112411fde396801118de31d463587f7087e31da3fbc243002231d40308003009e012404d91230dfa206c63687f905861cc488583788e5b000c008804f0cee19ac15a837506f20e1489a832880070044001913b18e61aec032804f02b603840918c3e8aa3115464640038d76402400140dd889e3232001c551000645dc40d86bb00ca013c0ad80e11076208c2a8800322ee206c35d8065009e056c070883b0022091c8bb86db0e5a17dc88d40038aa20374008804f0d7609543fb80651076056c0708003034201442288573097245bc630400381ba154412a87f70d760194027815b01c220ec411855104aa03743fb883b0cee19ac196887b00060b562238b648007425435d8065009e056c070872710762084445800318a2048c61a400380c2012404d86fd0ff21cc437c88090e9e1bbc1348011048e090c16a90870c2a305c37b822d07fa000c0f482fd00e6) (ReplayFast.packedGroup 6 0x1d0a123c60f0861071e0d6858503b9056e24d8104828b15bc2b884770a41042e3d78766809f00c433b866b009e20ec312404f8062013c3d2825681371da43bf404f84ae0bec01890af056a01841c291a306ea30740dc804f02160bec04d8031056a0e141ba81b9013e42bc8d18c1d043a01840018be9180a2fac22282a503da0ba41348259038e1d0a04dc04f00620ad41c28375037242bc8d18c1d00c2026c085d17504b6424c134800317c22f8c4508be717b6035c0198161016e01bc0a386ef10121c5204dc031056a0e141ba90af23463074052800317d22fac15285f7028a301a027c031056a0e141ba81b9015a42bc8d18c1d043a1aec6288c4b189a154c6318879088a026c0278b4f068e2c9a04dc03123460ad41c283750372312c43c90af189a1afc35d825b031630340b088e1068e2372027c06118a61b6c152863f18be170c0629097045d00c612b809b009e000c0858bfb17e601840d390ab02ea0574852883b00062fb45ef90db17b62f74150804b034200c40ad806f0de2202c37d825517fd056e001826904de42545f5410b80062fcc04d810b22ee0e4c027883b00062fb45ef8be30702275c0018beb17da1af483d8bdb052a09bc19e89b28217013c41d86770cd60cb404d83930661026e0ad82b3009e019435d809b034e21fa04dc149009e04ec04d810b02b645dc0018bfb17d60c742fb8c0682af009c1e9409b82b6013c0018bfb063a301c001917717d617dc22382a710762f7c0258be3032e01841598bff012e026c37d880b0e861de4123815704d2096400981eb080a2f9c20d915117b5091e37f87e30eca0a9c0018be3032e0bec032837b06ce1b2460281b31995056e027815b107619dc335832d00062fcc0d390a50276042c41d824704af000c5f8424787161b8400186bf0d7a2fa45fd8bdf05fa0ff421b824682b70524027883b0cee19ac196815a848f0fec55e421d80960134628415b8276042c41d806500061aec5f48bfb17c62f7c02682ab00c2065c17e8145180e111c2fb8beb212a45d412d82b104ce09a45f38bdb004a02dc019813d20e20ff40d98ae90d9230120a2c061009a000c15b8bff012e10fc04d86fd0ff21cc40a2822f03ce07b41338bea828b0adc369404f8376052412b8343043a0514027917700061aec35e8bed02b6091c2a8894d16060b244dc82930aab07cc20a4551800615444504247809e105400d824682b7000c5f68bfb0d7a301c329815a848f45dc12380c900c6000c5f686bb0d7a0b0420a81f317ce0a4c1358087137207347f488a0882b0b04209424780062fb45fd86bf0d761af414a8bdb04de26ec4dc8437048d08760a2804f082a095c1a182b322ee000c5fd8c07043a17dc0d688851995105618e804e881306a405843ff80060e2c5f8431d8566175485a4257809e07468bb8090828b05240018bfb009e05141c9917700062fb412b8551063905160a480db028a013c8bb90d1033a45dc4ab8003180e2fac22385f70686220c30f81c790161bec2044145809e0acc0a28455230905160018bf3009e45dc001870917d5013e0dd804f0291037615e863e809f000c5fd800317d201740ce804f0e6605140e380dd0d7a194c396844703a21c041ff80030cee19ac5ff8643082a0cb45ef82fd156e0d6457c4415835a43721fdc41506b22b620e8c04f028a071c06e81ad07f6074435e865302b61cb21fdc733033a01741bd872d088e0fec38083ff80ce000c5f490c317fe013404d864313ba1be4134880904ca1d3c0fa88f905b10fee39686bd0ca61c040adc00317d62ffc1a185f7167103760018bfb02b6071c0a2804f00061cb438080dd180a111c399819d0cee19ac28686c90dc20cb40d4805d00060fec06481db03c605740bf857517ba155406a87b1028e1da438e43fb8d76225438b90db0142026c0f186ff0aea1f8c3d68554843b000c5f588a1159230120adc00317f6013c0a2800301ba2fa4396870106f601340ad80031142301436486bb130645fc47c415b888e1c04399819d00ba1c5c05580031142301486d86c901361bfc3f187650f5a0d9c2ac82fb0956047410e40dd81ba071c0d4815a81bb051433b866b01ba0cb410e40dd828a037404841c781b61c3405580a5009e0e4c0a286770cd6071c0db832d07f6098c38b828507fe32046428c4d18fe0bf411f8c970f190ffe13486770cd60cb43708733033a01742fc8381018644841ff871b0e4e314402589ed0c2e0cfc5874727a24201344f690870c2e08fc56682fd189d1c6e6638caf009a08fc84345f98cee19ac1968cb323520dfc3c643fb8cee19ac19683930e6617e438d8c811906325462682fd07f51c6e370819d00ba0e04061912107fe1b6c025809b0dfe1f8c3b2871b0bee32c417e878c8e3706746638cdb05fa46da2fcc71b22f246920e3c04f072605143938cb3190a17e46748ce7009a071a386c00317f6013c0a2870d0e021c9c39a87f780062f8a3c6c33f154d1cd6399800317d21cb40ce805d01860134223838100061aec39a857309560d9486e8bde8e6b019c00180af04c609a44ee472d8006301a393c04f0726051400186bb180e2f8c4508c0507021b245a9471780ce1af485b8262838f1ccc0ce805d0d7614343648b530392071c2aa809b228a1eb2386c04f072605140e8831d8006301c5f58be30bee)) (q (ReplayFast.packedGroup 6 0xba2628c411213614a45f54c4f80c211143bb45778aee155a626c6910d99312e0668c49835602c2623cf7d07d23e1a622ce6d07d239aa620c45307c530fe7ac82b11ed1245648a87fa98733f2c35644c788f2131c1d3867e8b5f165c2d74c37883610646f346598cb20ce261ac64718671b9c40146598d3e06ac32c491b923630cc09181311d7e17dc7524c33986604ac71585f71c6d30ce73085f71d11278e6f6812b1ba919660f184fd06621ae2182c0c91bd50bfe17f8659060920061c388008edb0fb41f48eb68e831cc43a5440780820402009c5f70809002622385f7055202ec20d80710dde1d043b68405080e002400989e302820972616c5f70c5930ae03382bb0161309e15f8234984701142de8218983f168460ec6a50cfd1cee170860f00fa0a5212ac29d05a6095439d4c198b82182c306808e982f190c16c4c15835e039c08f4c1188a20f8a5efc44b17bd1dfe3bf88190f521d9c30b85fb0caa1b2a607c28d05e3032c04542eb85e20284175480d87220604363462785260a540c18177101a06ec04883430291153e2a786270d95303615a8378980f2fec2a18c058f1e3f043654c0388c2407a46dc8db069e2bfa5ffc5950b552fee23484d109112fde39987be97e71e1c40c4bf18a5a1b1a5f6c52d09412fae23b851c97d303840a940ff820a006407f4be78c2e1b325f1c66b0d8d2f8623884a097bf0e8c1ef4bdd8c1217ba5edc5a917831e243ec43d58d761b1a1e5c3cb003a0f525dec6e70c952eee33986c6976300fc215839d07992dae1db85a896d315042be4b658a4e11c42514b618f221f042d4865b090d2d3e34186c6967f11c42534b3b8f061ed259cc6a7064d2ca623784a4963b11bc2514b0f878617022ffc6170bfd2c2e0eb839096131e442a18b038f6a15ea289c5410a251e4e02e8061154e11ac3c987a695f30aec1ba4af78ffa1aba579c1c90b012ba607c84a695cf167c2ce802a95cb11c428d41d585ba30aa0e7c1d5039e02c2566c2e307252b2617186529587018402f8ab495771ffc3ec4ab788c2108a55ac5970c010d16179835d06892a9e235851493df0aec84c49e380c2111c3bb49dd80c6032405849d98032084a4a1c9430b8d275e01f808886d30d0c1b441e596f6426c1ce81e493a7010410c46dd8dba1bba4ddc683043126e6298818e936b159423b851a9367183c21c49958a2e1bfa4c8c0a3014218ea4c7c1af022d25f607081a702ea054a4aec39b099221fa4a6c0bb006a107c039493f8b4a19fa490c533123f1a14363491b9236048c0988eb8923738cc0958e7e91c314d436348dd8356076a18bc30b062e235e1d383a50cfd234e02f82a72161233e297843091430e841e648118356204244bc45107c922560da80b0912706dc08b480f854a07b402f804d21d6279440748918c0e1b1a441c1b91105222e02283cc910b046401383dc86430c8418c867e91070b0c7f4487f88a20f723fac02d016a1fd243dc41f00e121e629984a290ef0f3c0148218906f3fcc10c421b8436208e01483ce90431a04363481b82ba03ea408c17f03b5203e11382fb06dd203614786c6901714cc363480988a615b2400c2fb06611fe61cd83d08feb01bc8ac82588fe3060c36343a187420e7c33f47e78f0e15ea3f2c29f047e1f6a3f1c1010a6a062a3edc0b9006609dc3e547d188d60ec424347cf8d6e17ca195c6a706490c8e191867106551f2e02d90a2827b016c09e46f7809a1bda3aec04d0eb902de05b90f08f8b0e8c7fd47c380be30ca3dec2a122d10d9615583648f7714d480747b18082401236fc05b0dbd1ebe15290fc8f5b000c45043738082084a02cc37300b11eae05089d28f431aec7f74227809a089a039c05b00e5096602f8258828f01740a3414b80ba052a037c05b00dd1016030840484570134115422f809a08ba114c04d045108b6026822c821f012c087440380c2100a203c061080d01c602d80708f3f1184210425d80be09723cbc8010f9d1e36400879e8ee320043b8475990021d62387c8010e1d1e2640087c28f0720343c1471f901a1c7a00ac7f900291cae3fc872a8eef20245b0476d90121dda3a6c76d0e991cfe3b6873e8e271db438947878f7a1eea3bfc7bd0f551de63de87a08eeb1ef43cb47738f7a1e223b4c7bd0ee91d9e3f887da8ecb1fc43e847618fe21e1a3a1c7f10ee51cd63f887c48cbf204432f473390221f2a398c7690fcd1ca63b487b08e4f1ebc3f247218fc61eb236ac80b0da91b6640587288cbf1fd432f43538ec20d4a00ac6d900291b5636a80148e370aec13347158d3e4172386c0672045097e033825e8e130104806440f80d2103a047c063011d022e031808a882301a4208426780ce099a130c06704c1098e033826284cb019c13244a38d0a128a28ec6bb0a39147e35d851e8a431aec290451b8d76146a044c0630111021e0318086811b018c04645c18d061702254c6850951129634284a489431a1425044a78d0a129a35cc6810d711bfe0328fbc82ab01940aa415380ca054a0acc06502b1148e35d8522809f0fdc02746fd80ce4582028c19d00a11bee00187208df30e8c7f846f180063012370c00318051b6e0018bfe8da7000c5fb462580062fa230fc00317cd17e60018bde8ab3000c5ee455380062f6a2a8c60b0d8d0fee0d4811684b7183c1494255931e) (q (ReplayFast.packedGroup 6 0x183c3a647dd90660b2c415477380c2016c30386050e9b2194424885d15861f743b983b3084909f602d805f21fe21ac30486051066219442e8ac30fbe1d3413e8209105543fe43291010fbe1d3488490ff10c1442e30b8646a21344043eb87eb0c2a191a87fd1010fb21e2487f88330c1a183c42e8849220f165c66350ffa20e21bc415805b00be09f410490fea203441c880886ea20f441c030805f10ea17fc43251078fb21ffc881c6d710e944060308cb31586218487fc5e510b92ffe1048bfea1fb0acc11d4739841209245ff87c10e7143d60128019043143ce06f8019004e43c61e88fe3079d43be1848238a1cf1b143038b1d079543960f98238a1c3192c61986b08cb30e1c32c4ec788aa38060dc856e99eb07b467a48df8082040a46dc8db068e0d2c46f45af877616ba62fce0118be3b1a86ec52d094534160778d04a1b709fc2de81f5042d435e238851ca1ab06cc5f4413d8176110c09e50d18cfe0e84867c5a3005541463449050a19b0e6420c8402a18f174c685470d83f61c32862c0e713d1430645188af0412230a85fc2e90c120bba85bc0cd03b6078c17482ef0eb314c47fd4639836a0dda31bc637015e18e232ec61d0d9a20543ac8797060219742e350b58cda1994339867920b60acc11b50b1807e021a856c4d709ba2e562718b9499af1a2c2ca8cd70d5942ae29b818ea14b14cc25350a382ee0222828d0510d95371e0f48dc6a13f142c2b5509986220c1c33f509784261702848d08922f91ba623586e89c0305ac0af8e00a11f1e1c2c0508b8cde19f4196433585f60cd2844c05f03da1b52841c6a7065922462978890a10319e42534ff18d563fc41f8507d8a6611bc2535079837a14ec2c65065853e419283acc330c8941961528d9880e709dc0394fb790061ac2371c42d1f6d11963718464a0bb19042fa503b83d2089a818cff107dd40be12b86c68dd31ba4243502383da1bda807c2a521e9403648a86d6a00b1b643a8500184ee44327fdc6090d8d371e11f8d1e86830d040484d3b8c1217d232fc04f01b507c66e3841d1a7507be0f881ef0cbd3fc63b488049fdf17d42f9859b0b8102de02e80b69fd33c8c1208f429fc714cc58e4fbd9d56049c7754fb7885e1b1a7acc6890d953d3e3078085087535061ac90529a5b149c3634d2b9a56350c69481611a8134ae6958d2d02ca35a2695c16b02be34aa7a6c7870af93c462ca85a89e130b8c1ca4f03821a357a77fc60d0d8d3b9e11f82411b513b2e74d8d89024e3b82764c2430262393a75fcd5d024a3522758ce9f024e3b9a73fcdb30252357a71bc1211abd38ce7198127025a38ba719ce4502463a3a715c22f0cc6043a70ac49b0d8d1f9e36787e71031349e69390269c2714ac3634e0b80ae35da6ffc24304823c3a6c0ccc31605349e3cd87b29017181c4054d21a05e409a68fc29f0ded347633c867d040930c60d78c309a3714ac0c74d1983d20ab41144d17820203ec68ac5350941344e00e802300523ee42524d0d9fea0f7a685c45307bd342605680a303c5341e15f90d69a0b145c8374d038336035c0874cfd8096068c89e4cf5854a08ba678c043079d33a6294840b1369339e398862a99cb0f2402085c099c7062c4dc8ce181c241ba66fc4f90b11336e0e78cca99b3230c07a8a5299af1ff43e085a899ab11bc669c6a70cfd33461db8ccd8b2e16a2665c5310b19332623b8bdf0a35331e1d985a88eff15043bf865b0cae17ec84f86ca998b0b0c31c477f8a821dfc2874cc389ca32fe1db8b6099771b1465cc18b031200ec0454bdb8c2e165c5ed85fa8a1f15042874cb38c2a16642fd4cb18c1e021414a41578032055a657c02307bd32b67948f350bee3cf2421c7890fd920d641a884298f703d463d4ca984ee384a652c2090b61250e1128942994311743224c9b821a3ac264cc0210469325e27e8c64906b0d2441a4c959f821b32649c775090d324630286c6991f14dc21b46278c4e0cda646c06300ce0a54148860d18d531be031806705c631ba41fc06300ca20fa63fc52d09f22c7263bc62f0e4e44f2639ce4102c2376a633c35d1f85217e416820910bd216e0348063086d2156104884b8b2e16aa41fc53103ae062a313cc67014e01a4031801700ce0084340823518fe1f8c1c5838703ae00c441f8843105a189c109883518e6082442f886704a2216c36385370a56212c42a83fd1c2a09dc7a6485b90b6019c3058605109621b423082cb1e9d31ce0338c768c4f0e1c1c580670c4e005c0108c731917183410c4c8587fa17ea63bcc77190a0d0c7818d8104863c42642cf091d260bf477f4c8387fa143a640c4e9207931d627d868108de2c7435f8ff8909f01a4032852718e9207e40f80f5109d31fe40f834b108531f634d903a98f711a426b848898f31a6c08684d701ea12c481784888fc7018c00f801700ca1f8c0c34c7780c6019c0328dfb1d9209bc7654c7588e21482639c06300ce01941488297071631c6362818a8b97172c33f4c6f8c120a52636c0a7013a0bba635c01700420862403d03110290c0e18186eb100d14462a0851098d311dc2904c67803e029408b4c658d3e1ae2631c16b02be37fa62fc1651c15317615c81fb046d279e15989e692eb00fc045496392ea0ecc4b142038402080c33f4c5b80be0a7489e4c558b0a15c2629c0cd0716) (ReplayFast.packedGroup 6 0x1a6430a85c7844a171a240c02909014a969528a2ca5532d843b783f4a54f1f1c3b483f4a54b0d344d3523388da14f49198b66a547235c1f252a1899a11442b7529f88ba108294ec18903164a6e01d8100a533028c2b847d98d161f646595297859e438294ac0eb02354a4e93e857a9a4f349c2bd529180ae372a947c44d16f54a361658646a5170eac7f7528988f219fa943c2cb21c14a1630b9242a5070fdc1d584308fbb28e45278a5707fa1f72584c4e51612405a581c4e516054a0600d80250201410e1d8845b09ca410c3b5527f8a86467293ec7870fe549c6938803f031949ee30a8bcaa4f3185c34a86caa4eb113420851c98762405a581c46b0762116c93a876b07fa1e449308b028a1f15048e4850ea4e749cc243527788d60ff427292758762116c243842124e71d843ca527183120634064808aa4df1184936c6170c8949ae00d802907993076341859b183949a629d92128a2311ac288526788c648fa932c2cb2485197634a865c95db139457650ad97562a142728a5a975713c42758a5095b713ac56d4b958ad23e325c8cb9509ca13c48568b90972b2e542758baa972b2e545c74bab89a62eaa931ceaf1b66049c7785097805200742ce9096a4c32a7c2a08a74a4bf116c924525da4ba29ec29e8a6ca4bb150c2a08a5ea0eb117483a525b8a0e128292cc4f509c6298292bc9ad069a28ca92ac2b101960bb275cc10d1d713e6604e80a503c61f8a2b5c0a30ad53e5e77a8f970af23e62929c1e30315494605780a305d9493e0c4818d0192078a648c683192149361e1839d0821492e30b8f588eff0ff43bf52498a7a47247d95247a0ea412a922c59f0b363432921cc350dad490623784fb094148fe30e8644a47b114c1ee523b8a961b2a91ccff3042548de09d8514a46b182c7e852338f4e1e348135231873a3f62917c607104148b635285a30cfd481690289a8a457015c09c52278a66489a914c34d1361489e04083c50875489622d857aa447082449e52219f961aaa90fc6a30cfd487610489309b8f030c6e3521b8a4e11c48f2c0450082129a564c60523c9113e3028b7b1fb2113c56491e4a4331824564501ba036412a61ccc39199947ce8f989aaa3df0edc649ccd119261f1a8f3d1e723dd485e1ce9215808a0f42909c6230d221b2a908c3bb16c1483e0648086a41b14bc2c4520b933e0d4445d520986a222ca903c5430d9548161a888c4a4070d4446152018e661fea8ffc8030eca17128fec5950d163f328fdc5990c4617128fcc7790d2611a42a184aea3ef1a9419451f58156076a8f9c34d146147c63cc87130271477e8ef8a36a1a7434c4d851ef915e0d3445b51ed8c26194a8f2c029003a47928f5c5990c4617ea8f4c3511339479e1a78351133547961d4839d212d478e1e685c0a3c300f404451df8c4628ba8a2cb612289477645c834f144547661dd9014a3af0e8c2258410911f20741a5884087030e04364888ea20301a401580fb22012ba629983c515d1474e07080faa3a3118c2c051cf804a009c13380af2135338e0eb8ce2a29b02ac056914ca39b1bc439686c9029147263ab8b02a38f0d1c50951c5868e28628e1ca15068e28aa8dfca13068e28a28dec479005546ee19d8c9ca3731a541ad86cca36f1a3c35651b5804e007408051b383aa194a8d8c52f104146be1a588bea35b1dd43e351ab889e0af48a6c2670052426a3eeca4f0fba295a40ad14d102946a6540854120bd2e86465834f14691f765d08a5c8fb31f743ec51a78ffa1ac28d2c7d723431fac322519f88c619128cec6910c3a1b2a5d0ca590efe29425cdcb9b1741466e6228d4a973718745cd51978c2e188c5e45191821a40e25cec6170c462e728c5c6170c462a528c4c47b0cfd461e1db8b610ff946162a0900ca303311c6d951798afe45be3d187b2a0b303d482c5169803a08628b3c44f0ca545961a38a16a2c7283c1a38a24a2c302ac0f1515b868e28825cfc615173d245648a86ae8c0716643118602a2b3412c355868d14d9455e1db9016a2ab1dd4402904aa2a7185c3725151808a10ea8a7c3c71ce708442e04e719cd239cc3648e70a29b1ffc36b51498c3a31328a2c7fd20952f065e085aaa2770ac41774abb957617fa89bc8c7069e28c289aca1d06962322899c0a1013e099c0128152965f2cbc3118b34a2632854897c34b118144b645d834b141d44a67248e810af23a1a893ca950c462a8a892c6890d1e2822891ca170696230a890d115223f0d3c1a388b4a23b286c88dc34b118d445645b834b1415338e2988ce291a7067446947cb81721f2a873c60521cd444e2278c50982f031c60b4c078d26301a2bbc4410aed0da6153836880e700cc0395089809a42223bfc6170efd33563428cd490f702ec43d4c4b856a312a63cc46918f131560d68c549023032440847c3854e1f0a3dec0c30f7943be0fe90eea1b7011486d50cd887e43327a7c5371e9d444615b91909a0f06a408c4c31836a341a4c7c0e718611b7e073898e816b02d436f47ab81961eaa3d0c0030f4122c602e86bb00c222c2884c6bb02b2009c85480ad213606c40184d058366341285ac5cf216926560d98994a2030e7425350ff88a212e48b6484986aa43a2419c4610af51f7e16283928fbb1ffc356477383ae332a3a6c4ff0d7109f63b9886b04fa1f74030805b0c1a)))) (q (q (ReplayFast.packedGroup 6 0x5740f98625054a4c340c481bb070e0cdc0a482fb01a94c3601480250d7641bc41c80ad25d343240184f5f8bc605f430286830cea3f4c3638183128e3c2430285e3128e0b8c1c9833706d601b490c4bbb8c2648624a3c03d128d2b2e1948325036a04620becf5f02fa14d456586050d062eec97486770d8d456e8ad8a36977714d4302868317761702974cacb02fa181434185b525d14c2e29a8fb909414ba629a92e908de128419d8257097a19fa974c50725d14c162378506a5d314d425092c98cea1b1a56dc4f115b5498622d83b1084d425e04f92c8a0c70a9c06a4f5f8c0a1a0c98a40d58686035278dc2c30c7d2d1622883de96831a0c7094afb9ec21b247af4ab996820d5c57d4947811618e6065931a86ff2f7c218417d8c0a178c0be837f260a032c17484cb815e0f7a1bfc17d1596181484b417d9596178c3028683010a132c0be853125b619cc35d85c11fb20a24831417da15a4c2c2cf84cb00fe0214031817d25e200aa0bed30b0b6a0214265930b1fb2167c03f85e30c0a1a0c996829305ba4c3485a818502fa0f8433d867900c63c6c1bf8b45005603c40898ab886ff3f64974867b0cf20dfc01580f1022618e425f833324c2251a78dc5091e354cb6140932b84ce4ca615e8652a5e314ac978530b8c0a2b2c2e082890996178c982cd0b0ca5384e35d8e12a5e311fc0a886e924c749d42904ab986e20ccc55c85091ee91ba629592f10a3a10440a88ff4899718143419315215a1ba4302859d1596170414485e30d06132c1d19063a0c6194a930c6c91ee937fe0a7851c89971afc0c188d70ca6310435384bd09960ccc93146e98c0a167456585c1051202142f186830cee1ba4363852b191f459c5bd46e98052009c17c86e90ca52d4693085410c4629ca374c67725b619c433e80850c26418c62084530a5606140c1863f01561ba4950830b15db42b47378db3025a3bc2374c4cf0dd24ba45a98b5115da3f0a5a8cfc320a20d642a08a128dd328dc5a886e926090c0e344830320952b2e2f1930a955f323c73a49618d4a4c5c33f494995722b2a4a3c6890d5e41443fd853b1f824c0c5574941928e25541ab896091b3252446c894096672ccc6bf8dff1e014c9e194932581d619fa991c0a1013e0dd298dd3190ca54c1e9838f88a6174c2c01f931b0196022c21582e90566197c990c53719214c7e3539188a63b1dac4ea531ba6161814341931b17620e74215897501464324470531785ea4c5a98dc6052636194a260c0ad07bd12de26084b70cfd4c6e98586050d064c6a831d0630d8d4c6e01f9319011614dc98e80af015a0dd498d531d807e4c6404585370c7e0b0c98dc0310d8d4c6605080a30c7d4c0e23b92f093bf277c2a089da96674c0c599531785ee00aa4a4c35b06ba2522831d06300614c5696d93138676095a985d30b262314d43028683067640ba586c1c9261d2b2e586835d15954c3e22d8580a61b0b7411b865f0d8d4c2e01f808526130e6c1e64f1b867624f479c8f1b048236ca5dac1b506e90dfe36b9051201a20141ac8787165e0dfc2be4b8197020ff45da51dfa3be28c2597cb2f16610dfe1bf900ca60f3e2c3648f72a60b0d1c5a05303848a08fc6c653018d4e11ec17b867e89cb139426c8a4c955f1b3455786caa5ff14d47dc802b01ee128a977c927068e24928dccb2b12c12d165a28b56a1073b1c2b78569036e420a5a9ca8514f215049774aafa3720d645588541155d2d4652583b114b91ba63588b530dd22972576c35914292ab61ac835b15592b765768adc968b2d445a24c8f9d6a048c6dd49798a8615044bc4b339e5a37fc6d14b2b868e255258cc043020128d651a8347143d2bfe0428c8e957f2bfc1ae8abe95730d6c1ac8ab8962b2c645958b1520862cca5a8cb510a822d5a97cc6a125f14bf62988820a5f7038c072867ea5f30bdc1924571835a15c297bc1ab06e926ce29b89b2a5eb0cec19252f3a0de061a978c52b0a352d260f18186968b2d145a8904316914bbe97792f1102a296c524904314f14bc653d8a4b20862972977ca8520a22a1a976c45b25d71adc7bd514986b2452296fc45b25bd4ba65158a29144628942a09042a5cf11fc28e52e59452152c51352e3943a0d1c51952e188b6291a96fc3b109ca3e7a40ac8151eb1476e1ad86e496a7476c5a952dd866e0e3296dc5310d8d4b6630b901e939b13ac26f89cca5ab093c96a4fa987fa3ea296bc5210ae54b561fb8600a5a70e6c1f052d18b2e17ea812c54b20490dde15a8376a59f185c61a904aa04b11b481252cd80ae36228d0c7c123414b2e349912b0d954b260518572a58f14d4251518386aa0e3a06ac0d523054b1630b8463203d433e351867f0b431684867421b808a086a895d12b09614b0e35190d084db185c13652c184124aea48ac689122909c613885aaa57f015c6bf52b78c0e10ea7dbc617256d09c639a8fb684db09b43f587c10fae212c13892b09f973f2c35852bd818e190c151910ca5771aac7e5cfcb109516be8d685ae992b32543f4527b80d202c28cbd19724f62f4a953c057254e329295cc7690f8d360654d84e91b014ade104884b108609b295ac4fb1639488e91189b0978314dc91742758a6a4902136c5970c8e09b413a8bc125614ace0918ea6a563165c2fe52afa3164ab630a8a989b03118c6c052ab8b32) (q (ReplayFast.packedGroup 6 0xb6c1334f1d8a82411a785c0ab015a18ea596c06500c62cb221cc06300d210e2783c113168a133277ac11306513b5698b931e96930194031809d014a2d2256ed0af006126e60eb89b895b72b6c56e4b259e3a2c9479340b788e211d48374037816e4c4401b4ecf9fb200c201bc5e3006d388e89c8030806f02dc19d803704ae4c8201bc0b7067618143418037205d2db60509160962b069c83747f5831e062c0708406806f02dc19d8b1504d200dc302815d0a5614c4711820f1d9e09fc4f38b6d0a121fd25b6cfd916f6009c2038b6c9c47181476a4b6d815a342497947f58c9e42b47aa8f851e72388c6d98f8f054a07b42fb87f495732ae45b64ee99e6209046d54ed796f600c276ace3315db167c5764ecfa6560a5273ac6a7251138de528876b14dd38ce14b829905ba099a712c92f07fa24a270dc3471331385e27889309c1f02b42b64cd39c6635dc71b8d4a995311bc96140938e02024c2a94bd592560ec44944bc387822ec623984a6974f116c5a9c05707e92d463519188966306ac99181e295db18145764b2f9e9632a47834b2d813a029492940d580d20352591cb231ea2386c1398f1296472c8c13582771c2d2c8e707826f1e152c5658a8b22964b1b247924b23816e266c1a48a0a86831c0401883410c3d2c561a3834d13312c4e0a892e696070ac41314afb88ee334a564c6c722e6062a0a2c1450a3d1b9605786e493b30d547e149d5835e046243dc0ab21391b9605182e8816f00dc3028683016e14c40eb92db0316063c372814d159902de01b86050d0602dc29a86c70d7621ec17190bb0fa921ee34186050a6a1b1c35d86e50aa6275438080930062459c564909a8127424c049826f01211c9601a887a8dcb1a0c363867303961c942e040b78c0a1a0c05b86e493ab1aec85787d5a01200c2392c18b031e4c341b940b7816e00dc302872505c6083c14a8267057a4862392c5370a561f5430287248fab1f5405b8179030207340ae838b071242b41bd875122ea14244ea82fb1daa3d5473790631ee9275608b89d19b6639bc0918eae8fab02dc01b86050faa0b8c10789d105291f5685687d4938b06c483747d5816e1d4420380b70ea214ac01b818720de06bc28487548ea300944ec40b78c0a1a0c05b86e58d8e142485686e08397062c0c78065261a03840a68043006203561ce802a816f02dc0bc85370a5600dc856860513be072c30289df13aa178c06a864f23061b9206ac44f0a1206f42f186e50faa035482588050f0e15f42a086c90ea20cfc76b47d58faa271454249d58c0a0e2c392d0ad0396194c3098725150a271450a472596a641442a087250692268a4e2d04b0ffa1e441a489cf138a1f444ea47d596262c8c5978fa916611d465888b27164a116c3118fac8e473f642ce839d0b8102de29b852b0c0a00dc4ef85e3016e0e441aa86e5a15a072c3918a850faa1b92391c0d520961b943fd8fc116a2414a05bd0ad006e02dc30289df0a5614dc0e5c1cb0d621ff43c887510bbf0d244d841cb974e072c5ea40b78bc602dc32785df072502de19b85090c0a00dc4ef852b0a6e113c2f180b70faa3c9c712827b134902de28480d5162a0d54391839305be2bec1318f5d1606367c7b08ee91c2e3d6c21f8ecf009200b4157841b016d2c568068b511f852bee16f838504c62bea581c5691a0a06cc353906f01ce4a8257dcf970e462bea576c01b0052478a06ac0d514f11d563aa8e491aa6049c71a49df85c60a623aac3cd1ace04b474843cd8242048c6bc41cb97ae2e3493b8bc282fb0cdc784403782fa1a0c30280370a6a1b1c35d867303962c3c2278031079a0e1c12b43cd82fa1a0c30285350d8e00c433985c1007e2c3c1e68f090f56022a1e6c17d0d06181429a86c70062187c1c287010682276c98683cc839705f43418605006e14d4363825703960e141c38701079a19d429a817b0b7a129a1e6c7f70376064c4a785e30bbd072e34186050a6a1b1c88b803081ab1d542a08349162900de0be8605006e178c06a852b0a6214dc0c28183039600fc1e6802913b6181431c8974839718142f185c10b3e276c0e5850915d9276e171829313a31c6c1c941cb84ca072c1c286530bbf0b0c03641cba15a14240e587230bbd1f56597834913491d564e589db13a2277c82147238e460cf4392ca0f14262c0c5064723867a28522efcdbb1dea04b473a41cb9b3e3ba40968e6081ab18142f1837b00c619040ae86830d8e19cc12b861f0b822ec40188385070e1c043fb90cb01aa06240dd918f032617e406b87d50aea072c3918725217a1d540a387ad068209a403c829305ae220c62e85de8683424c1a047d595ea1f5206acbb1006220e49869013010a09941a0403782fa0dec30286410d0600f48bf80d50a62075c96d85bd0fee095c04885e3006e017c0bd81bb03260cdc203802501be084c2fc826905c6012c3808393053a432c4a7836b13da10f431f49478bee096206ac5bd0c0a1a0c2f180d5030a1b1c2848407004e037c83440d58bc605f43418f5f006e1afc29b818301aa0b8c78483930b6a426419b475196362cb43e88b1681ab18144a34037a2fe00f41bd86050c821a0c36386bb0da6095c0488559006e03541098269010a0b8c22787010062036c14e9077070e0e643128189219620e416b80d121121d4206ac55906f6) (ReplayFast.packedGroup 6 0x12ac2648dd524ea170c28c8dd7271e37846f6805f0536105c9c68deaa71f0a6c15982b51bba37940f682fd0cc54e360cd804b0c86031c27984648cc708bc3318d02a7172d7c6f853899bda0fb4694532581d24c9291ecdeb087e11042218de91bde37c41d184c924794e1e0938dd8a70b049c90ec1171ba9408e74785d51f693a561c28de286270c4c6f14741855209643a0862a9d1f0c346f14e2780be408a65dc0c71bd52d7e2218dea84bf0a7c02686f7221a079c0f6826904be377a3f0c1910fc237641fd80e7023a375c0ce8de5070e1964050836e8fc3064c36f8dd68ba30abc22183dd07be12ac26484bf0b8637bc6f686c9034a18bc2bb87210fc1172e2e885ca960f181c65d4a0b86920d345054af1a43a2612563caf116be0d5c59b4ab395662b1c1ae8b0695670d6c1ac8ab2960b12f425a867e95733bc46bb812b1d1d25264a48ab8958b2b141ae8b049bef04ac09881331c4d304e6538ca3083e304a6f9cdf304e609ac6fb4df39be609bc74a5383a62e2ce29c0c11526ff1a9c266536b915e03d44cf4dff8a5637fa73ecfbd1b5930de61b8e7899df33bc73e841d1bd533be20f84191bd130b636186810d0a16342844b4d969a1a04171937f0d024dac34282e307d20fb419d8cef19ee2c642828c2d097e048c62b4cef8d020cec677537f867633ca081c043020546ee34091baa6d71a04171833b169a009c00c86830d0a33cc1f483d119dd30b6340833b18752d361718b4b8d024daa590c03f26c12ac61548c2c92b303d446648a986b20d6c55848a5915207240e188a4915325640e088a8828b15bc0a280b0963703b40a94adf95be2c6c1ab8b4a95c72c84571835716994d9e00d9366a6fb11bc90f537b814e0274031806705de0a52760c4610b0139a623484d5091139063058e409c7f11ac07a848898bf317c71f4e418a660f0c21c41458d7602a4052806900ca051271cc27304de393a702c60f1fa1380e0918e689afb00b43e54c7398e638e2699ce031d8205947204d3182ca3812697cd311afa34bc1358d329afb09bc1398d7c9b3312741e84d319a6235ec13b8d98a4cb185c93252218052009c17c51cd8c122082840c5330786420458751cba44233325edc0850c1e0b8c6588fd10e2e42ec05580af057a15bc8e6440b887610dc1d583f717b5053e042860f02a2053c015840b239632c2205c60f1eb6102c21b4b278d762c9a9bcc60d169d39ce30683c91ce54dde14b9375819602229b9c59f041e2c3a9b8c6830d0217d29b7c46314d108ae0f4824104551f4e4988a7d04122692375c6eb0fa54db6104899ea6d70cec5f75369808a08649b3c02907a131361aa8c4ca6cb075c2c54229853e08a29b1c1f521ad4d7e011935ea6c31a0c34287f8a6bf1b0c34186850d82005c034843707a5305e0638c16a6bb1a9419645c78d32171a9adc1a70e094d6616285aa91c31a14470535789721be29aac685064a0ca40da932719aa0462975d2eb1f3d208e00d8822a6a7183414c535187d23da29a7c5330786128276aced5005545161d8914486030894180534d8d7a0a4c1a050058336064c6ab42d3817e0a740f5802f04d609141699005041507ce0f989d29a5b1a1435d8d2c9eb315047ac512b8d2644ac367534ba5d20e7401850078086401a9a4c68918714d1e66884eb24414d1663f852d09f24d0e02184a0990711b4641534188aa4cd236cc72f0db2082a99fc0e101ca147299ec535094d37f60b5815f1bf94cee0cb80c50129390e15e82669c7738ec6ee4e3f9bda38fc0b08e489c7738ec0b08e42a67308245474f8f9f1e192a99bc9ff0412265a64ccc9901614cd6161863a9cff39fc09981271d5d35766ae8133024e3a9a6aed3371ab93eb699a81331f594cde0948da8a66b36240948d58a667009407d533180460f3a997cff313a5247e296891ea65b035c0a3532b84060982990c52d0b1905562858154a63f010c07d53158d5217d2988d10903754bce00c92f2a10b06dc08e4c178546421460b425583d609ac12a52f3804e0f3a47fc44304ee4af246ac8d51152089447f41fb83f60ae411a50bda17a08ec07580ab022d4b9e34e869f047602ac08e52c3a49e4ac60d4818893ab039c4ea528988960e8c1f2463d856e306c31e49e7a16a279c2e052538892110c2bd52438c120a4a8ffc0df023547c6160823aa3c706d408e51a581ea12328aac46909aa455424451898d7614ac4105183a3e212328b9c6172342212a421c45d0766191442185a89f873f0c7ba9242a2c32f9c7bac3551ee9453e3b28816a06340c43554f858c2e1a242cc91ff0dad16ae2cb87350ece3e142d549d98c2e27641c982c5248544fe8d285faa1af011406a477d8e921df285ed05b047142762ed856ca13343bc1f292a300520c5411c508980ce0ae405850638a4e435a7d6c1271d35201e349880721bd036606c80d309110c0617983009f5311a42574f918c3a3e42617c4f1185e41527cbc4e7227d3e3e61986ac9f0b4ac4103824f05253dd6162838e9ec3183484085c09ebf080c1334c178546305a1b4c19d06d126ce04289b29ebb183c8a74b0f8c162c3a039c0b900e520461c38810962714ac5894be18a4e2f82764c0df1a0d10d61208ec8886710d436284329eb70b8416d80b09eab010c80980fc9ea333dc3634f4b88323bea793c299052e))) (q (ReplayFast.packedGroup 6 0x2bc21e84510896114c6f78de91be20c2418ac7e103463752184c5f700be025489e87310e9218ac4a3864104d20bb20d0cd29034209046ed8deb061237820d0cdeb0c5e378411680531bc606846148315087a114422584531bb637bc6f48df103d2018468c82ad2142104c37b41a19bc637ac3178de1045a34a402480531bbe017c152900f13ca42840d0836f016210f4228913d1bde104e3f08cfd1ba90dbe6ef8069105e0dbc6f441a19bbe017c3178d2900920adc15a8df11bca065c0d0436f8ba637c42fb8830862b37ac6f08d290613436c13fc3e91bcd08b66f58309002237c41168ddd0b862f7c6f4844700c20ab4694804901de014c6058c090c5e0c541588c29217e0ba4228827f1bde376c363824103d20fb46f6836f21d6279411390b705f60f969c28dd886df06646ec85871a110c563178309002237c41168ddd0b862f7c6f4844700c20ab46948ddf03da0fa46f3839b0ada0f845a286e51bde09a44a383ed0e9237b467e8c54861308b46ee85c3062a190432782df05c637c46f582ad0c5e014c5af8d2900920c245ef84511bd237bc0308e951bca1b240d280950e622ac45818dde862b170c18a82ed015e15b41b3cde71bd60fa4694431585b6170c1168ddd1bd6014c5ef830908a20c542298df0862b37bc6f4843f00c218bc1bd8d2900920ab474a8de50d92069489e810b06ce08944128992861332bc058422d8b8606d4694422ba0b608da0ffc0ef03fd07f60fe8964836b43f46f58de3062a0c24715414b8736431a077c14b1baa009c6058c09036a068c0cd8def1bae114407741b5882637740a58dd5036a378c17e8de51a5208ac1c39386845708ac1f2822d0b8634a40a58dd5036a0bf46f2857705f6014c1b74577856a0aec6f08ddf1976090c71344138bb608aa116c22b0ba64e2a115c02707be06d417d814b1baa009c01280af014608f46ee82fd1bca378c1f08659270e34a20dac14b1baa0f940688027036a10f4228844b1bde37a46f581a300c218bc87184ab07c206d42288def0296375421e81a31bd618bc06883e5089637a403090e3095a37b4255804b227a42842e18d29024e378c6ec85db0d6e3774283850519ea08b4115858708ea377c1218ddb094e436c6f041b59bd6009c1ee81b51bde12e49c444059bde12e4189c3ed1bd906d6317802707be170c1ee847b0956052c6ea83e501a2302c60481a30882438c02e800b1bae377407685dc833b0fa484e8de681df03b40778ff88297052c05780eb01d2009c6058c091ff1052e0738dd7004e06740a5819f1bde13241ee414b803e014c0ce80b10826376418285771be210146f08643088606d4059814b1bca0c4c6ee80e71bae01742e5825e882715dc6f88b5f01ce375c0c985cb036a007c029819d016202cc1898ddd07ca009420945cb833a009c3a244139c4e104a2bbc19d0296379407580e9181630242e58f1a833b06740dac3131bba052c6f28d290486378c8d18de0833b42d46ef80e71bae03ac228844b08a637bc2918de91be214342fb897e8297052c07580e9181630242e58027029615dc0738dd700ba0f940ce83131bba01340da913d0e92034401282671bbe07b446983510f85178684d84110a5214720dac5e11bde11146f491130369178626481b48297052c2bbc62f1bd5104e1338dde829737c40738dd7033a0c4c6ee804d00ba0f940a584130a7e1c842f084ab01ce375c0ce84c9097e37bc6f686c90aee37aa2f0c02707c1104e07480e70892111c6f78de920224a220a5c05302961a8c352811c8297170c6f880e71bae06741898ddd009a017407580e907ca03440138019004a302c604867f0b36099c6ef81ed0686104c3e1825d04d217dc6f48b5f0a7e389c38c814b042e142c6ed8fed041237bc3648b36882701741f280d10e8e43e438c917d0296111c28590091bd10c4e18984128bbb17742f0867e8827009411a43e5a3aa0a6c012823523aa104c6f882af07c9104e8ea829b004a104a8eacddd054a377c14d90b5804a099a3f0c1a50fc20c3c6f241ff80a604620fed0b5181630240fe81ff160a4e2285ac02907c138ae6058c0907d2379c1d083ed1bda42d42ed8b0507c1068622182af21d5065e6f281a5032e37bc6ec80cd1bca06846ea819d1bae039c0cb8dd900a60e2c08c81e30ab641ba4a3c2a9128d014e6948deb015a0fa46f3856d0ba6014c6f84c55897e3752317c0c11a5117462208dea87cb3a3c6f2405380a637b44f1813303523762029c3e500a637621f2c0ad024e37546f186b7097e45b41ee85070a0a0e941b4c52d094d014e1b480490352069c0d681ab1baa375c6f78de500a6378c6ee83e50ba203046f545d1855e1b2402e8191015a02541b2873109564754317436988920da46f781b713c50da622484471bde4d5c6f44053824e37646f1804b00a606ac6f282af035a37bc3648449034e375c02e8191015614fc04a91c10e620f9431785c30476317417d83691bbd0f9605586411fb637843218dea836b114c1f2411f836a047a202c0cd08110ae621f8399080908be25c8c54801f37c43218443018e170c14d80af095617446ea804b034200346ee82b91bbe316c393862b0c5e17dc3648de91bde402425c938c801b068402582fd001643ac87189e5001e08ba005c00b001a38aa2e8c3d90ba14e361ec938b1be2) (q (ReplayFast.packedGroup 6 0x20fc295895e88af13c422b854520350c1622683048c03054c0ac81b30a35003e223800e8aef36fc20d8dbc8aaf155c2bb89688bf7010c8da83d08ba301ac6f98e9304ee3a8a137c06b04de2cba2e5c8d707b915fe05091f48aef0ec44b14557876e258a2a6c8c501ea29522a4d2790687441466642558686095228ac18b00760622259c041007a06320f0c09d014a0782211c0e523790c0618086eb0b8d104e3048d2c82d303240b1c03b011104260b18aa5021213ec53641098a66292c0b484130a4e14b4267842314f60ff423685570a7a15342a48bcb0212145409f8b3488bf235c1f041098d2e166444e889b0f4e1ea43b8878d0f2e1d9c25985fb0c020424154898b00ae0fc41f985c9075a0ed422f90908aaf11b464187a70eae1e343da904f1796116c0e1857e884705a420985330a4e14b425584cf0a0e17942118b81178a0ecc2ab842108ba179c5e945578b2e1e143c48cc68847116c0e18423176e165c1d9898300ae0fd495c85a888470ff429e91791f6505a60b184130a66149c29684cf179e2e245df8bd709f62ebc22d81c30a7a15fc3da875716ce04fc59e41638826058c1a58b3c82c7058c0b483fd0845058e209816302d314cc525416382d2058c211c52714f505a62968a8682c7133c22d8163084605a432b86ab100a05bc847416982de05a42c0916f1f8d058e3c287810ec21ffc3d187b90d5616040b186571f8d104e4848413121a14b429988eb120a133c22d88ad00ae1ac4401874307e5104e29988eb0a4e23f41fe852d120a133c27d925f11e910165568ac08807118c22d8b7887cb4dbc53043a987520f946ba82411dc50f96122823f1ae50ea676d8d7104863b621ccc609160d0dbe0128019042d0d9e34992072596301c40c81211e990d962308644866b0ea47ec43158a6648ba189c3c521490c263078298860b0e7484d4303804e007407d42e981ea230216cca5901ea232215eca4f01ea22fa15bcead1cda048c6d8427f93a209fc71781311abd09fe09581251a95097e337867d064d09760d7908c845b0b8c1c742279ba2374c3648dba83ff016c14e826f221907f673f8ab8836b18342e041a186ba0bcc08684e30605067629a925a828f19845f140ef8692285204cc60f15fd025633d866d064901c622081a50eed014e1618c48802703fc6694011885648c2002c4410176106c28681470e3a1c6404d86f508060014038400f8732004a006d0ad1cdd002e0088dd51a524e1c005800f019a37841508de5053a377c1518df1053e408c6ee400b833a00340058ddd1d1e014a005c0ef1bb607a46948095001a00446ea800f0166028c0938de31bb20c1406683e91bc2379c04c916d0ada12ac2e18d1f1002002a077c0111baa003c69480ef024e376418283e91bce068485081b500be01846ef93631bd106d6694800f002237540938dd9060a0fa46f389e3016633f487f8dee8343025400780111baa34a40938dd9060a0fa46f38045034200346f1838713c60cd411341a19a520fa46f3800f013a03bc0f38197873600aa04cc00f002237540ca8dd9060a068c6f78d2907d2379c1f690ff1bd902560068d29048609046f08ddb1bc60e146f5800f0146027469480ef181630241f48de707da16f40228ded0ff21adc2b6916d07360ce498b8ca880a7014c04a8de680a7003c69480ef00a60fa418283e4801b003404c8ddc812b003c051909c801b00446ea800f014634a40938dd9060a0684694800f002237544f18de5016603bc02984ab06ca00346eb85c302a641bc29584b91991004600881fe801f003c04a8451032e37ba04ac0951bd634a40d0c3e922da379a04ac00f1bd634a40088dd503461012008cdeb1a5212fc189400f9bd634a413f839b036a377c0338deb0022014c04a83df185602c41ee8de5057a003a04acdeb033a34a400880991bba090c65d8453089637c46f4864300c202541f085c30342097c6f240959a5201240088cbb0132377414f844b1bd2090c2288def189e1d3c6f584531be2190c16c837b036a377c02984ab012a2be46f24095802202646ee829f197634a4024819d089637a403080950e52090c2288def189e1d3c6f584531be2190c16c837b0d921ef42ab8dd90aea34220dacdeb033a004404c8ddd053e34a41218cbb0092014c02f81ed1c4e316c2e187490e4e0fa46f3839b17be342c1ef8de91be202bc2fb8643182e0974316837b06b2203c6f241a1833a004404c8ddd053e34a41218cbb01de014c3ae82fb05d10676694923d13c6067487f8366833b17446f740999bd60264057819d1a51026604c8dea832f0c546f140998bb607f2008cd291bc200446ee85db036900466f58de100a60dbc0088443087e37c46f482b724f5004604c836f0342377c152805f1a52378c6f5862f1bc208b4024805321d6279467a82fb032e37c415b80110c4e02c20cbcde1045a06846ef82a51bd618bc69480490132017c87589e519ea0bec1b780ef00a6065c6f4806901620ad46f282e985fa48720cbcde1045a06846ef82a51bd618bc69480490132017c87589e519ea44f43a480950e6207b418485f7056a18c412e835d1bc902661b781a11bbe07b46f18de1045a014c04c8197056a0e14058801105de0ba40348df10c8209a46f485f70e810dbe0d08ddf03da0a946948de31bd618bc6f0822d0092) (ReplayFast.packedGroup 6 0x26ac52286090a52208222bc13b153e115c2578a9d0d960d5436788ab065e08b43e146cf953e1de450146cb953e04ec22b8a93095e2a742f48a8b0b2a24dc34086cf102620643e0878717fe331c4d58a450c121b2c0738a8109e6415c46381491fa11b2e304868101ce2a040dc84f320ae231c7e880850a6e44e456444af9526039c5408c2f01ce2a0435485f1006e070c46344578c82039c540886310ca170c2f38a9d09e2412c4028787122a4144157901b08ae15f4673933a827704ec54584af153a2a6c073905f150112be54d80e715022a7c2f28a93233a187440b86e7233d04ee5338a9b126e04ec52b80e71502118c237905f153a13ec27980570af61edc3b883f507560ecc3a48a4487e708c4102413b81ce360454040e7895e1b2c501913707e62a74257813b065e413464b858509fe039c00946cb926e12bc1f98a9d0d021f8454d87df14ce2a7c34a86cb0c3a2a4c2f2889d0a5e1c7a44eca8b07e62a7427e84af118e29141d988eb14ae03fc1e5889c91d714b437547df8956039c49b84af118e0fcc54e813b0a7631e40868a5709fe40e2365c13b0a761f8454d86cb102e1b9c1f98a9d0d02407c323845d059e0b2c5228a311356183c3ef477986ba286a257c90d0a62164454f83f3153a13f45338693027614ec257877910321b3c1aa838314621adc58544af87e62a7454f84fd14ce1a4c27f8a5708d2133c09d853b095d22ae51883591435225e1978b0a905f0bcc63e480189fe128a073c13b036e44742988119004e03a407380df105e03ac400482f8d763fb40c490b3006120061f98a9d027606dc4178a5714ce1a0444b86550d0e1a5c33f8a930b362a2c1db880122ad225e09d81b71156047409d81b7183a04640138896915704ec0db811d1516299c1f98a9d027606dc4178a5708d2041c340853b0d4219fc26b859309621e743e08b6a905f13fc08c80df01d643721f9c3f3153d1fd661a86ac8abf14c481943f3827614ec43386d7201a1ff41aa875714360d64518911b03ae0e4c1a4833f13561fd47ad85630abe0fca3fac13b0a7615842ae83f394ce40fc53a413f8b362c3a09dc937027e2a2c09d87e115362a7c45584cf07e62a7482588030dce192c1628743105e28c494389ab12122914297860f0fbe1a1447581d70fe9242626783b316a523ae463813b0d0a295c07f80f5188504fe54f83f3153a23ac463813f121123ae417877314611f7e162852f0d8e04fc0eb808521761f7a417c7e115360fcc54e813b1156133c41747f5810a1fd414c43f39156133c09d88eb22ba1fb43b883f291d71f8454d88ab09fa299c27f8a57099e04ec54f89690c961dbc3c891c9148a24dc29782cb1356183c475882092d3191430e8a93126e015c1fa83b70bca2a2a455c8ab146222fc88e496386060f3a484c6890d060d444d5860d0d8e1ab429685250ffa295c53a879109de38fa45fc53126c922ae1bd91370a621622417d297126d04ee3f08a9b153e04ec52b86850a5a16242c684f914ce1174522882f03ae24248f9482f8276295c342852d0fc22a6c22e8a450e3f04fc46383510d8e122630789aa82771f8454d813b0b1214bc22e8a4482e716542e3413b953e133c45f8a450a5e16340de882f14ce13f454e86890d561ff438f879102762434463413b81ea0d44244903d091a26ac2338a750756183c28e843b027601ac0b9482f8a5e258c46383511356183c41788ab1539258e297858d121b075c85349098c1e3f44475c6bb0de2152c53a48bf8fc2117454d48ab953e03d48aa489d81ea13b473d489b8d6e3c22418c52d09fe1622417c13f10411f86853911d0fc21dca412c3bb23b220068d685a8827f231c35d910922be286c09f8a748fdf14bc2c647e190022a743f087ef09de295a3f7c7e1099e20c44128a668fc3200454e87e10ff61e6c29d889b0fde157c2b1882e9137200454e87e10ff61e6c29d85610aba20be5338a750d1a11b425747ef8fde226c3298867205a20ba44dc61310022a7429d8815153d20c63f7852d0d0a200454e856108de2a7c25086d7153a14ec3fd8fc120a60d549a586c6905f07548f948259002138c54e4801900215842f3882514ae14b42b69240904b20042f48a8b0bce2a4c49b8a9f0ab629d42b185610fde14ec433846b076e209430984ed090e1e5439a8ca5236626aa412c3b70d2230142768486901f17a454548018bce30423ffc4eb22891fbe30487c28fc3412c54f47c3a2d626aa0fcc1f90b6a274a3dec3cb07a200fc7f347a39de63acc0938db68db308fc0f4827700661b623c4c5671bfd1e161048a8c8f03185c8d08ccc8ebb3254322474f89e613b42708b8e8e9314cc2504747893a17ea3a2c05f11551d060218d988ba317446f98df48e53166c90f41e3819a078a390d22111ad0406021849d20260402193c32706520afc11547199dca3a740938d8c8def16e42f746f58a82415a375c46f163a128432cc0430c9b0e6c1e7462f842a086430491928c5b12ec4ea40cf88aa18bc0dc818b0cb218b43268065205a033a326c64d0c5e063c37586830d0a1b042fd843a8dd7193434186810d0a1b04317818f03160f2c07084071fdd1b961db83b316dd1b463f786d08c9b18bc0c5818f029a19349a04659858606e41ba465788aa3c6a317c52b0a623b1a316c1b90586220c03283750316)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c625dbc69d0d712ec62968588975f090c6e84b8f848a36525c4d203134d1bfe23886fe97030aec33849059e1e1adc78945ad8b2a16b222cc61908b2191247bc535095105ae0b58c7282c323dc0b281611c8d23de005815f1c1123ce47b88f30a9624120b5cd3302d6057c6fd4ac7a4ba2b1c5374b6b8d8616225b1c443182d2d7e1358e0c801f105c00742b98bee0ae259ecfb9094d11fe73a8ed488fb11fc23e802a91bf1af48bb82948feb16440d685888207237c08185c08b5b1cd43a187650b5a0fc412085c88bfb1ab43fe87d70fea09ac2fe4b1b885a275a583c03d04312bfe1a588ca854b127407f425983da0a9412c4afba00a35a40ca8d5495f3380c6d54ae5a32e2f32564c1b116352b1e543854b14c12b065a28fe4957338e40054ab7830e063c29589c4956706cc2269071004e4322558c437216210c254ec595198d2a6e9a78679161d2a4e27984ed14a12a2e0ac90a9004e1302540c2a324a6421a53ac4f32455299e230864a80e701cc5b190ec94af080c1484a45802e4cc2518c5632701286e6a6812b1c6127960948d3e92b3256452e49e3803e03ea078c67b0cf2044c07845498a92039a16ec2dd0ca51c2e05393170e15095602285bd0ff102fe05f82548e171a9c385938293bf03d450749db88de2fb24e8c5cd0ad9264e46580f514b5262e17782908da33dcc7b186431eed0aae30b86d0854f0aac1538f2893072acc56346718ce219a433b867d1ebd047e074811e8c031804290497f86ba411a4b4ca11069622f2405c68510152456231845d16ed042629a8108921b1a149be480f8d424b9a400c025101d0ae620c82b88ccb14b4400450f8cca143a484c28124a908be228822e812742ec04948cf8c0e233a475c2e32485231e30489de9157149c572416982fe05a244ec46f2689219e031935e90cb18244ed486385ee4c9a417c6091c65206622a9082902f110c95e480f80324bc23f3c69320490f3609283cc8fc31aec57d47c38b3a49123dcc2f524591ede1cd8bb08f3f1be421b47798192275a38fc0c921451abe02090488cdb03ec07f804317c1196e29785908c4300fc1ce842b079d17b605c90008b0306943648c768a1f19b433d867308bd12be07c80f70b41122615f823a81cf039c8534457a5723eba206c4fb0dd504ee09d858087ab150c3f341998c1223820b3c357105d04ee5de87b881cf039c540813b14ce13740b38a9b153e066454e80e7150204ec53385430d26417a0ccc13b14ce2a7c34980e71502150c22b816715360664522846107aa280c1978f8887ab2a7c09d8a6702ce2a6c0738a810a86066452284610af61ecc7e0927f15261edc3c687b50f82409c32d871e833304ec53383d514ea11b4206832f0332280a206c13b14ce0f5453a846d01ce2a0454f86930a86059c54d840d0d3a1ae428184630a1e1f9c1fb835500622062206c13b14ce039c5408a9f0d26150c22b816715362a4c31b8f9087ab0f54501832f0276299c54f869301ce2a042a1845702ce2a6c2318f8887ab14a409d8a67153e1a4c0738a810a86115c17d810d0332119c28e8c151d7a1adc64d41998276299c08680e715022a7c2a187792255053e2d385ec82771f843e1813b153a12bc40b88c702ce2a6c0cc8a9f07aa29d423b8dff2606103429b851d19d2219c30780851eb6053c14c82110be90f5634480e7235104ee3408817118e066429b84ab02ce039c540848914ae0f544078a8b0c161b1c2f286bb15262a7c53a86910a8204ea1eac0e71502059c54d84630d0214dc1ea876f07ea000c35743d581ce2a043c88cc30ed62a2c53a860b07a912260b38a9b01ce2a042318817118e066429b827509f60eac1e18a8b126e1b849538489104106665228199153a039c54081671536118454f86210a76115c2bd86550d221ed454987c10e3f179438f4621953e29140cc8a9d01ce2a040b38a9b08c2188453a854120863eac27d8a568c43205c4638545a3ae4c0a0ccc0e71502059c54d8461102e231c43188650d621ff440188050f061b9c3c3857b0b0214ec0cc8a9f0f8615042a2826914ea0d9432593030c42030c1fb917d0f3e2adc88783b500dd206634285330d5d205e0ae911c901f0eac1db827514ad201e08686ca8e3f331c545416781ce1f0c3048a8102ce295c4038a4508b6447436d88e08b531824171862f13bd059e3f08167153a203c3e18609076e179c54985950b521f1c3ba848d0ed603d453a9189118d059e3f08167151632fc8d341678fc2059c3fe90550bc62a4a0b3c6a90fc21c7c0b38a448e3f1e443c180e71502116c1d88427091a05c401b88c682cf1d5c3c887e1100e295c65f8a8b153e1a0c0738a81006e231c38f852914ea14440b3903c900f039c3e186850a66104c38f8bdb153d1f8607384f315011b3e30e875c8d5f3f7c3e144b188d21a3427386af1f2e1ff43fd87910f3639a409084b0895f14ec54f868908af039c22b84ab0ad21aec3678a9b0fc22a742578529245d12be0738a8109ba12ac52292250f0e12ba3f0c0e71502137454f8fbf100a1e1c8fc922514ae29143efc6071a591b3e22b80e715021b3c82f8a9c8d9f039c54084630d9e24dc02b86b71b611dc635b8eee8d9f039c540846309ba4a4449b46cb86ba0bcc40344af8d761f1c4029159153a17a42f38a8b152624dc2ca8bff198e) (ReplayFast.packedGroup 6 0xeac7f8435380e2059c7a540718b023224134815d0d1e1aac3fd8fc110061b9c4238927108a28dc8a98617259e492c1ae835f0c8a0b4403883529913059c5194c2f861230bc63b4b0d88ba28fa0b3ccc3161a059a604c4f91b652c3658686a9067230241a78c890bc62312644cef91199302634786ab0ffa1e4445b8c8901fe289407a8e3f187a30245144c898c0a38c2515c1df116e28ac0e18e0a961b077c302868f0d56200c3b286a90672178c58680ff0a1239bc778854d114a166411285c71e72184c87e8652961b077c34786ab100a1e1c3548339222a3f44644880b069e477458688c099a303e407b8ae699871aa401b816698b316f48c04a7584863d8a46dcf4f01aa0262172c60901420b94338829282cf059c8b2901e82cf407c354833902ce29d462c868f0d561ff43e08cd111b5316634786ab0ffa1f0466683ab1a92077c7e88c891016406a53ac58114ea1a3c6614a7582ce1a3c35587fd0f8233341d5901f0fae11bc6a4933d0b0203cc8088c591c56201438881c914e938ae8838a3e98b3441c4944167a03e447c80f868f0d561fec8228c591c56059c661c6ab0ffa1f043eb8fe498b31aa419c8c59198616020b3c16713324b044924cc38c1238c262cd01f0a6a1aa419c83470b02330c508810d18b2066280fd01f2229408e12b8198a03f3d1c34786ab0ffa1f0480f87d70b2e212c666820707563f7c8838a22a03f28b4425901d924e08244cd501b8f82441c8ee5011a576165c8e5900f840e0eac7ef4901823a30548ff92b091c7238c0e489009bff0e9425048018b3637fa18cc0271001072e35f81ca823f0c6408f50058302126c07f50018d7a1bf614c86fd052d0c0634c830083ff02e40ff426f858a09ba002c19f00093f962cb8ccd1096441c9a383ab040e3f7c51c4cc3a3fe330a7efcc7725aa26ca7e8c34f039223027dfc8b711923c2c4664fb38cde32ea7d7c6f9086137be0418043087537a67cf8f690c863e925f4cde9082202b45f48dee87a7010c1e94fad839e06227cbc6d718e6200a567c3b7159d17b602d85ec9f23081c95d4f778c2e1fac40991610c8d3dce4cf8349141d3d361ae8a1098fb0eac63e4f4b868e28727a3d16514593c2e30b91da9df3188c8ed42f185120bc2779cef31df222ba783c93109ce24aa77cc34911693bde27384d514c1317e62f88c29d8729f42738a529c7747145174e0d8c1238344754dfd8822148a698ce3b1bfa34c476149119222228a674c8f712ea33a22efc5df14412d1e4f88349132d2c5e5a38357162d386e50b8349134d16065058e1b1335112622485809de70d441a589989dc7156c66f4ee19c1a0a4a76dc6c71db30cdc12b4d7581920a522ffd24b0bfe14ec6ba4ed58c1e2482763d0970b193ace4d68ea38692287274ac3371c613a4e78583789d1f1dac53b4e8d806e479a5c1c3b1170539fe1e092fe9c3f317470f40fda5f603f273ac03d0082063a734c47b1c3937761e08ddc9caf26a41a48a18972713ac27a8b929c9f291c07383fd14ed391e0558e39813e0bb2719c0a113ad387e70f82369bbb166c1e48ddc9c63095c48f4e2f9c3a03ea716c09300612b2e4ea8aca9c57289c713c3471421387e15982929c3b1a9c7834e0da3c20a52704c6a708de378a701c3c915cd37fe2ce8ac09bf72f7c2194df5a0564c026f9c5250d8d37c600c808a84bf097c1154defa0c611346f4478988ee1e226f6c1cd072137ae8eb80309bd311c4293860101c214826f3c9250692243a6f2c09f253124461a583511221378e342867f0d7e128a6f0c6850d7611c433f40938cbe024a6efcdd7005537763428fb912c1376e75681271b612c1e1498b07052921ee5a6887a9bb3044c07d4dd7a686128a6eac6c50b21366634485412039276e44e84f9079e276a6c0c573199513be27784e314992eb627184f5175935d61fb88aa9a83152c6a044b18a8612c262fc34f14592b2e06f8c5e90c7218c5654d7186da02c26b4c099242e3d3a6aec479219d356616288489aab01fc1e74cdf8a5a337a6a4c4f913b534fe8428eae9a7343dc5858c0d03721dca5f5c52b17d534de0428537031531ce30b8c7298fb14dc63e4d3384060992694c6c5053119b699f866c956b094455a4d1f83520472688c0a3015a076a674c53516ca128c23a8c4899cf3eb46728ee102563a32672cfad1ae115de77b8f4b1df1106e67285770836106470e45779ef2107c70f41f18aee07c420c841f1a7133967108f83083a3dea624cc49031933264e28392998f129c98288f699871b7c9614cbfa442172a65dc67d0b9532be0528c9581563252654c0cb01191f363eb87cc993714146884c95815a336a641c60f10412bde9088af698b713bc62d4c7d810a26cc0c683f7246d31de3078085052d31ce37393590c8d1206012848098b748448d34c55879233942534c4f8b6619fa624cb15031d310e0d3817503b530d61de8748985f033489d4c2ba0ea1aaa614c0df0231305e99281188aef15dc69b4c0b8a5a1412604c5251921301e7928dd104823d1a602cd771b6a15e46d84bff844a19725f6ce571a9209047274be39ace0bf46dd4b3f8a4e2cfa5edd2b31ccd2f5e6ad823f1ab12f4e098812b1c592f3e1d48d5d026604a47d6823f1ab52f2e6978b23025617425e2c60d11c12efe0868e90861302141844bbd893a)) (q (ReplayFast.packedGroup 6 0x27f45d289f509ce1ac43fe878308c22a02414c6a90c2e0cdc7e1461b8d5a1ff43c18b528c331a3c35688030dce039c62a86191172230493788cc8c33039c890837b0d1e1ab47548c550c322e1435688e706a21aa48568ee90b36186c1d581b5076247a230dc8050f0e1ff43c88783091a05b40b8861b23a228fa30dc45d084d186607388050f0e200c37388291056228c498892906a2139c1b28a671d82186430d81c5037e421a62ac0e70d1e1ab440186e718aa3c341a8834b0d523fbc306899898ab3aa4073868f0d5a200c3738c551e1b22e442288cc98ab0eac35688e706a21ff43c886831e1a267430684eb1be63152786c6ad06a21ff41a5878316a62662774c6ad0ffa1e0c5218b5313513aa6473868f0d5a1ff43c18a3924162d4e3068b529c9b0d444cb4e33914631f61a5892498ab28e43b58a3c974737cc5d14ba5a412265a5a9c45d0d523932473cc5511ce27d445989fd038631f2540c60d0d5228145a990e091cf315454091211de61aa434786ad0ffa1e0c4738e33174a18343548ba908ba39367c78b53858a3aa2473ca8122423bcc3548e330d1e1ab4401874318aa2a04779860d0d523fbc1d58e4d1192239c5a94e4d9de618343548fef075639343478ee9148e118c8184ee99de6393434786a90c1a3fbc1d586ad0ffa1e0c63e845b02dd3aa614c806b2516109a726cc55226138ce47582e303f630ae19b8b3295033154779826922420dec70b8931105220ac451892312521ac4347845b100a1e1c98781bf038a2a0449c8413125e366449e4a818d6220143c3845b21c22a046154e3188ba4a1a62ac52d0d063bcc3068bf11be61c8c33a8673006231540da907315be275c06d81fb009e0a626d0c45d149532ce1818be8995313ac52c4ba989e22a0a5d2c4f1147d04f6156813c97471dac497416395be058c0508266973f3c9c7198266811b023498c8b6e973b18142f94b9b8a4a14725cccee91e292cf67958f0d04823682102c2050cfd262e0338063013a029c4c549dd9fce277432d4205840a3ee22b5c09f0ad5096687d8258927f3fcc49f494383f63a7a477d0fd07250bc601e82f085e70bcc4a142dd8c120b72476cb3d11da11b447747cd99661f349554b85a36e48049554b71a3c604740d48acc967b11ac23488f08e231c4459e4b6f9952194a5acc0ad02a5138e2718ba88c9349f43244b57876e4aa2473c46308ba239a59ac1690b212c0628490ad0ea9108e015842301be1332562c76b16dd04860908d6291cb2ae472648a98c72021a1abc35711522b120e0c1c111ca072448148e58382239211ec0af04792bf62e881231a5d2b8e31f8652957b046c13f4aa995520d741ad8afc95532aa41ac8abc955b2d5c5ce8b9a86af2cd45ac835715dd1016571840506ba2ab45804b57974a2e7c5d14adfa6ee0a4a55fcb5716e22e62555cadf157e0d641ad8aaa96e30ec41db8b8496af0ecc1db8b708383070c0e08b569be71aec6f94b979c6235da367c6910d9d2be657c8ea897072e0c5cb4fbb88d647ba765cb4507be39de7f884cc95ab2b547dd4da79cee369c1f58eb187da3d9a6d3cda707ce369273bcfbf1b5120ee0eb87f7032643a43808e93129d064e0c98195037620ec2fc4d2b8ac61584816416b82d634aa6aececb04823ac2582c5cd160933be5a88d5d005530de6778c371ced403e38d934c9a8b351411f8d469fe302b41294989804e0f424afc1ad12bd25b64c4845b08c625b24c4c98912cf11744b34ab7956e0e4a657c1b9195d1db675d876d1acd34c675e81231d0d05ae0b582411a610bb615a82ec9fcb01141e74f2f8e9239047dc4f139b8234f420f8dca9e0b3ce40958e9c95ab2b546c983eb1e7d2b561f683e71b212b3e5678ad49dcf451c6138392971f2e3c7738d8904863c4a5c7cf2f171e3c127e8cfe904820fa47904f6d80860f42792cf251eda09146e84bdb9fa2090c5ed4fd19cba048c74f4fbfa6a23daa7ddcd951e820fa47a14e319c623bba7c5c2091b053d4e05080ab03b9362e05582ec9b0b235c7fa85ca9af736146c585f71af53a4e1618e929e97367c6e985f71b9136f66ce8dc50bee36f2785c45122d91d7630b875c9df33be46db83e91f013be67c58f830bee3d4a77bc60b124125164a2810d12e12e2e22d8b8a9c7f02bc88c4e39a526192a718c3e91dd538ae118935482df05bc2134c0d872a0e4460682b51c71382e573931719a92f0e1e480f9167d2cf68408e41078614cc3058bc3087600f459e9373010e028c84d902099871f043eb8ccd25064b42644c471026a0e742904c1f983e16844b04c7d89e24c3c80c8fba95ef31f47b044d589aa2bda63ec2111679302681e876b01e631f25a0c06700c60a5a595c6bb26f128ae2cb8c39201e212a2e3c5990c46171a512c60d1a5927ce3068b4089b73bdc52684db14a1211630b8ca08c8b0eac322471187862cfa322c60b1fdd059e1ae9152826b11c4931906280e313dc0738071026a0d1c4f8413593e601c60b38071026a0d3c7df413580e21a3c35588050e221aa432281350d520ce449380ff116e289407a815f80ae352a09ac339124e22dc02b8c09144e043409a81371abe057c36f8d6a8c8b1aa419c8a2b124d0d7e2cd890c86a70704471407180e20d4c1af8f0b24510d7e03883531e162cac94b868f1656015c22e8a4b1e9e) (q (ReplayFast.packedGroup 6 0x1aec18c884f08e2273c4b085f28a3314d400c80f91891145e6f88ce28807023405b82e10a6a1a0c201860d0d8e27cc391843f80620e1412b4403816e075c17085350d5200dc04692510b221dcc27c8403212e10fa201c0b7011a1dcc170853503ae16443418bc31c26303c4dc818b093a14646f3805703e22e12170c6a9016e00dc04682c50d0614543068fef075649ac80985171e4e01ac70982e1153e1f745258a8724ee29ea170d04b0ffa1e0c3c882e10805145e30686830a62075c96d8df30396004401888392539145635480b7006e02341628eb30bbe0b8696780e685b7075c2988cb8816f023402c80b70b363bcc17081b513ae0b6c24ac60d052e019c2cd81b50d4a1a0c73983c1262e3c9c8bb8de10e46197c24a820285b73bcc30680b70b3606d404682e113ae0a5c16d926b04cd040e97d8102887f362c2b940b7811a1aa477982e30be5023602c8683011a166c35287ab016e18341498299036a323403f9309078245dc98b8de1246210fc28a825726a914561c38031178910fe29a85c30d8e1c0430f80db0fee189436d8061032610fc6e340b78f56016404685170a2a178c2cd86830d5202dc3868fef0d7a0e3c100839506d60db41f981d3106a02c43ec83db0a0d1c3602c808d0a2e20d438640b78f56016404685170a2a178c354859b0d0620d43868fef0d7a08041f980b703a61f64283846f26024cf407c85c68fb333a407c930a816f14d4352859b0d060e4c183836d061a02da386c3c907821a942cd8683262e378491883411bba08041f945158a6a1a942cd868321ee075c41f90e9060e0db418690930e1a1af405bc205183a02dc28a45178f561aa402c808d0fb2178c7f785170a12379c2ed8b8e8a2f1b1435e859b0d0643dc0eb90e9060e0db460e8fc5253a41bc28b87e10a0a22fa3ecd26b0f561a0c02c808d0d4a1f6413285e30d52404c1d586b10a122c643fe88050f221e1c4328ab7164606f475988a10b72384a450d1d11349219601f93088fb3404c29890f703ae43a494e8307163220e455b803f11411eae02c808d0bc6166c779860d05260a640da8c8d13ae00fc3bc80a30fb20f0492693172266028c050899107ba2434001870100621eac4f58afb129d1f669358b9e8f9f32cc59f470d8d061b1c6f9872306810fce17a83f28b8f0f6401542018d4a424c386826504c634cc10080af26ba131465d408d811e023402c86a91de6171c2f9860d05321f3c432801b263602222e3c60d05321a0c2968bf11be619cc2e381b513ae1de476340f188de2c746eb80f08f9f3d4c7ff8ae28f4b1c8c01845c798fe227423784f901e30c0c717408d811a023e35480f0811b023c354808d0be618341498aed10ca0a767a98266811b1aa45ce86a90be61aa4047850915da09941bd8641011a03fc2d38b2326d6002c72a8e611cce00cc0f5829d01720b5c3a9872b0419023e354808f01e300dc2f9408f8d522e743d286a90b82167c04782931c86194c2f9408f8f9e1e9402c85c10b3e099407f87d90032023c2e38a8b01e11f663d280ff0d5217cc2e0859d0b3e0234023883500551e963d28ac48f9f1a0c6f945c786f61aa428285c68f4b181435480372636275c46386198d5200dc77945c796464dac7338d531caa0b4c7304495892a1b1a02cc6190d5201644a8860d0a6a1a0c76d40598b8e01643548adb0b8e01644738a03140a27d43ec89fc80b3186403886830a62239c0eb894b12a21834363872300620d5474987030abe095c06d861f0fee1e943e78061088e064c3808ba900b125462e38b469297171c30c89f3168d171e30c86a90b8e2a0401b89390d1e1ab440186e7129510964c3846112d5100e5c98a67084a109c4a883fd08062eca4a8c45b1799252e4a580e7127a385c0b3494b92a22554422894a974b39cc73f4a8191ce18643478ba5150201c25d4c5c31b8d2e962e38de696f314d40da8cd11ec12b9e2318d98958b1aa42f94a67958a2de24e7c60d0b3e2b9c03f8f26934b4c744e745c78d1e186403880e711ce269454086ad10061b9c2e38a3f148e292c30dc617233d171e34788e70c3201c44d28a8101ce186c34786ad10061d943a18a830b8e166c0da8ba907562e9a4d2c68f11ce269430c807101ce1aa419b8b0b0abe0d5426787730a76403453389b11c622a8a5d1ce8f14b1171e55185c715292a0630680e70d06075c96d8df30e462a0401886ad06aa1fec06d8fc11c9e0ff45f38a4a934b039c53386ad10063acc2ef86e724ca49bc4d24b85933a0d245064b5393460d245094a8194ee276453d4a67933a291c9328a4a91cf186435480369057294451f83b11c6d03be07789a48fb3449450486ab186649ba30cc61911ce1f645769121125620ac90547d98fb2186449188e715da44844158ba48fb31a3c89088e70c322bb43ec8bab0d561ff43c18ef3118e01ac415892924c224c2415c2e30bc608e43548c2a8fb31a3c30c86050d0613ac35587fd0f221f6449483b117451f6630c88e709d61a3c35587fd0f22200c3b280e70bc61f6452183b10a9a12323ecc2250b32172230cc619140a239c30c8a590d1e239c30c8a4719521aac1d887fd0f220b64246461991ce186441589f7116627d40738e4d0d0618346f989fb08d60ff453387d91401299e2cd81b5075613ac939929e9057186447389f70c32) (ReplayFast.packedGroup 6 0x640138baa983739846cf81231d492abe0578c1a94372abc50d8131024a3582668c1e30156334266ec1fb21fa0a424c4c0191311334606682ee93c31ad422f498d8c163f223ddc7bb0729218e337886292330b644ac861d0a990b3616682c913c10b3648c82cd1319318e228858c82c30584762816118c638f265dc60d0df932e63068c5d046e279c0508ee099670e2464a48298a8220a2386c6a7262e1c34015470b82262f4438582368793183410883c91fdd32a6306859f041e170233cc6791ce63ee2650c3031a2532566ba8ee0991b1aec2948c8299132da4820903c97a31a9c5e84b7987862de2639cc1125120f841d2851a8e9b1a843a64c55837a4c3a61cc6932426453c8fd4c358d762f843d582e0986711c435d8685243648e2615c54317e715ec5f9919c8633380c18c43c7877e0f1c98b45ada2ae16b43ca4bf1935a082449c4ab9925e08244d1425f8d421a0412f832284ef002c55c82771cbd2fae18187b697a30bdc77a4bcd89fe41325d9c36d1bd9218e33c867d10c516be1db8a38877716bc1dd43438c2e0d0c36644578766115c54e43c595c64bfc1e280f909512eae43c83cf09492bfe57f8a1e971726bc1a48a1e96ff118c1ea4b0988b62c224ddc46322e520d65bf8b8b17a1204e1018ade8a33462c07344f580ce018c14a44d5815602b431f41f5829e01c2040c537010245420bec61717ce330c409414f89aa1aa42d3817d1376053c2fa808505c6231c2098cb103ea146410c414f937613540be8bab029e181c4058fd309ea095c1c3838b0062459c9a544f58a6e42940bf92b6829f13545d581d709ea1ff43e0814f075617f666680e6829f05f426a8bab03ae26ec0a7907d0bf9053e5d584d502fe05f429b843b137613540be85371756075c2fe846f094205fc0ba80f901ee20d434286bd029e433c91083db045e314421945fda4b217f40734bab937605f43548bab1db2202a5d5cbcd01cd053e354814e937713540be8537175602145d98beb071244e465883091c0a27bc0fa84b313752fae5d586a90b4e2faa27ac6d70d621ab434784f497d70cdc11685f48d5f2ea43574bb389aa05f45d586a9174e021429b818b05c62b344f78cb097572ecc0738bab17d617f62ef8eb30bfa26640b38b4697d72ecc5d5817d0c0e13545d985370d520cdc2848cf91ea12f362ef89d91d652ece26a86a9066e34e25d4c02922d12e9e2d385f482fb05f45cfc5a7262926468c790c50311145e0d98c9485b70b6c28b906e82fb135435485a702422bbc63582e3092a264471f921900a605f2577c215024113d627a8aee89ab448426a8986939f184c66144d5a23a3bcc36b880309aa183c63991350dae447477984d50c1e25ac40145ab977616aa2fec6d70ffa1f04073859710963acc34486170bf923c619b822c9053150c47844d5905213541a58b9d040e273c7e6859701cd273e34789f089ab22cc3478b9d040e1ab43fe87c1139d058e0b186fc89171a3426a43bb8776122a36ec6dd1a052e760909120972726841a888bc92c7128c6eb896309412e161e18f2e95f7149c64441358a4e04d2576c0271cd10fce2d183f295c711cc61a4adb8d76402456e803108a2380435f81b919ba15ca562c5311f5911261578448956f0b8c70643d58d260f5215ec15d057919b6293866d16c92a7e3c289ac951714d4470828d14cf299c0c54a8199c60a3496d4a67831e03844e2499183a62642501c34b114527ae90c8ef2939f0ecc2d849a593de31c2090c121011a2a4452589a5150e219627a88650d6126964e78121011a2a4452580e718b629744d2868d14da275e27c855e939f04844c3c987119926961d98c38930f0d2c51044e389ea138a090c121011a4c52090c7e10242261c0734991866e0e524c3c6d7100618244b5c2e323da16aa4aaca1906962312450d1ed1eb120a645c834b141904863f0808d0dae200c373882914820484450896b14fa039c937895492d7023452081d701ce27644aaca8d0c120b8c209819914e2323c1fe80da8243023452086d710061d0c529812114fa3b0c499895187622e9a090c8a1011a1b5c3fe879103ae04844a5ca8d117f2764073412183ae02345208a5312660b8c5668f09079613ac187830d0762015c1d48121091920a60468a4110521b5c40186e70fc2023453e88a1117e2a34473d26f01cd22fe4ff86d70ff63f0435482e311d612541aa89ef201a3c7486f853b14e22fac53148298fc2023445088bf151a20a407348bf83ae1aa40be48a1811a448a3f0c5df0fc222846f386d70ffa1f0442a80e69143267436b88658ffa1f0441cd10701cd1f860468e1a8fbb187465047d98692288224ac337071d06d611d82bf071d023e9b58351218102363548059011a023c24a859b036a178c4c587d91ce60f0498b86a50b360cec12b8e2b1bb91f66047859b092a06d4306926b10ca1bf23d5c6830d76213c2388be10f723772391c6bb109e11c44b0470d82260c9a24ac08d0b01023e04784948a2b0d1c51141638076058a24ac08d2241100e0579060863319e4668933c85c311bc1e08e1d016f0f241e08e0a811b13dc05b808d00b21aa401b82e1080614543068fef07920f0418c8723092a018c14093170e1a009497f85070be610fc1af470d939e00ac1f985f2892b12542f943198c1a3fbc1e083c90d06)))) (q (q (ReplayFast.packedGroup 6 0x3ccc6c681911e723c1409890071cb106466c6805706563b9405981c71e7611041df8f331b1a01247968e110176016c0a58f3d054606442ba8381102e17b423282691e02105c2de821a8703067c0d18ecd131e3a720c8c1dd03be06441bd8b62865736340de81331e7204b472c871901be2ef479983e91e6d07fe07484bf1a0d02ce79b80b31e720fb46c640b3814602cc2e9832a8167028c65a8cb708161c0c799856d073645b44e885c3160a175c25f84b51d3a02cc79680cd0e3102ce0258f3b1e7a3cdc059809f01420274162864303fe384401f80c9262e3b941bc838d1e620e0422441ff9e6e3cf432182a3058a3cec0d1804b088602cc0518cb5196e016c67e84490e4e3cc43158b811e5232b40ff8c5107322cca381c3bf1e6d102e79b90ff1e660efe1f48d8c8657363479b83e90ada3cca18ec08508150b563419234855342e41c741418d6e1d3c5c7413da4d632a204bd3170655024e008898c806700c4049907704ad004635f860d002200cc2de8285087500ce0089177135e442445886bb0cee19cc3358675082e18341348809077e4c4430f8625009a025c14c85530cbe00cc8d587a10db61cb40cf813c812f45dc312804d0d7609a414086db0e0208fc04b90c70e59025e3098643102e194c4c0814112a500463398f5d0d7626bc3068269165a0a5c60c825b00222b74018865f0122036c30f809716aa0d54618831d03d60b5438185f90bee0aa40258744965b18345964b5583261fda596c6bb0d7e16f4804843095fb118c92449af935e16f47a749db8bd200da4dfd14d20e126be4d78537010a2de430686830d8e19d433586730cee40049868809004a2c640c649af80d202624b2ced70d8d1abe0e186ae92c3075c29888c71cea16a2349c6930c2e48ea404c6830b821af433f421385860de20f8cf431ed6090c6e540dd8b1e48342c486c50a6207c45ce90c7005200742e984530c9e084c06e8c9483e3162435f858f16d625840f843bb8b7a0f2a0f8c1f11012081c2c485251762483453c8a4914b6259423583bb01cd07c640485890a4a14c4362920d0b1e2a3c4658a4906a226bc107893b0c9e16f42f18cb91b4e325456a824322fe402c0f84965976216242988992901348345d8880912ca2afc1e585890a622ec407f89931cf239ec1f68d4e92cb2dac2c785890d7e258662090c718ca1a7c0138479099a06a418b81169013178c40485890d8a256e2e0859d218d2396270904e91c74b4c1f0802702361db213bcafd04ee239244ac01b2665033e4418063019d216e2858568801b1424006480b88aa16323f0c1d30161014e49d9339135d003e013802300521aec00187e10c82202c312804d222e00c406d865f06e241cc71f871b138a0184380837b012241949a681ed17521bb4134800f0586220c02988950de24364865844513d9003e13480910e5a251c2de85e90e961b4c01b809b001e2ada405c6bd228e08d416086528fc3095c3f085d30c6d1f863f086bb1016402432f480b8fc2189439682ad009a00a438091170062036c1b8871b070e111c048934d0fee432c0f685f70dda064c13487448fc31aec0148c270fa91b6629a840c8d5f13a4644463588de13ec34f8275258e0f0476545d5840e0482166c2cd0ba918ce239846f07ba11444188d088bab2d744ad82cb137d138e27092cc83c33e640f0441b8422083c01543f393fa27dc1b389f8873319fc7f980ed21ad0d4e06491e085cb0a7c11f903a845307a436c823f045108ce3e981c904634074516420191c6070c1a98b5483eb07d435280a6839f011401f86fc814f073c30480a70a6a1a1410086b10ffa1f042fe83ab2592129a100c6090a6a1a1426792c711ee2c7433a83ab25b62eb49a484e2839f08042d382150fc1029e05385a7040203e432640a7840207d429a85a70d52029c2508675039e04840cc8214839f14d4250847308de19d407b80f90d0a0cec43182311fea0f72053c20103ea169c35481cf07320cec1198023014e02a4357423381f2169c249868503ea073c354820107320cec12b87b9043203dc60f823305ca1602119c0f903ea073c35485a70402124c1cc833b04ae03dc34287b9005608641f9823312c90fce34286a90676095c07c91d707b206743ac92db0116194420d8b3312510e6609092190429073e34281f501f203dc24982010b4e1aa431a863307e60cec31986350926169c35781cf013e4c8c1cc83d918510e662ea8322839f008c31986350d0a095c0e783d90339073e05881cf25b60e640d98cda8d5f124c29a86af165a276c1ee46af81ee03e434284af262e00ac4b0823125d22ed48fb43f3824231ac10a86af175216a497480791ae108063ef820115d2169c0fa83f3101640240188099042e095c1a0830d0cbd0fce34287b9201200c404c909307e508062d381f52012181c913853510b63ee433a8685013208041f9c21507e5350e6d78db50a1a35aa69cc4c31ff10d9e268854308d20d9a699c6f925a610c24e7c52f0c0e273c3294cbf997e0f724c6c6831319308e4118c229883174c62049e581fe3912240c4811fe510d60988435025638a23aac0ab1a650f363aa8df713ca0f340978d5693cb37dc4f28d4292e7135c26e89729a67027c1774bcf979e2e3a4a0c28b05d5236646c894098c7318c2e54d1388ea3612674c11b252a) (q (ReplayFast.packedGroup 6 0x2852232ca15225e2a1c36b88030dce2a0c4d78a3f108a039a227ca150d5a200c3738a8314fe2a1c91f834b118226bc586442b94fe285489791fd0d5210ac1d5844f1e9e169c3e9444f950a2a1c36b87fd0f8228fc54283b30baa16c2215ccd71509107e35891871ee5019e03381de877f39b435b8e80874f1adc6d14305863a44c2160c05707e101b6299806c83cb08940edc005036b43f40da41d9a3fe46420ead2af0c8d05ce23885270a4210a457d4149961e023207ec17317ee3c4205dc1d7117d00ce68f91e30725008605d80210066332c07f85e9006600842c78639097e03f466589eb0676334a07ec0bb0bd2008401986830c9e3104863858d0b1e332c25e84bf003a0e9c23c86bf0cfe03f46698141866e0c1c8c640bb804200cc99040518616046a010c5e3182200840288d2b0bc600cc30283930cae194a028c021017615842b1860503aa014406ec5e3263501462f485610ac6075401b80510c0a02c49948ee08043008400b801f0046178c68640598a5a13e42c840518bd200dc01987ef0a5e181434180510bc637cc36381470cea19cc33b801110120c141df40518a5e181434180510d8d00ce302868300b217a4019852f0d8e00dc028c0110a8900ce02885e9067600cc298852d0b0e18142c180dd0ca6014406681db01fe06a413f40518066161c2c180dd0a6227aa019c05900a2075c0ec91e119221aec227803280a301642f185e90c0a014432980bb041e390c98d80371dc102ee2f48e8c80a301642de85e30c0a19042ba91750c9e279c1788c910d762b7485789570da61b6c0a480910aa61894947841f0f16014402f80bb009a1192036c01126f101662f4806d22f601b434180cd00b200dc0ed81a90c0a095c363891f0b0e03fc13f405980b2075c302868304ae1b1c4c6891f0b0e05047aa89931cde39b41f68d4a80b301b41c486830c0a37cc17181d7019a178c2e089e70ce616743278095131a247c7ea8fd916de016407f8993186e39c45c6406d8c0a1a0c37181e500da050481741e58c0a1a0c1c38df30ca618ac648867300621704918842b22ce0792036c6050ca601b41608b33127501b62f1806c8dc7181432985e30c0a00dc98d84d503b518e62c78c0b0b1918be2c180dd0ca518ae2c3858301b917b653a8daa8a9f1a0c39445458c0e16f42f192b7007a22a2259d337124510de9118a908817014c64e43bf8c0e10dc31c8ab0863f2b8c6ef422b863e08aa1ccc4b30c5d0c7629b860f06390e3607a89f6870327e4504854b13f50d665028225127106867598aa30dae1ff43c893150342296415184eb17460ec452389af22690a8e98a868305462a0c7518df30c1a26b20b7c16f261d0a8e0d08a59054644d455184b114d20d6429d854486b3068452c84e70d6220143c382a3244a291a195c5290c161aec5a742ed86b228720d0d13505460bb45468535148e068454186851d66183422d86db0d8d0bb60d08a830546219452341a189ee0a8c1768a77065602340d0838124361aec29686850b361c8c9bc86ec87030bb453b8aa320961ff43eb87fb1f822a541c088ab24d2039a1c0c3f723d6039a0d0caa305da29dc7718a69140a068450e432ba5c62a8c3448a8d05460caa176c2a315461a241768a8d25c60cae0908f9101cd0bb6151808d154621b482588030ff61cf47e09135065628cc92b820f05da29a46a484f90b6e2e92195c2a3011a1a24434886b01ce153c75981d70a5a0dec103826926f224e40018249049a1fdc5aa829f018627b2151d13505462a8a176c7fb1f82350450e42a38dae1ff43eb87c10d12039c1518a8d109628ac5f842a3935e3aca131c617248d091e01d80e102f603ea10dc225000907fe2358c0883c71b7c84292950a39071e614811901d612920c8c03f0ff1056e4968209134105062978531173904160a08b3281cb3a5c6bf81271db903467288e63048a352a059c39505da0e4204bcec90b2101a60ba90d4800b001479b40678a1214d4663405b81fe03ec07284a080133f5c01d817f02d2056c12340059b1a00141f48f32800b00141958ee5196a32dc0048e59024604c474e81911e7100263718168800b32d465b83bf1e66001474e8009015a363478281231cb212741cd8f6d1ffa0f7c2cd92fb1779002600280091e0a3632004c05b000a3a740258e1101760cac77280b3196a32dc6c681231cb242bc798806703b6078c621815d0302161476686c71e76035c004406786563b941df8f3300b6001474e8d8d02463964857849d0086019c585810480cf016c1958ee5000a3a7465a80b3077e3ccc6c681231cb242bc798804b1c2202ec65b81dd02ba05d44068ecd01ae43fc79d80098882234c79482b10506098a002c32b1dca00247648e591c22275476681650352046406883bf1e66257437c8f3b000a3cd2004c32b1dca06a4004825300cd002600480679cb2363409884bf1e7100265e8832b1dca016c1df8f331c22010c1cd809700ca019c0348ecd1e523cd440d8d8d005a00240e34097808642bc04b405b9b1a016c1f68f3880b70efc799832b1dca32d465b805b1d3a06460d4839b03fe12fc1f0811d10c63fda02dc191077e3ccc6c6832b1dca048c72c81751d9a066c24e8e111b1a0124796805b0296095479e8f01166623fa0c8c3bf1e663cb40c88643038f052c79e4191877e) (ReplayFast.packedGroup 6 0x1aac54a91cd1cad0d9e0ff813d176e2a642a181db14aa1ae4343866b0a66320c9028bc101ce4b1454a41db976e3194532904d18ca2edc35c866f01fa2a6450081db118a280424180ff021a31e426b8e350a76150c2a58c1501b22e6c53941db88d203f42af81ff0a8634845fd40fd976e03f40ed83f31532295423c84d10abe07fc28c836689a303f45db83f30a9911e607e8bb707e615345db86b901fa0fcc52a8a9903b619ac2af8bc103fe10ac52143f381fa2edc07986b90cde4b1c4aa41db81fa04f65db8c6514c903f66328bb701e61ae4337904d07e603f409e81db25a612920edc1e512e104f609e83f30d7203cc3378bb718ca4134268866510f212940da8005044a076c23c85e90b5911e649c846b08f1134607e83f3209a2edc0da8005044a24aa09ecbb7209a06d409e84d101fa0fcc35c80f30cde2edc632904d000a0894453866516ca23542b4897909ba3e32268c0fd07e61ae4079866f176e3194826855f258e29442a181b5000a08944a284dd09a504f607e83f30d7203cc33784d1258e04f44bb44d187e62edc82681e5115903f607e81db87e624f409ec225176e41340ed40fd87e61ae407e813d09a2135c086821b101e3aba268c55f0b0504f607e855f18ca03d445e40fd87e63194268892d027a17a453183b714c603f41f2c62301cd04f61f98c6509a224b41128c6514d207fc2418bb70d020f942728fdd17e6497409e89a10692284209ed04d191a04f411c8f4289a30fcc632904d03fe13442a1810d09a734fc7c643f389a6203435c80f30d0e19bc5db8c65209a2804502861d07e6199443c8b6503fe27d45638c0287e71f9c1f944d38d7203cc3438bb718ca41342f489f91402248c4ff881709a627da40bc5e90d7219bc632904d10f212942d6d2f31579134e26983b70b5920368268a0887e71ae43358bb718ca41344fc88b3141228042af81ff0ff2281430e83f28ff317a45e089ff08ae27d23f3d04d07190f5626e83d48f9b2fac1ee47c59c4a039a3cec00f25d11e2e30b8f808ea718241718f09055205a412b89208e5314f447e47278b0e4de2381c7031d7e36a2381cbd317b510d638c84350e0604945eb47239d4e048c6d4471997da351412282431c951c0e21a8ebe8dc705d407f46af844a2b4a356cfe318462ca2235c4d908d51aae06c84dd10661ecc7e08a9912fe286234dc4dd1a4d1a2e42580e68ccf465c5e3405b87861c4454d804100b612a231cc32f04ad18be2c3862e8c571c6c19645d5810a3d3c4c485fb189116be16792848b5724ac2c1c0f51145158e66c8561876616ba2aacdcb1d76048c1df455380860c0c07d8cf10b664bea2a2c3b319e23e7a25ec53126f111ae2318c2a860b199c18244658d7626fa227c0f50d5d112e8728cdc88570ec458443c58a6a0f121dcc68d268d014607480508337066c99643af83422a821a1c3a3089643243e2421f843e3f4218bc83b21ed0b76279895085870b0c16e43058cea3eca179c6850e450ba66548af685af1aec0078ece84470cbc38a42218b7a2c6c46340d981de470c0be8a8303fe2a14498801513fa053c19b8a7d0bc629fc11282f2802b07fc54291c305d200542158a7c802b05f454191c301de2eec07791c302fa2a0c0ff8a8505d229fc34584f70d561ff43eb80d9002a486206cc0ef0d760044182401581de470c0be8a8303fe2a143049379002a0234463842d12b5005607791c302fa2a0c0ff8931150a0ba427b805714fe1a2c35588030e7a1ff43eb87910d060b8c1bd826910ae216410385bd0aaa0934124822304420d0c528850903e246046e080c71a160c5c1dc83af05ae1db43a980d900290d0e1748a7f01de05f454184131dee0c165378a3f01ce166464242e982fa2a0c2f181ff150a470c0be8a83150e1b5c40180ef05c6182453e85ab01cd07fe0ff80ef238605f454182e9209a0c1418ad0e51f6a23aa182c17d150603bc8e181ff1262015c174904d14fe27f411282f302522a1c6c7835d142904a61c384891ae6365409781291a8e463c6ad42f3845a122400242e982fa2a0c8e180ef0bd229f444d86b71262015c340860904ae1b1c8028d4b05d228fc1d98dad09320f2a174c68102fa2a0c07783151c0a0ba452841ff82fa179c541417d81ce2a1c30b817d14fa165c0ff8843147d07fe0778a8702fa0c1453e417d82fa1794542864108ca03ba0bec0ef0c1a1a0c0be8641238629fc30a81ff150a0cbc82684cf150e18dc3488d011eee1e4489889af11c2384c41541ff94fe1904077868b089d05f60be8a8513fa2a1c30b8c67142905f60be8a7d03fe03bc179813d147e27f432085e514fe08e422e89310c2a089431b8f4485e707fc528817d14fa27f40778c8d14de24c423585e514fe166430a869905e628520ffc0ef02fa29f430681ff147e004449041ff81de05f453e860d1a5a29bc1fe817d14fa27f42f28a7f0f9a24c20bec9fd2386053c542834314c207fc543869b02fa28fc2cb8617108505f6077860f0a662a1c50a835d02f907fe53084bd147e298452880ef191a29bc26b81ff0f3a1f9c54341ff94a203bc3c881ff18f6230225eca510b2e135c4124343a386053c54289fd068628fc22e83b30f022a1a1a1c0ef191a29bc25e853324822a1c50a83ab06ba1a541a144bd94a22a4c7dd41ff8f221d5c0ff44798696))) (q (ReplayFast.packedGroup 6 0x4a40f2936a825311ec013801902522ca20dac0e9244206d221ac0f30d3e10d49b58b23024a174221ac46f20da2ca213bc0f301a241347da90ef0472439411d90fd0036009401480a1015602bc12d8117089631d413b936a82b700d4826815b1f6a08e4872823b21fa006c050825b08963bca1f9c99713320d744d8425b810e096c04443018b762f7410a423d87f627a41c9415b81721a7c01a904d02b605e618180ff07be2d142378e7682b700d405c81790d3e2ca40ad84c5099208f482683010dbe2f7c29185590d020fcc012802701d203f433f85ef0b6a32ea1f9c0d1209a0fec4f48acd0bde4de4219858f0a710c062ac86810602045c056872107bd0c062ac8681004a009c3a880e907be1c6433f92510bd2169211ed04d01a208f426481791652163c02b8a931aa508f62ac838b03520fec064871903ba006487a8751011214bc9bc415b817200d40bc815b01a20f341c587030486354c6a783e71aa105e634f80d1209a1a042b6839b015202b422881790ab208f408b84cd08de095438c824b87160f3211ec47b099a03a462790f282f32254021842282b702e434f80350d022b54312839b02b605e498f415b9a8e39741f68e5a8253378c2d98baa817329948268057017227e4112904d047a365409781251ae6347c6ad40b994ca00d4068904d0172104402b86811aa6156427986b515c208946a3823b217a3d4c1e640b994ca034482689f9044a015c09480b91a9a3d3453640b981a2015c8268a6513f20894094803523fe02e44d0873914c6008453482cb04961cdc39992ab01cd02e606880ff0a5a413405c815b239a17ba0adc6750062450431284a10c420e2c46f40b9a6f2016c16b4035806a056c2f38a6502b600d42f380b901fa395a0adc0350602056a1e2c3fb073303a45a84381886a2e3a1acc4631b950c5602b8a931b950c068268301152a17bc02b863514aa13b437082d5148611741d883f50ede1e0c3c8929f0ed6121c24683f714e6119c07987890a5614840a881170aa90c062f28301151a015c18a86d90796296437284ed1b810c56546868106b213b4279831514b10d663708e05042a2fc46c443018bca0c0402b83590abe372c23181fe86b313b42798a53062b275c06c4301862a0c042af821b8bca1b64549845d04350c062f283150db20f2c180805709da0edc6e043158abe179434081ff062a2a4c3708e05042a015c2318d8916ae4db218ac0e70d3e09d423785d309e6413406886810c4e0f1429b86e11042080c21480571e950c0636c8a388437179420b83b30db20f2c7cf415b8436157c180860f0c16085402b80ef09e636240ad8a6286031a0429b8e13104215a456386f08437157c02b80d909e6372c231845b16e907960988d2e82fb122447741738532269414840fda18e486205cc69f209a1a040078720806b05cc2af81ff006a2f0427986e0806b03f40b9855f0bd2170c0be904d0db22a4c0d58035236a02e4566821503ca130412941e59aba33946ca8225266d05e606f8ac125f502e6068838b030205d40bf8399171d00d606885c301fa05f40b985e90db2157c54981ab0dc20f2c0ae904d0d0207941c581cd171e43d410a811704d218248e6870317b6359c3f881791b2a370469e8d6f044a00d405c86dd00dd07962e1904d07262b341e682e70dbe061c04581d5803200740dac4c1022d06ae0688387070a2e3c87a840713d20f320b9c0fd01ce170c0be80d10c6e06d40b9838503ca06aa0b9c1b50b8618dc0be904d02e60e4c16281e51e920d641128a090abe07540ff87eb0fd21f5c7e091eb233a0fdc29d8541260627ea0f2c55f09e607fa0b9c0d1036a170c31b817d209a0e2c0e681d702e606aa0dac5c30c2a449a0d5cf491ede090c6e9417383fe16642e184e902e60fec0758253258e283c5568a5d13ee0d74180417383fe13a42e1863702e62ab44fb82251d4204ac0d541738d3e1a0429a827508de2c74950817502e6384a0d5c5c30c6e2ab44fb82251b2d05f6826813d847208ec01484ca81fb41344fc822501fa29a45368f4d0cb903f682689f9044a170c34085e914c6015c39c89a10c120c546ca862509e64b6c06c40d1a09a31945db813d01a207944fc40d1976e319482680d10586248a068c17d0bd204f407e86b90cd62edc82681ab01b2157c0ed821501a2086c99b84e281a308e444a80d083572edc82681b502fa04f435c866b209a086c3fc88b3035639320bec3f3027a319482684d113f228240be8c3901cd05f6632904d13f2282409e846b02fa2edc1c0852518e513468268c65176e04f426883f283cb079449644d1858629b44968f4d17fd0fce09e8bb7209a0fcc502447988f20fac1f38dcc88f33e841f68dc281a3439487e80d088230c0c1f04379a1ea101a161c4e1021a238a0d5c22d1e1206ac161837887e7079449c43679c0a379a11ec3e107c600a411e41db8d023fec3048f0905c618ba0ecc4110c0104f61b381db176e295435c866f0cca4134500813d18ca076449a4367827a2edc54c81ff0a860d9c52183f3151217a454a84d908b62dfc7ba8e3887e707fc09e84d9176e1ae4335813d209a280454c81db14aa0d9c52183f303fe150c632920508f2149c5ca447983fe04f45db8a990a86076c52a904d14021ae4335866f094247341d5854915290fce0ff85430a6a) (q (ReplayFast.packedGroup 6 0x36426e84ab158e3a1c06480bf0d3508f601a822701b2137464684ab19062b1c2b48d22844f3234307852f236200d425580d10b1216443fa8573070e1134018421b9a3e42142c5420b8a5e00d4255821503cb17940eac60b1a65069e72a8b2512b1060e2f283e082cb354c6b3810d019102fe255846d057a23b2044c6f10dc212b42fc4087810e03fc05f80890a6e00d4255904d23fe00bc3a785fb0dc2320c0978d891e420fa479140bf806a12ac3a78178811303fc2038751135e43d2043c0870112225405f8b8500822a6a05fc087011200d4255904d23fe14cc571802f0f6202fc8a08c8302af339c097d191266d02fe01a84ab017b3ffc1ee40b98df210ca044c533094612a41e186751906085401a84ab209a4a54017919109c24cdc72a8e9b02463622043c087209a14cc01a84ab120246440174087806a41342708089168d01be0868d5d1acd00be01a84e100de00bc01a84ab209a02f404391ff0606022405c8fd912461f1475c40898dc23b52043c08700de00bc01a84ab209a02fc94a8879011102fe0378b65017a021c0178035030604341e68e3518c23b5449780bf02ca37e43bc876c817f04347459233034e07fc37f8664817b00bc48840b9805e0c0c5f4806e810f00bc451406f805e228c037803512e600bc2d580ff209a12ac49180d9021a070c71a8d1f1c9101be01785ab01fe00d4255904d00de24ac49188a3021a31e471a853b0236047468f8086811300d4255904d0236347c05c8aca810f2b2c2c58019013e14bc044406f806a135c495402f806a138401785e5006a4134491810d0956238a017c12f125200bc82680350bce060c25582c2805f02fc09780350956413449c802f252a30548ff811b023a24048428033258e061c0138b13015602b429881571212103c31d857700de372c7a5842480df04b4043402f83aa0574068904d06f600bc1c28ea700de082c74d80bd1ace079414382d31d49082e1bd904d01a207541c28ea704d205748358e9f1ace079414f828f044d02f66fc8ea7040e1f944a1829080df07540378938805f075449c802f00df085474d855f1d7611843e9402f83aa02fc630839304363a6c01782691d2205746b380bd03ca0a341418df91d4a01bc0f586f30e56082a0f2c0bf079a0754630812f11c246d41e981e4843743d414583cd11c2101a017cd67005e00b474d82891bf1075601a810d0307413449140bf81a204bc01a84ab209a1a041bd83870716347c0e9818303aa09a40ae8c611d6a3a9c15080bf1d36359c10d82279afa37e210dc28f0fe102fe1508c6102ba1f6c6fc817f02ee1fc41438d671d1602fc60d41838956347c0ae821503aa3a6c75a8ea705421f6c6fc818302fe25d425481e58aae3ada0eac10d124506d68498b03072506ae10a8e351caa043425941798dc20b5201ac035025224b2097c6e10d020d9a094c035025204bc494817903fe06ac2f486d912560f2c96f41aba09a04a4494817903fe248c49c8461035624d449e86cf06ba24920d5c9391252179410d893282f3157c094412f806a04a42af8681025207fc27986e106cd04a634f904d0d0204a418180ff02f2179c2f2893912661ec40ea81ff08c613cc37089111daa1514494412981a2228c826812f025224ac2d584ed077e052c1cd82551d1239540d581b51272179c2f4921921ce194c5a28bdf121e1ef41c5912915e106d606884630c860364733838b0cb506ae49483cb08ba17a449c41298d3e3f8c63f892903fe116c0e184f30aaa3bec09483fa825f2ca449585ab09da354c043ce7b07d23a0201ac035010e04bc2e681b503ca31fc125904d0192015c2ed823d0bca1b846ca81ab044e2f8a125c057036a079463f8d53047b13b48964227a09a1a041e283991126163a0f2c1b50bca07fc0f285d30bb6413402b84f31aa6365435681ab01922f8c4ac84c9044d07962e680d103fe06d482686810bb6045c264805709e61b846e883c51af215e46e541b58d3a0f642f285e70d021ec42ed85cd03aa07fc02b84f3036a0d6446441d58b9a03fc66f889d02b506d606880ff0d021b845c792fb071603ec6bc889d038607fa0adc89507b611bc07d80e325f60d0c56d900f25d104be01a8968822f0f341c583808173046c019801926e9021e01a904d0172056c0798277010e04bc08b85bd008a08542d485ee825f021c079803d025e16f45d490f0825f09dc079904d022f2ca42a680c9044a2b52064c38d1165021e13b80f3209a06d404380c9058a032c1718281022e153416c914b0c6e18544ac8b3d0d22191c3f687e90f2e3f049558be7067a27c208bd2b516362ca2064c1b501e61a7c826812f01924ad45948b1b013e045c094c0e9025103260978277036a2e3c043904d0a9a0324276838d11a10326083869f01a2413434082250d321894064839306aa27a417f847b01d21d6c33f87650b261722064c0c907f63f8400c825b01120a1c8d8412f84ee03cc1c04087836a09dc079904d010e2e3c1c081d5025e0ea20ead20f00320fea043c0d1209a0e2c065808703aa03cc1e641b59de606d446385ef0c1a079479385ef209a00946548e0f022d079606880f3049506d60da9353118e17ba0dac27701e60e04340904d0d3e06d40f2802504c9079608b80ab0e2e131499541b584ee03448268435036a08f4079869f171e) (ReplayFast.packedGroup 6 0x3b5417b867b0c1a2f1405b85c106a6045c1c58f530111045e33d860d00460bdc33b80b70b823b545e2835305ea088c15482e30b8e17ca011c677014a008c08b860d178a1c1427a4117804607846378105844617d2011c0230cee3b5463f8d490a5a4de467840f1973a2bfa068c02b1f3203ea02ccb9d03be0cec0e080051dd63b746bb8eed1c0e090420e896e803f0a940688aed0d4e009c00f8019004a108c2289361020a03fc078871b21ea1d442df83c3186a32cc02c8e00820b11ec17b80270d4e4ba42a7932e81e30344576801926c2041487a85e5067503460138019003e009435380d11eda4bcc3a0842308a203c435e8adb25d2432438d8b07068103c6342853301e211ec17b8ff6820b11ec17b8bd104ae1772068c6830032044c013801f004a1a9c07f82a5093e108c078880102b502fe34183c70b6e11fa05ec2411e3d02263388294810f12dc59c406fa2860e5201acc3b187a1b1a017c0890bb601bc0448087017e00d425580330e9e179434e904d0d0200bc87a82150dc2046c05e828f05e245fc58384811c260d4c1e640bd806a12ac82680890bca00bc87a811b00de021c05f803307961d3c0ab8d671e2604344fa402f817a01bc01a84ab01a202fc019874f010e00bc82681050716045c94a8c1502360474842818702d6009c0568c071bfa069a08bc0d1005e01bc08b40bd80de00d425580d1005e413405e811b022d02f6019802f017e00d42558105010e1d3c340801926ea303c7098569158e301a037c035095602fc01980890e9e1794043802f209a03fc370837900de05fc0c2929b007620840128c0f1dce2e3a037c06f01a200cc01a84ab017e1d3c370904d017901be0688033011217941bc8035095641348ff8087017e0f2c3a7802f020a0e2c6ae806f1e262b3c6e04157805e03441e6838b17b5022606886b5006a12ac05f80330e9e1b8482686810e420f82019c0350956034434080330112345433a867d13c2021c05f85e701122f8401a84ab01a205cc019856911ee41340b4838b0306345433a88e102ae00bc308829103f6059423c8c0682e700cc0448d1508e62f8401a84ab017e021c0b985e71fb215a406c8ac709e63eac7d384631c9d05ce0ab80330112345447b80f90fc64c2c826817d1a3a19d447081b505060a1c0b98392830702240198d15006a12ac2398182811300d4255808902f317949694089a09a05e4043808903f6055c0198a45104608e46138ee70bce0b5c4708611052201fc0bf8fb9258d05e606881570066413401a84ab0a6a2404043802f02f217941cd8cf1022d055e019853502ae06ac2de84a08357055c01986750b7623820abc033042a055c68a88f70cea07cc470828b17c202fc0178035095605942b484791b4e2ebc56a4165817e00d42558ac682af2ea40438fe4806700cc0438157008a16f443b415781a21ad40ab8035095632840c14157a09a00d425580bf00661a043d884a9094a33a435f867d079a3ffc2e54033806603440178035095641340ab84a9094a1afc94a80bd022d055e0ab866d006a12ac82691ff017e00d4255904d01b22b1c26e8ebd021a22cc0e181651df9069e25588f30a861ca2019c03302f300d425592d2806741340688087006602241c2802f006a12ac340869d02f20b5c2a98116811343f48a385e5104500ce0688157006a12ac8268033034e022405ec6810bb602f20d3c033017e00bc01a81a7179d00ce01a84ab209a00ca0d3c4ab1ffe45b20bcd29523fe014467485b31bc5055e05f80350956055c293856882af055c2398035095621fa0abc12f010e128457d8035095602fc2b4412f932a375c8e984a2817f02fc2968589006a12ac09785e5182104be05f852d010e157c01a84ab12c611cc43f40bf8abe00d4255904d017e347c842858e817f00bc01a904d01fe02fc8c880c8817f015c2708d52817b08ec0579098810f00d425580870a5e079482680350956021c297821b005e02fc105812f09c5021e01a84ab01a2413405e908501b2137405f802f0d021b8404383cd070e0e2c50d81571042039c30582150356045c39181fb183615c41f98455089a09ac48d8d7a82af1b1429b85290ad63f5205ec03501b21374255904d017a1aec29481e302ae05e45e080e7034e02fc01a904d041226644cb88071361082605f8215006a1374017904d044e339c99b8437041204343658a16844f02fc068802f209a0e2c7eb8b8f03f62f2a0d3c0d1017e08540178035209a0f340d58117070e0e2c39181fb1436306c1f98251059628720abc0d1017a14a482680350956078c35d80d909ba02fc017866d01fe0f34410922f070e3d4c7ff860b0c7608540d581a726d6082466c40bd817e00d406c84dd017a05e410a8537209a12ac480802f02ae059601a80d101b2137401784ab07162b1c79240bd806a034406c84dd017e00bc255904d017a47fc07f889506e62a6c0b2838b1ea608d45c7416589ba339c860933703862efa05ec03501b2137405f802f095641341138165079a2b8c05e422782360474012875101562b1c11a8c06817f00d4255904d191a089c06c84dd047a14dc29980ff0496059468f8b71225202fc23182d882cb03fc01a80d909ba12ac8268ac71a620592125c23d0a6e14cc07f86bf044e323430780350956413434090850ad63f541e640bf81fe))))) (q (q (q (ReplayFast.packedGroup 6 0x479410c406380061afc35d801b05f611bc25583d907b6402497480631a92129c2508e01029a12fc45890d90bf21bec12b86f103760c3422280d71c5a189432f82851022419438090cb21c5018e237801b0d7e479402783cf25d21aec804800305f612ac03b8e0100c61d1c25f85f90df6156412b86f101a6018418681a3088a38b4312865f050a419438090c321c5018e23786a7099a044c031407788de006c35f91e50d7a13e45188c7f13ba022415a82bb196100ae12b8ed48037006c027803305f611bc01586bf094e4c4c35e826906f60164149829922ee1884312861f04ae1c0401882e5053e0e1c47c90cb20fd019e6aa933c80b30b8c2fa402b8056008c23786851fed00ae027801f806617c200dc01b0c12013c01985f48037006c041807700b2007c055802319aa013c2d283db08de1a145a0802b01ee0384353806708de14cc3a4843109721782055c059004601dc66a80830d0a168c70a8ac08107008c03b86a70d0a235a03bc059003e013c01982fb0956187c36985f90072012c03b8029072e1bf483d88b10376340c06b87070daa07a40f581d10c4901de12b86bb00ee020c7f68031061a195c32f86530be9020e2fc82570d76342c3789009034600c44a7830d0cbe1c0203bc5f904ae1aec17d84ab0b864024018830d029a189432f81bb03d21c0414f8662803f2d04027802308de12749bf839b0a7611445a283cf003e1aec56d92e90f420a4c15d8e010372277200fc46f0d0a335460f84af003d01665a0804f00461a9c237868502260164021806307420f3c015820318ee0222031c6bb2012018a033c06702c5018e12b89e90061016602c846f097e345202ccdd90037006c01d86fc809f008c0278cd500c618345a08083022602dc2ce8e0b113a0c6402c89e9022a167c01986fd00ee077419d8acd1fdd020e011804f19aa2004041849926f1020e011846f009e153c66a80630c1a01642cf80330d4e0cec70f8fef0c5623aa031c023009e16d466a40598046013c66a859d0b3e11bc2a7860d00661a9c34283270226018c29685330a6a149c19a80830e1a02dc20d83c91c3e02ac01d875300b102ae011804f19aa11bc2a786850d4e0c9c0898083016e12fc5944083802e1f0a031d379009f095c027806309f200cc01184ab015600c4186830f00220bec06d80830bf238b4312865f00c205340b4870103762d54865829f01ae438c4a7843d1e3502ae00886bb2015013e03184f900221aec01980230956170c805825705f600c406d830f061a013c2fc86250e020a7c0418af5029a32a40dd871b0cc607b4048408384ae00c4186862501b6013c380829f061e17e403086bb05f61564069833b070e2d5486590e3129e111440c86f080c71afc33980110d76008c2378e0909420f04918803100c6095c18783db26fe2b6c7008b352175018e0558256806713ec031803307860f0404186bb0e2a179491880ab80620c3c83440838066183403184fb004611bc66a854f0b6e2d04170403381064ad427d846f1bae018c04480330d761bac04290091c46072a019c083256a018c27d846f1bae008c04480330d4e1a141d091cd265e262c97f820318ee33c2044c01f01f5020e03184fb00461a9c23786850d8a1afc2998535093e33541d080830f72073c5d540838b4a24fc033c01b1025018e27d802308de490413a874916521b1435f8cd5112a07e40b140238cf60bdc03180831ce6008c13a84fb01f62ca2011c67b0106183473982f70cee02242f9802326f602aa011c0830cf602242f98e7300460bdc33b80670fc602ae1ec8e0a80cf020c031867b011239cc0338d4900460bdc23787cf01f6056459484a701e202ac08440f182820e52055d375015622fc89a40ab906a058448588e91206241c3bf88fa8113020c01180891e120c1c566408993b64482041c08300ce018c17b82f508de13ec0448d171651020e03380830cee0412033c06305ee0bd4033408385ea020c10382190112133c08b80631a92008c055830706762b342fa408380c60bd42378083094e34ec0b1408380c61f3c6a48b9d00460bd436281630dfa2ca40418281019602ac19d8ab70be902ae5cb81c11e1217d2041c6c500c6352401182f50cee1a9c2378685160e3d7c38d8e43015602bc1c981090ade194c19d8835260d019e299860f0872020c83e802b01f60e8c4d9406380ce0bd417b80f100c6065a082c1990be903c603382f505ee065c0ab82f505ee03c40828a4482af0bd430685bd0df9041623785330c1e0c7c7208c6b0df903c634286770932019c27d8023093a063c17a80f1020a1b1a08bd1231f964472082c2f5191503c637e860f01e1019e01182f50106010c022803f039e022436284fb031e03c2011c10505ea008c041808909f6227433d8e730c12073c0ab882f0082019c171811682af00ec03b807f00ce3d4c3388ab6820b0bd40118105010711bc30780830626010437e410580460bd404484fb0cf639cc2fa408988de375c3628535039e2ca4384816280470bdc17a8023005602241cd8d488113022408281df0c1a19dc76a81570db20cea0abc715020a1824011860d0bd60bd417b85c6820b022433b88e103bd022633b8ed505ea022408288e11ea619c410c8ade820b18240448104822f0bd433b86a708de1a144708b071ea63d7a044c0230cee) (ReplayFast.packedGroup 6 0x14b41e1860b1f5d00a62f181a10052040c1a68a271446137c22e9287124d040e2f181a10052040c5368a371b4224f426f92968207039c0cd8051017614b42f181a10052166c0a4805f0ff63f0440186e70ffa1f5c92592850a760b14081820f036a1aec42784710bfe14746ee82e9049e091c14a419b8b3601442dd8148828726c4081c845133902ee2f180bb034100a60e0859b00a20524103868300be200c373873d0ffa1d5c3fd80bb0a5a040c306937900da13dc0738df3000600a45368873127a29ec5108a4b0d1a0924126845908da0ff47e3845d053e07bc16881430eae1e0c7d88421033e0eb41da819a805314b48a989d906aa075c0148030820702ec2ef80e71de6075c4ec40bb8b3601440a486a500be20143c380d924b2118c05d8c3324ba15ea05dc0d908c6496402f88050f0e15ec02880d90d5249740b587aa80a302ec0d586a917220144280859b0d4a33e406c86830206305c0db81a91f0e3e342bc8ef08207182c341827f03fa040c97d929b03022c6421d405181761aa42808b910dc2166c0d5860b01760364354850117221a9402f88050f0e01440e783cd05aa040a028c59b0d061a940288c17183a02b418241cf8d0606f42be80f124b9072e28a8a0c8357017c05d84db01b21ff43c881cb035607062f181a0835720143c388030dce06ac4738a3a8357150c41984b1147102ee0d585df03563bcc01081a1017616020d5c1ab0042068402f87fb1f821ff43c881c10396074451d81cf1479074602f87fd0f2206ac0e081cb004206843fd8fc103a2293452f84ef0fa107460e791c9149d073e34980e6839729b452e91c9149507062928b2a835706ac0dfc6bb131906ae01081a10356024c2ef81bf0a96268c497834924ca2c9c4c641bf8042068449689a10692499458f41b5a5ca471c2a58e26835713bc305852f00be1ff43ab8791035629b452e8a7b202a4a0c7d841ab8042068402f87fb1f82492c07341038d06040a02ec05d0891066e02e877a832f017436a418780ba14fa0c1c05d0eed05f602e913c82f701744f6417380ba421a006d0ad001a36cc4c98b9d0776311a0b5c507003614220b4c5f1004217ca0b2c4030061058e8b680ad02310586677859b042d056e23192e082af183400887a4829b044c0ed414182263c22095c4ff005d045e6d881138d6e00ba084c3a71b510416597826f04e63c3a074c30b01d20fea07dc4bf0df103c6294855081c31bb43a881d881af166430a913e80533f640148027003a11cc88040b783ae14c40c5851719c502ae04289b8812310bc638818f01c22ef2041c1bf0a8e15f2030c25d22ee099c3388025138a0cb202ec08300ba440a02fc4f70d610176048805d0ffa02dc42e405d8d061ff43ab805d00c2035c3fe805f0d06020c35483af00421ff400a827d0eae017403088750a2602ac429405f8ebe210441e805f10e9035e44388890c0a008450a851310fa384c447405f80ba017c1a240b78fae2b0c073409181ce21d4041806100be2aec36b40838106211c1a388408107020c43780d700c2017c05b86bb1162024406d91cf08c9035e041886f005e133c06b80f104fa207441080f50a4a1e4c42940f1a21222c206bc08310de00bc27f884c816f09f497e4083816e020c437885301ae00bc267805d00c2213427d885108da14f45b387a70f1a239443085e715fa21aa06bc05d00c2017c55387a90ece039c561887510ba180c2f28860816f07fc44c4083810621ba055ce130155020e041888e81570d2c40e40838d0209f470940678fb2282c033812104d2169c10a406780ce09a477940678dae1fec7e0806704d203bc041834914263d64073826d0c4628740fa8e568107019c3ef82a304da039a033c26901de3dcc273841e802f005c4f1406586d635c2011c5350d0a019405b80230a6a020c0c6808508de1edc033406580ca02aa04dd2d90c2e195489f40898d2a1d72041c08300ca0664044860d0be9022647080838046006c2378083093a020c36981bb0d76057425f84b920121bec2fc87ad03361c7436d809b2199020e35d866b201200c48b883711c7e13342af8e0080cb006c23784ab0d0a13ec09480650cee0dc41a1803080cb14d404140238a6a02240bd8175004609d40e58082804702240bd80f701f2019400d846f0d0a02ac01186a30b42035c12b890d05f207dc10182970c1a01640388a3481af006c04481750156008c1ca807106e2035c4a48cec81af019404480f901ee1684351817b003611bc342890d05f207dc52b4023804617ca055c01b066d008e04480f70036008c19890228047104c1718022811311bc99e839b011211bc99e8535256a006c05580d701e20f3c2de860d26a60a4c0bb89ef25b903c600d808901ae11bc29a92b500fe479414889ef0929035e29a92b500361a1402c8337016f095c77f40ab811214d495a89af00b211bc5748085135e183c8ca83088113006c36f801b00e214d495a894900360dc429a92b506722be2041ced526f21032031cbc9044a2baa01ecead1b6204ac7c34033a3260a62011cb151991007e7ad83948037013c00f801b040e013c01980230d4e11bc342806319aa3fcc041889d008a01048f2803d16524cf436280890bea0b8c85c8b07053a2b32044c4cf0b262e841388c5e810711bc3428063009e1a9c41b801a80ef)) (q (ReplayFast.packedGroup 6 0x1ec1d881d1039e069c53b85e5017507663a182dc80f7069c017807b09f6293a05dc057019a02ec22d81a7005e133c1fa87690fe60d9453d861d108a2ee20e8c0cd082e02ec22d81a7005e01ec27d84cf07964baa0e7c1a70bd229c406683b3034e00bc03d84fb082e17a41e592ed017702ec06c407b80f6069c05d8a7b13f607fc52f8807142502ee0d380bb0a6201ec01784fd120227ec4978a5f00ae043435b8d5e819b033451e81cf034e02ec03d81d1005e13f40ee81db03b1077601784ff0a6217520edc1d71c7e32bc6c041d9a1d2391c92885730ee507460eb82d5135e0c5c606838524a21e72066c1a7005e02ec06681d1147a07640ab82d483b329dc53881a7005e133c4978a4f03fe015c2318b5683a328f40e7c1a7005e02ec0e4c1571781033606681a7017614d40178b531906055e35b8256819b069c01784fb00f62b445888b7716e6201c53d407b8176069c8df8639019a0b542f4807b005e133c1978a77147a117453d86cf0fba0d543f9889707221e1c62a81fe819b01ec2e180bb034e46fc31c832f0bde2f045388a3d125e0ecc54e87c70ed21dd40668a4f202e297c64b82dd03fd0336538807b034e02ec8df86390b8617bc5e08a3d065e2f3438a80d908ae297a03dc1a700f6179c539407b94ee069c03d85e514e501ee53880bb034e46fc03d81c9065e055c0eb8915019a36c20abc0350176069c8df807b0392190431c832f176600bc2678391072a2a2c5408156839314dc31c8c8280f7069c3208a7b237e0cbc05d8bb3042a2ae40e4807b0166075c0ff89bb01cd07268df81a7065e02ec5d981c921ee338c06582da8393069c8df832f122a3c620e0c3e125a637fa0dac363021605f20d3d1c71452069c0da85c30b4e17c20dac1b5038229e40d3805f0ffa1f5c3e08a7b0d1202ec5398a7703ea293c62d8a3d1456039a0daca79036a069a0e0c641174e069a0dac05f0ffa1f0455c868a834f29c45a980bb135e069c53c8a7b0dae1fec7e088030dce1a2405d80e7147a49bc9428be71ab203620d3c00d14ed05c601a88908207183474a40cd80ae24ba05dd1af142500d69b880350d82194c341868100a3174c2f8403580a202ec01a86830d021a142fa8b4d042a2f9402989cd0a0a3002028c03501761b0c34186810d0a1b042fa8b4d042a040c3cf83cb019a304c0288052819b02ec01a86830d021a144e089cb138e27241dc89c281771a0c1348215019a05c45ec8be50d0609a434080530d0a10dc36b87fd17fa00d436186c10df22c842188bf917ea02ec20c8a4082e300d436186830d0a1b040818c2507d205c461041038d061a042f880350d861a143608103194e1be42ed8b21086232f468782410aad040e1f483ed006a1a043428b21193503360d3826902060ac401a86c30d021a140668c530b222e4413d8caa819b033401a868509de33da0d3c6810d0a00d428241038d8600d4360806b0d061a1408181718f3e0f2a081c06b006a1b0c36081710f3e1a0c3408685157e09a4577805f02061ff20b8cca304e6333a01ac1c1097e073c0da80350cd2069c33081c9064a0e2c0e0811502e21b0c34186810d0a0f6c26480590bea162c10a902d215a32ac42f882710ce087c66041cf836a00d433481a70cc20724192838b03821b0c3408685039e13242c590ad1801073e25f81c0839306d41c28bef036a0e241c281c9190e04cc67b41c9836a0e240e084bb185907060d38035036a05c4330866906520e149ae41a78bb605c2066c6830d0208542054035839207049288e47036a1a0419b81a717de0acc64c8035019a321a01ac6c30d8204b4093803504a6315a0e4c1b50d061a0402c41c18d020cdc32781b50d062d3410a86810d0a327467f8cf300a6053c52984eb19ee06d43418b4d042a1a0464e8053024210dc25c8cfb0d9233ac1c48c870fde15e406c41b5836a07045a693708383070434083330d06085464e823109660ddc21b835b19d5070643d8754836b19843348681036a0ad415992f4836b4dc45a690350d060854361868106762d2c8dd8c870462049c09981c918ae33dc3e984bb0b19069e3408683042a0cdc5f78c9d000a014c120814f126505c634186810be105be22d83b102e212343ca87910ec21ed40b7417188b605b40b8930f1676109a0abc3cb0ac2041497541358d6e3c5a082c15b01b103f604989f3097a43a4178815681e32cbc0828b5f1c3101ee0e9902900f6338485540e1829e448a06ec8b901ea28e203ec52708e21bb43a880e116b204d2036c1a711e620a447a4011a2420036010860d0d0631bc00680f10bd2276c0da801100da01944b28539044205ac65080fc80db183417180dc802318341718653001a004439d807d2356231c2de84328023183434180110d8e03c4637806d036a0b8c32989db001a00840328221045a2b34654895f1ea610247f5841503ba422c9c08c40836b183417184530ca503c630682e30ca6178c26a85e9042623c2006c1b50d061aec4f984130bd203c4010850901fe00320dac9f30382104c0108387036a0cbc18780ff160107064f98acd0c1a0b8c0108fff1ea6194c2f1863e836b17a419b41ab853e05ea0cfc25919e9066e281802e82fb031c220817c82074a9405dc7c10ac216c4652843712561ffc4944051934e267c4d0848b133900a602880bb0052) (q (ReplayFast.packedGroup 6 0x150c1078211126a01ec496847d07b21ba2066c93d01fa15d4783904b0ff63f0463e88a325de03346f3412198fa228c4d78de681fb4bbc06c8de7124a016450140a789ce098c2ef406780be1ff43e08839014e017c3fe87c100ce0484103868a819f2cfc03d40a780ce072a042c537010a0634307814f261a4002033c05f1006019c30780e7014e25ac07380670c1e06847cb805f01ce019c3fe87c1199a0eac34582070fae165c7ef8986814f017c3fe87c10d16081c3eb80e700ce165c66683ab1fbe4482033c06701cd0246101807a80cf017c3fe87c10b4e212c21b858100be1ff43e0884b040e33341d58b9f0fae0484053806710aa024446740a7819e01ec02f87fd0f82212c5cf87fb1f821d5c2d389990696430405380d91eb2461448790d3067e07d4288936c814f2e7c2c0805f0ffa1f0442582070242181c66683ab0a6e10e40a381b5019e273c3b988cf19860b7c7f6844d1566188c56289a9014e46d2067cb9f0b02017c3fe87c11096081c090860704063bca061c675043102de28d807a8157418c03d409187ee2ad4492407f85f62aa458b4079805e1b1435e81d701220562030d2511c7e0e3a018c0610d7a01e41499177053201fc184826906f61c0412b8625009a0a7c47c803116aa0e4c865894f080205ca018c6bb06f60e1c38f803103762dec94790c307f210f40b9407980c202ac1ff80788157021412b83851bd501e635f86bd0dfa4c340c5406184ae1aec3ea86bf0d761af4134837b070e299c1c2907713222d5403c8085050a1c0410e9003129e432c06786f100c21904647862902f50186229933480b314c40eb883f00b24de44f980b701fa01e43fb819300c20a2487b8701129e033c3b9406f82ae00ba030c53100b24de4339860d0b8226bc41f800d13e602dc07e814703ae095c1c28991062e0a4c8a0836b00c204040c4406580ca0cda02cc059005e075c055812b0796056202cc5310496094c03c883f03ae09a41bd833700b243a4037899100ca10f406182170be9030e2fa87f703261c04312821d0c82030c0d542538a6243dc12b8251851a053a125c961049604ac2fa424b8156075c1e5824b02b200ba125c9610be906d6303814e8103290470d805f0ff63f0440186e705f6020459b88810c2e1a249369285102a1b342a3837d054206d2040c34b11860204162928515210206042860f00660a6404090f511b508f6307852f029d08ee24b8f6c8417173c2ec813e82b31adc11d858d0a4a14bc35f8ccb0d6613f427f8c410df203fc0ac85e90bca0f8c10580af233619c48a589191df1056662086f902b208f41f0415981fe01ec01381592336158c123cf7f1ef21434768423d8bce03fc8cd89592296158c3c582d8847713f411d9199004e21fa11dc6b709fa13fc43f8239a36a334a118c5b9029d05be017912082c305bc6784035806a0582116c0350789021e01a8086845700d43904227806a0d0a111c0350455088601a8d38843f00d4631421b806a32fa10cc03510c5085e01a8ffa842700d46f94205806a0812105c03508bd082601a8ff6840700d470941ff806a307a0fec0351be907ee01a8c1683f300d43ac41f7806a0c820f9c0350b9507be01a932e83cb00d470241e3806a1fc20f0c03525f5077601a92da83b700d495141d1806a1ee20e7c03521a106fe01a90b6834f00d4263416f806a0e820b3c0351fe5050e01a8fdc827f00d433f410393be22d206dcc29023211d4253405b89ee04fc08186a9066e036c1d786b100ae200c39e805a820713dc06d80710d520ebc35887fb1f820cdc491893d0d1e039c8b0928481df0ec494f405b840e09342f985d31b62190c6db401781de3bcc354833704ae016c077813f01b6003c1e4820f020616f42f9801702ce19f42528507028612fc15b4167806a175c7fb835f1a25005e01a820f002e1c2433c8ff680b703bc09f80db001e1aa4299871100b622543848493066e0dcc12b80930a0e153c2f9414f806a1b1a0a1c0db020903be09f800f0d5203bc011810309ee0cdc2838c5881df03bc038814f01ce13dc35888030dce050c0b38da1250e24f20b3c6b110061b9c06d92cf24da454c16288490209053e06d8eb281df00d4007860b01b61aa40778ed925b503be4d785df01de3acc278846304c6039a09fc00f011a04fc4d780db0d52053c322816682db177c0778eb324ce395a0b3c4f70d62200c3a180ef1d66118c1f7414f806a01c4046860b25b619d433586730cee20243b990ff0abd04fe007808d029e04fc35480db0be5053e007808d029e13ac06d86a90c163fbc1d580e70d621ff43c8876b00f620143c38167091a44d40b7816d23a203620b7c6b110061b9c898919f0c2e23320b3c1bf0119053e49589f709ee036c35483af001e039c52e808d04c649940b3846314a2024c4db40e18a5201ea06dc00f0c32003c354800d006e4482007c00f00e1024601a92db03ae0242055c0350a62075c30780ab1c0a021469b8def261a086437e400f806a053c98a816f01c2039c70d875912c21aec007808500f63f6406d83fd148105be01a8a910dae1fec7e080d909e2069c46181cf05c61824450807b0d76104c3638a530a5205bc52041cf95221b5c3fd8fc11712069e06c8a911c36033601a82e30c122284709807b80f646fa05dc0570662357a03dc92f019a) (ReplayFast.packedGroup 6 0x640a885ab05b22564405914b0c2e015c6db406580323bca02cc39500320544089806680a300640a8803580de019a00cc0f3003200d40eb89b90a620144029c2570195014635b855e806b016403e40198a6203cc4dc81d703121dcc0ac839521d206cc41f855f003200d403a8883206e048406b8064806b006407989b900b2075c29881890ee605641ca90e902d205c404580a3036620fc682812120e6020c188830703fe076a00cc77301e6075c298818902b20e5431689b900b243a40b481710366008441f8151004a006407680930116028c8398129065e07f401a805300a105a60d9802120e24254559836f269905660eb8531031206cc41f902d089a10fc0eb8531031206cc41f902d01ae0b9c02c89b902e2022c00c812081970e540a780cb051a02ca0a8c1510256075c03841518a5a16340798c7f0a5a05441b4866f0cea19f410f415181e631fc785414d9f121434769414980be02da0a3c00700be128a09fc1ad213d04a628585728243142c837407b8a3a01ea085c51f00f503be290807a81af157403d40a78aca01ea046c56700f5020e2ad807a80d714ac03d405f8a4e01ea02dc52500f5013e23b807a806f1aec03d4033834e0882006c14d001900a62f48822801f003c2444017873e08ea00ad1cd001900462558128801f0afc11140018002029c1d74001a0ba004402780150002029c0388083075e016406c800f011a00a400b84e900b20364230802900662fcc29d930307ee016406c846101ae039a019c0d900b62e446154029804611ac02d400f875e013c02c80d908c200dc2cd800f002e11c40118bc300b606741ea83c106ba0bcc014400f801e166c1d7804f00b20364230852b0d76183402f848302421e0c3c8813f0f12042c85683b101de109c24683f700d603cc4da8c691a363d6c07681d300660a5417c816b211207c209fc0d90856016a090c00f0ede0b7406c4001814e01ec3068015075e000406c8071010600c40ee400181ce1dfc0278001002326bc038400180021dfc027803706960c74008410b88ee1a8c09f40fd8bd2029a066c22b07bd01de0b38076814f020c006807c80db01b42f3807c80db01b42f3800c80db179c0414051879601b474c8d83024e3b7a006c2e3001a182402886528127054403d400180022a3a046c001152d014e00080528107000451a407d80022e2a038c00115fd01b60008abe80cf00044c9405f800221c202dc00114d5013e0008a48806f000450f40298002281a00bc00114b500560008aa480230004465400f800224ea003c47100f5000600380010bc6005c03380070002166c0a4805b0052013c3528c33002a01ec2ef84f115ce3aca000c067000e000451280670002003c2ef4001800e0004354803700f6016c0038001002e017c00a87fb1f8200444d780708023177c28c8f58800300040338007144a0004003801106560232008c067000e0cac03e4001930e01ec036805b00be20143c387fb1f820bec008837b002e0334779826909ee00548c28f5916d2494c04182af000101b6779805b00ce004400b8007001a013c03685191029019e02d80170126261c89880670126017c40186e7226a186c88e4093802e019c00380cd01263dcc06c86a9075e039c23180a681271aa402f88030dce26bc00a83af01ce024c0ec8a4b02b649b2049ca5d24de28e2038c05f10061b9c35483af01ce024c0388a4a81270d9493792ac8103009400c80270e1501c67c28a4280cf0044003800d0c31004603386a9000e00dc033800700221602033c017000e16049719121135e017c40186e701b2039c8ad926f0395005e0338017130e005c02c915a80cf177c00bc0171de6001c00b8021034244740038021002e18340338093011a01c410792850c2e27641628c951c861cb448f912c80e31b5c3fe821300f61f5c3449135223a4a1430b89d9058a325412790591f9e22e2033d121002f001c01080cd00ce005c02c92e300b2039c36b88030dce16bc4228a22802f019c00b86d70ff63f0440186e70d12033403889ab0b5e4a145f388451ab226f2033c0cd002e019c038d26501cd019e00b8007135e033403381d713b226aa033c9ab0b5e266a00bc00700420682007c00f0656001a007c5270d76001c9bc8007011a1b5c40186e70d52003c01b8c3300ce005c352816c80cf003c003808d0d521aec0338d49002e00a40b440678b7e0772007c00700fa0232003c00f00ce448a000c1c50dae200c39e806706960d8c3b191c10e56061c02680490002001c1068248801f039c07e80710216003c09086d710061b9c03386a9075e036493780808243019c0eb894a8217019c548407180ce2a4406680fd00e206842d7838280e31a2407e807100be1fec7e088030dce0bec03380cd16b622345ae928524da2f9c92582c7034a05f4085812106c503f60338f4700ce03f402c8e1a82430d1c0338a2c81fb003c09080fd00be1fec7e0860900ce0b8c101801500f62284548412180ce386a07ec0671e8d033607e86a9019a04847198037127224f40a389af0c160f0c00b84f71fde17cc3528ae7186601ea0a3c1210d5238cc01b8939127a1b5c40186e701fa24a493789368243019c49940cd80ce24cc63e80fd0aea20b4783893d1146412c40188050dce1e1c090808d1252033449c84611066379c91f8d990a76)))) (q (q (ReplayFast.packedGroup 6 0x400c8009005e003c28186b70002095c03c91b0801f003c00d806f2245003e010802d0a5e003a016c001003200240cd40218012482c48880191726015c90280010032002401785030a5e006c0108c7b03aa230a010c0010d2e003401784cf0f1e1e643cd87131f5241e409c401b80020064004802f0a0614bc007801b076e0082007c001001203fc0078c8280430024905401b80020064004802f0a06003426780e7199a1f1c3b48775091a0b044954019800200bc27e80d90032118c00d80210c0e182c30789ad1272000401780570f0a085435b8d7e8043000400d802f09fa036400c845b001204142f48609079629044948215133a158402b8f8a8037000401784fd01b2006422d8009099e006c2f4802d125228e45208057076e00c401b80211172037404140318002006c2f4802f09fa036400c845b005a29040048a39076e24a452584cf0ed61e543c887350f6a32945b48065133900b6000801b005e072400d8031005a000400d802f09fa036400484cf006a015c03e8a5d119a25641db80838386460a03ec001005e13f406c8009099e01f445d86f50f660d447e0899f05c6486435b85e7071e184c6268a5480fb000401784fd01b2133c1db844f0ed61e543c887350f6a32945b488af00cb06f40a04035800200bc27e80d9001224ac49e844f114500c60008009003617a401784fd01b2294c54888c3089e00b601b80e10369006e000802f09fa036400c84630012056c49c8a5900ae00d4546802d00360eac01882d9190200dc03e40318002179429b837e805b000401784fd01b20064231815b0f321c4c01682d500623aca016c001005e13f406c801908c6133c004802c806b000401784fd01b20064231800914b20edc00d87950e6a17f2016c2d91192070c09c401b800200bc2678009091a1dac04882d88033000401784bf0032015c08b800080330004017801900021dc435b8dda8033000403280f3006a057401784fd01b206f40e9817502fe060436d86b71c4236c4016801b07123d940008009125600bc27e80d9099e0dec49e8c89003209e414d87ca8037000401786b7037a133c1c782c5003604ec49c4065856e011e0898000806b000401786b7001203fc15b400f801200d42ac4009801e004496980090001006e328814e801f000400d80cf001200bc35b800f0256004442d86f907c60f84056802702aa019200dc00100220024208800f800200bc29a86b704ae2384004800f00221be41f18c1107c2006c3db8047072a19449288bc50bdd011e00886f902ea0144030400f800214d4017800f02ae2082014c46312cd003e00086bd005e127424885350256004435b80090b72020c8e6922f0ca200a4180826524e20e3c02389d5001e03c415b8b33122e116c48940838002002437b407d81c2208203ac1df04022792038c1e1163101be2f2800080cf0384077405f8bb62e6202ccdab1e2a09147b14053800214d40b7401f8df2006e00381488003000403e4009805e1adc0958011003e006c02986f9045e002402c853500be1eec9ad801480b3004437c8059039a036c15b8061892605d400a814880b3004402c40098256179c0828011005e1adc01180530df2176c00d85e70a66320c2198009214a0c14061806080a7006c017812b0022126402980599ffe1f32029c02f0922126424e801b0bca008c00888e1039a011c0c68f0b0df208240a480ed0241013e6bf8e9702463942023c42f007e193200dc02f0036127400f85e500461adc2f380b31daa4bcc008816319a5006e00f8023005e1adc00885e70d3a173437c80b31daa0e541c882b5008e126c24981e100a608240278303159221fc00d404f8fc603e40c581b10162048422883d71fea016471f40478bce00bc35b80470a6a014c0c74047805e1adc34e85e70046007c00885db0b9a02cc1c88395009e129c3e6882100a619f4054828b0506011c102404f8022123c104811f19a5006e032801a803f1794011802f0d6e00442f3809d0142027c05180670936127437c87cd11c2013c00f805308661842033c0a3002204ac01786b722da028c04f80110df20f741d280270f6e4cf46f2815300be019600a8051848e0fa46a1402380de095c35f867500221adc25086f902ca45b200dc0ef24ea01ea008c01100e20044011807c802313ec008801b06621c5200dc01b00a213ec008858080b70ef498b81cf044e0d0202cc037016e07445ef4051803601f2027c1cd0fc10086035814e8033013c03d808d014e051200ac14d1f050036028801902a2019c017800d0b0e005402c82d90042023c10a922f00e9016600c815100a216ac006801526d60b2c0338959005e06f426780f300b226348a58617251a1fb438780dd00ae04dc22e8109020e0adc8888dce80b3054400c89590b560144006801526d633647db914a802b054400c8067005e161c4ac8015047a1c9c16c8cd9229615840328780801b014402c800d00b501d666c80670796158409a405b80b2008410a801902a2023c033802f0b561adc95f40598032054416c895900a2016c0648059047a040c1ae914b0112019622e80dc80b300640a8805b00b2019c01784fd1c8e047403386b70025016e0a8801900ce0cbc1c881510032019c1978059058a00bc27e881f06da01947ad807500b625641aa82d922960aac2a5896880eb) (q (ReplayFast.packedGroup 6 0x24e202fc01508c604e4368402980be018c01484630d5e2df2031c939170e089456b405f88b611740318938809f013c02f80110822025a027c04100be008c050806d013601bc669849d0f6202a473e814d1666041c0278d768153004418183dc8137017c04b80410022225424d8235015e1f3204bc0230142334a021c043150d017e011805e80cb01c406c405f8142004a027c3e90029008e020807d004603fc027805f1a96015c0a5404f808201f4011804f00bf010403e802301fe004c57c907302d1003e0078d4a809f2564064835b016203d400c402380ca025c020807d01ba008c04d8255015201bc02f83cb026e021405d804f021a4cda054c0dd25a5026e020806504ae01f406e80cf0456086c1f0887f015e02b403785db1996037c00285ed0206015c6d640238082095c03e80dd236a0f841ee80b700da176c05780a3014e17340118b32812f0054032804104ae052c6d58af907d200f47b840438cce187457240418082005406d804280e3118c00a406984ae06d2014c0290029010e969804307ce0fb46d640439efa0fa46d9400988b6002409a8ad8808301bc03681428077118c49c400b8082026c00586db007601bc02186591daa04b2021c011002a176c02984a1060a02bc0568021038e03848454041802a022401d800b00da01bc2fd809700860c5201dc043002a035c005809b00e200c402080fd008e46d494080a908a20f84211803b1bf60c542ab80690031010600a803101ae17bc02391b5250202a4228814d07c2108c020803b26a604b2038c01501ae026c00586db00e202cc07185ee8167014c118409b81120052021c0150112002c06a806d00de02cc02185fb012f00640ab806989da3e7a021c0150016035403680b3004200d403780d70db600440298117012e16443fa80bd092e07440b9804304160cb40b08069215e204404d813b1bcd026e24b853b00a600440368939022600bc76a826101de2f2c1fb809b1239035601880d481c7014c10b812c81ab03fc8da853120cd01c62fd85b300e102ce36d80b70166004408b8f0b0179010e02180e308a203544be92d6817b014c0bc84a0816702dc03785c3002a1b6c1bc85fb02a2174c2ed86c51baa02cc2c480bd02f2373c6c9802101fe46d410482ad02de0bec0ba887f061635b425586630215054636d81dd01fd02ce6df8f3f0166090c0a88f6682f3114433e84c303e505ce2de81ee82e3181c30585ee82af03fc00c855709da0edc7a7808b02ae3daa0b7c1e703d2274c6c3410b9aca0fac75d410382060edc08540bd87d63fa203fc07f003102ce6df80bd1e7d01fe1db83b10165008e0f084068003008c0004009801201fa0b6c009046502ee00480ba82130424000416b8012100a0b4c00911b905960048c6c82bf00245b640d1801203420adc0091c75056600080090c65055e00482cc82ab00245984153801233420a8c009128105360048aae8297002446c414980121d520a3c74d0001051612f80008283002480e413f80122d2209dc009185d04e60048356826f0024202413580122aa2099c0091e8d04b600485808257002497b4121920a000208fc009113d045e4188000822700242bf410b8012260a083c0091149040e0048aaa81e7002431e40f1801240d2076c0091a1103ae00491de81c300241ba40df801206fa06ecc970001036e632800081af1ad400040cf8d660002065c6a1000102de34e8000816b002451140b380122d0a058c009116d029e00482ee814300240ef409f801228ba04ec0091465024e004892681230024516408d801228da045c00905d5022635b8000810700244cd407d89fe000203dc18504a101e600492ee8017000400580150d6e00c41df803f89da0062005c001001201e46a880150d6e179c2ed8e5b00160044029814722da3c2c5578e830b12399412180350a9615044bd400b800200242ed8e5b0bca179c2e180791aa2052c742839b07a248541e5803f1ca6105c005824104523464732872f05d6443c13480b480f300041df8e7907d6354203ac001002a1adc6e5406580120dc2012c00100120bdc01286a1046e0ca45da92f880c310bc0f1404787c60f7c00891b4802b01d437c8014807b2ef43a380010d6616cc0f040158002011c7778065056e00f4802806109fe16143718015021501860048075008e3bbc03282b7007a401428181df1a12124c0308175027e03ba03ac0471dde019415b803d200a36c402b80110dc601d425c84b51f1201ec2a0803480eb002400080471dde019415b8c97002234248da80750bca0f7a03ac0010022325c5288065056e00f46d880570e8e3dec1db898480cb00040328011192e01d45498f8680eb12fc032c0090002011c77781a91b62275476481191cda03ac0988f8700ca13fc0ef8535249d01960238eef0a0616142c3807b0df20052023cdb1026604b46ed8f871cda037c8cc84bf0df227546148015015a02ac8da83dc803f0044785801e806b00248dc403180a600440e0402f801234440d68128805b0024890402180120cc200dc00905b201d200cc00922c5003e9698c44801b12fc6694009800200bc35b80010012006c07f8019005e140c00680211cd6057c007800917a9008600080090032003c0bc83ca8037000400c8009005e140c0eb80471616332c0dc800908a221fc4428238801f) (ReplayFast.packedGroup 6 0x64002c0070002001403e8030800f002c002c0d9001213cc00280530196003400886e1001e02bc05180ad02d6001c018806d00de029c2ed85cd171e07ec8458076800f014c01a80070dc215d4008885b0a82374477e80310b9a049c0fd8ebc800f001c00f84a0801f014c37080cb002207cc1ee916d060a0bdc00e8d170f6d00362ba80110002009a005c52d00fa1642001ca1d068e0272000c06f0002003432c80030112003c005400d8006022400580530022128423980148017000c000806f00da02242e183cb0ba6176c2e680170026003400d800b0042022c7ed8165029a312c158814904d20a6c8eb80231b7236746de819f05f60bf46b1822d0239008e02683ed1f463e4c7ab8f9b03da251c2fb84470e961ebc0cf873100aa18c41b0874480433ac46d2401b9e7e0fb46c8400b802601bc00083cb00da174c0058dbf1b8a031c3218939047e360c0108d4f004636e40b5801a8047000c03780010796004c2e98dc5009a00340448017016e170c02e8dc302f2082407481251ac5006e001806f00020f2c00980211a9e0034044801700da006a010c06f06f1006e549800301122ea401082d907ba0c1c29880330b11002e00683ed0262002a006c0030026022403780010796176c03685d31b823d0400d800d04863da200dc00300da000403783cb0ba6004c0448fa50bb63d041568f9f1b82030402484430b860b140458fdb02ca05346258c3f04d23e540f691d71f3a251c2fb874b033e1d1439883610c61004e001808900de00042ed806d0ba6004c00d802307d236a46ca8dd301163f6c15882691b3e475c0f68dc905721df44a34023803601bc000855700ae01d200dc3e70016121400c40178dc21b6c1f386d28003000c03780890002005c33a86770dc21b6c1f385db044e1b4c0c88e2c802f00a401640158006022443f83dd0b1203b2000c003011200440028015001e3f5c00d817501ee03e405c800300022484037821500da022c0448ae300a6004405b8429002e0744077805b1fea03440528129022d006e0018001124202240298011016e028408b802f017a04bc003842900cd00560008ed48027155c03f82cf0dca2e0a007c05302b2128a006c3cb1272155c6f440098112000a002c0210007000c06e800500da0092002c0030012001400685ef04ae037406585db0b9a004c1ee8ba91666052408f800e80270024065800301ba02b40b5800f83f60c8a006c00904ae000c06e80cb00de00341f180ad03f6017a006c06f01ba143a002c0090006051c00285ef04ae00342d584bd1bcd0036004800301ba00140a3800d236a0f82006c0dd001d001603789330012051c00c800508d201041db84cf1926039a002c0dd1259000e0168005000600340048041002a004c08a8111035e06dc28180ab01f6058c02840138012095c009831b0b9e00240658041010e07ea009c0090196010404a84bf03f5003600180050012176c1914005800600142ed8012800b00140aa8041001a00140b580410a0645b499e40058006176c00981550009004e0048041096a030a002c06d00de17342ed80150012095c06581ef03ee00140f2896d00462cca002c08b166600ec01540038026009400d800300120094020800504ae00e409f80cb096a059c01e8dad05f612ac6a584bf1abe034c25c8db50346043c383910f193e2f7c6d7815d0026005486687251a8634d431b8177008500f6008839b008a222c05f921480730094004800500220204203401b80ca006a002c003004a010425c84bf095635fc12b805f0ada0012009c0030082009425580fd002612fc25c803d1afe001412b805e800b002417d804707be0e5c6d68d5f1b6a352c01c804b0346034c0878707032e07a40f5800518ba366a01ecba904ae017c1ef4013804a002404080fd0c82000c0208011177a0f2c9b4936704ae352c20b8d7f002605b40478d7702be018409580f1046e098469a8da3166636ac15380728027010400880fd07964da406c80850142004c25d8c048007009402084bf002a0fa40018eab1f7a048c07680471cd5000e0208025097e15b40768003008200f46694043980a010c6db405f801202bc0b58144804b009405783e2804b095c0048025028a05ac1f140258012009408c80ad07c501662d385ee804f03b41f140098012010425f80090236009c08e80ad07b9013e03582168037004400d402380da022c134815304ae0054020805719a6357c6bb8101009606540628dad0bb6174c00287a308860ab40c186ef129a01ec69a40098046002406c402b842a1f4c07240098012013c011807900560044038806d00d201bc02c805f00c501a60828014805701e4004806d0056005402b845b08c62dd47818ad680570104011800900f2140c036806f00e200ac031c215153e4afa02fc08501323d3c1ce8f6c80b335a410a402983ca04b2004c04f0046018c01480091bce03f412b80410332085c1e585571b5a01648028fbc80b33aac6d681231cd50026011804f00c600a407e8257001208545d490f503320f7c076840719a500260118063027a005402080cf04ae033471f8009173100a600a8029000a122487e91f121ca017c49c80590013002409c4063804601a40318097126101a6027853700d1018e0318097809e04f429b825703ca022c59985ef02e216f41bf406380e2))) (q (ReplayFast.packedGroup 4 0xc06c85c3001a022c0798d25097a191c3f4834f1f8223348a488b48007005c00180198c2a039a001c01301fa000a00bc01301fa00640068001002e2a8a00cc01301fa003400083e5068e287400bc2cf08c619245794013800e04ca006c005007d001e02b8007076e13b45b0876f07e1000600280010026024407e809d01160064276800c80270014009809300320edc0008083028216c43e087eb0f921cfc2d3821500da027404582cb024209341f6864a8027027c04680050b2a00641db8001028216c43df87330d220f942e24001800a023400980fd012601bc04f83e50012000400c805709da002c00ac0f31ba5004e00280910002023400c80e7076e33343e087eb0026442c04e4013800a0244073809300320edc66687c70eea004c03680eb0036193c00a4013800a0064267876b002646940584013806e013a000c0170026027c0368017011a004c04f8001013a00240738005003202441db878108c6117406c865b0169004e04882c50026027400dc0050c120244049801900120edc02b84ed0dc237040a79369079610b46944017812603f404e806f002e027a009c6410025005e00286410012170c00c808d07ca18dc00ac05709da374a009c5c300b1004655182cf0119003e55182ed0139003604180930596002e02b8108800f) (q (ReplayFast.packedGroup 2 0xf9454880fd0021000600585c3001a000402b8dd3198a003c6dd4001800a000400a82c900060364006800701fa269c02b86e103f2336407f8d52802b0034003801501fa2a441f280570212193c6e940158016170c0068aa307ca015c00a81088017190400082cf0b8600342f7800b003219040048001059e) (ReplayFast.packedGroup 0 0x790002004c037815a8003002400380150002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38486 : (runProg 6 (evenMask 217) (s38486,get4 s38486 0) p38486).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h36 h64 h68 h76 h84 h90 h93 h99 h100 h104 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s38486 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z854 65),(R (R Z5322 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1888,(R Z6014 u68 68),Z1888,Z1888⟩,⟨(R (R Z2744 u54 54) u61 61),Z6928,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z291,(R Z4397 u93 93),Z291,Z291⟩,⟨Z1105,(R (R (R Z5399 u26 26) u90 90) u117 117),Z1105,Z1105⟩,⟨Z2131,Z6300,Z2131,Z2131⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7163 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5039,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1363 u28 28),(R Z5512 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2289 u100 100),(R Z6568 u28 28),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3388,(R Z7491 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z691,(R Z5169 u84 84),Z691,Z691⟩,⟨Z1614,(R Z5737 u127 127),Z1614,Z1614⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6797 u68 68),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3671,(R Z7747 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4105 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z921,(R (R (R (R Z5339 u26 26) u90 90) u93 93) u127 127),Z921,Z921⟩,⟨(R (R Z1945 u46 46) u54 54),Z6070,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2834,(R (R Z6996 u28 28) u104 104),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z321 71),(R Z4904 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),(R (R Z5415 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2183,Z6368,Z2183,Z2183⟩,⟨(R u121 Z3048 121),Z7226,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z5072 u84 84) u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1386,(R (R Z5558 u93 93) u127 127),Z1386,Z1386⟩,⟨Z2346,(R Z6688 u104 104),Z2346,Z2346⟩,⟨Z3469,Z7542,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5199 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),(R Z5783 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),(R Z6828 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3722,(R Z7809 u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4259 u26 26) u90 90) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z973,(R (R Z5367 u26 26) u90 90),Z973,Z973⟩,⟨(R u7 Z1986 7),Z6148,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2878,Z7068,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4945 u26 26) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),Z5434,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2225,Z6434,Z2225,Z2225⟩,⟨(R u126 Z3204 126),Z7293,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z615,(R Z5089 u84 84),Z615,Z615⟩,⟨(R u30 Z1455 30),(R (R Z5586 u93 93) u127 127),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2404,(R Z6732 u68 68),Z2404,Z2404⟩,⟨Z3517,Z7608,Z3517,Z3517⟩⟩,⟨⟨(R u12 Z770 12),Z5258,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1746,(R Z5836 u127 127),Z1746,Z1746⟩,⟨Z2611,(R Z6859 u68 68),Z2611,Z2611⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4295 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1072 u117 117),(R (R Z5383 u26 26) u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2044,Z6220,Z2044,Z2044⟩,⟨(R u121 Z2949 121),Z7114,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4983,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1222,Z5474,Z1222,Z1222⟩,⟨(R u36 (R u12 Z2251 12) 36),Z6512,(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,⟨Z3326,Z7407,Z3326,Z3326⟩⟩,⟨⟨Z654,(R (R Z5126 u84 84) u127 127),Z654,Z654⟩,⟨Z1572,(R Z5643 u117 117),Z1572,Z1572⟩,⟨Z2432,(R Z6755 u68 68),Z2432,Z2432⟩,⟨Z3598,Z7684,Z3598,Z3598⟩⟩,⟨⟨Z808,Z5300,Z808,Z808⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u100 100),(R Z5968 u68 68),(R (R u99 (R Z1815 u67 67) 99) u100 100),(R (R u99 (R Z1815 u67 67) 99) u100 100)⟩,⟨(R u99 Z2659 99),Z6890,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3866,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z877,(R (R (R Z5326 u26 26) u90 90) u127 127),Z877,Z877⟩,⟨Z1897,Z6030,Z1897,Z1897⟩,⟨(R u126 Z2813 126),(R Z6941 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z295,(R (R Z4419 u93 93) u127 127),Z295,Z295⟩,⟨Z1114,(R (R Z5403 u26 26) u90 90),Z1114,Z1114⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6312 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3019 57),Z7169,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z5053 u117 117) u127 127),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1369,(R (R Z5517 u93 93) u117 117),Z1369,Z1369⟩,⟨(R (R Z2294 u76 76) u100 100),Z6588,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3425,Z7503,Z3425,Z3425⟩⟩,⟨⟨(R Z701 u94 94),(R Z5175 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1640,(R (R Z5749 u117 117) u127 127),Z1640,Z1640⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6802 u68 68),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3677,(R (R Z7760 u28 28) u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4125 u26 26) u84 84) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z940,(R (R Z5344 u26 26) u90 90),Z940,Z940⟩,⟨Z1956,Z6092,Z1956,Z1956⟩,⟨Z2842,Z7040,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z326 71),(R Z4914 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),(R Z5420 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2188,(R Z6384 u104 104),Z2188,Z2188⟩,⟨Z3071,(R Z7248 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u12 Z553 12),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1391,(R Z5563 u93 93),Z1391,Z1391⟩,⟨(R u126 Z2382 126),(R Z6713 u68 68),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3489,(R Z7568 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5203 u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1704 65),(R Z5798 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6835 u68 68),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3738,Z7839,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4271 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5371 u26 26) u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1997 7),Z6168,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2903 u52 52) u64 64),Z7078,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4949 u26 26) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1193,(R Z5439 u117 117),Z1193,Z1193⟩,⟨(R u99 Z2233 99),Z6452,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3231,Z7308,Z3231,Z3231⟩⟩,⟨⟨Z623,(R (R Z5102 u84 84) u93 93),Z623,Z623⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5615,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2412,(R Z6737 u68 68),Z2412,Z2412⟩,⟨Z3524,Z7629,Z3524,Z3524⟩⟩,⟨⟨(R u12 Z777 12),(R Z5264 u117 117),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1758,Z5844,Z1758,Z1758⟩,⟨(R (R Z2637 u35 35) u52 52),(R Z6870 u68 68),(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4301 u26 26) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,(R (R Z5387 u26 26) u90 90),Z1076,Z1076⟩,⟨(R u57 Z2086 57),Z6240,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2953 121),(R Z7128 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z427 65),Z5010,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1229 u84 84),(R Z5487 u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u12 Z2255 12),Z6532,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3337,Z7430,Z3337,Z3337⟩⟩,⟨⟨(R u30 Z660 30),(R Z5142 u84 84),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1579,(R (R Z5649 u117 117) u127 127),Z1579,Z1579⟩,⟨(R Z2448 u127 127),(R Z6764 u68 68),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3613,Z7708,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5309 u117 117) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1831 36),(R Z5980 u68 68),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u116 Z2703 116),Z6895,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3881,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,(R (R (R Z5331 u26 26) u90 90) u93 93),Z909,Z909⟩,⟨(R Z1920 u117 117),Z6044,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2821 u117 117),(R Z6961 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z304 7),Z4624,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1123 u94 94),(R (R (R Z5407 u26 26) u90 90) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2164,Z6336,Z2164,Z2164⟩,⟨(R u57 Z3029 57),Z7198,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z531,(R (R Z5059 u84 84) u93 93),Z531,Z531⟩,⟨Z1374,(R Z5534 u93 93),Z1374,Z1374⟩,⟨(R (R Z2318 u46 46) u61 61),Z6614,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3437,Z7513,Z3437,Z3437⟩⟩,⟨⟨Z705,(R (R Z5187 u84 84) u117 117),Z705,Z705⟩,⟨(R (R Z1655 u94 94) u128 128),Z5759,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z6810 u68 68),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3708,(R Z7767 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4176 u84 84) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z958,(R (R (R Z5348 u26 26) u90 90) u117 117),Z958,Z958⟩,⟨(R Z1971 u104 104),Z6112,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2851,Z7044,Z2851,Z2851⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4929,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1158 71),(R Z5424 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2212,Z6404,Z2212,Z2212⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7254 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z561 12),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5568 u93 93) u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2390 126),(R Z6719 u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3501,(R Z7588 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5207 u26 26) u90 90) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1723 36),(R Z5819 u117 117),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z6843 u28 28) u68 68) u104 104),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3757⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4279 u26 26) u90 90),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1032,(R (R Z5375 u26 26) u90 90),Z1032,Z1032⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6184,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u116 Z2917 116),(R Z7085 u28 28),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z387,Z4956,Z387,Z387⟩,⟨Z1201,Z5456,Z1201,Z1201⟩,⟨Z2243,Z6464,Z2243,Z2243⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7354 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z632,(R (R (R Z5111 u84 84) u93 93) u117 117),Z632,Z632⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5630,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2417,(R (R Z6743 u68 68) u104 104),Z2417,Z2417⟩,⟨Z3546,Z7639,Z3546,Z3546⟩⟩,⟨⟨Z794,Z5275,Z794,Z794⟩,⟨(R Z1762 u100 100),Z5850,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2644 116),(R Z6878 u68 68),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3789⟩⟩,⟨⟨⟨Z269,(R (R Z4308 u26 26) u90 90),Z269,Z269⟩,⟨(R u30 Z1081 30),(R (R Z5391 u26 26) u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u121 Z2115 121),(R Z6256 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2957 121),(R Z7134 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z436,Z5021,Z436,Z436⟩,⟨(R Z1234 u84 84),(R Z5498 u127 127),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u36 Z2259 36),(R Z6548 u28 28),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3373,(R Z7449 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u30 Z669 30),(R Z5148 u84 84),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5715,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2452 u127 127),(R Z6779 u68 68),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3654,(R Z7733 u28 28),Z3654,Z3654⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5313 u26 26) u90 90) u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R u36 (R Z1842 u35 35) 36) u52 52),(R (R Z5992 u28 28) u68 68),(R (R u36 (R Z1842 u35 35) 36) u52 52),(R (R u36 (R Z1842 u35 35) 36) u52 52)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6900,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5335 u26 26) u90 90) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1925,Z6056,Z1925,Z1925⟩,⟨Z2828,(R Z6982 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z315 7),Z4667,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1128 u94 94),(R (R (R Z5411 u26 26) u90 90) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2173,Z6356,Z2173,Z2173⟩,⟨(R u57 Z3033 57),Z7207,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z5067 u84 84),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1379,(R Z5549 u93 93),Z1379,Z1379⟩,⟨Z2336,Z6664,Z2336,Z2336⟩,⟨Z3446,(R (R Z7526 u28 28) u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5194 u26 26) u90 90) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1666 1),Z5777,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),(R Z6818 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3715,Z7791,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4224,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z5363 u26 26) u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1975,Z6128,Z1975,Z1975⟩,⟨(R (R Z2873 u117 117) u127 127),Z7054,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4941 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),(R Z5429 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u99 Z2220 99),Z6416,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R Z3120 u128 128),Z7279,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R (R Z5085 u26 26) u84 84) u90 90),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5581 u93 93) u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2396,(R Z6725 u68 68),Z2396,Z2396⟩,⟨Z3509,(R Z7593 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z751 71),(R Z5227 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1727 36),(R Z5828 u117 117),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u116 Z2598 116),(R Z6848 u68 68),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3761⟩⟩,⟨⟨⟨Z194,(R (R Z4287 u26 26) u90 90),Z194,Z194⟩,⟨Z1046,(R (R Z5379 u26 26) u90 90),Z1046,Z1046⟩,⟨(R u36 Z2036 36),(R Z6196 u28 28),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u57 Z2941 57),(R Z7097 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4965 u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1207,(R Z5463 u127 127),Z1207,Z1207⟩,⟨(R u36 Z2247 36),Z6484,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3321,Z7398,Z3321,Z3321⟩⟩,⟨⟨(R Z650 u93 93),(R Z5120 u84 84),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1557,(R Z5637 u127 127),Z1557,Z1557⟩,⟨Z2427,(R Z6750 u68 68),Z2427,Z2427⟩,⟨Z3575,Z7663,Z3575,Z3575⟩⟩,⟨⟨Z804,Z5289,Z804,Z804⟩,⟨(R u99 Z1805 99),(R Z5954 u68 68),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u116 Z2648 116),Z6886,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3805⟩⟩,⟨⟨⟨Z287,(R Z4367 u127 127),Z287,Z287⟩,⟨(R u30 Z1090 30),(R (R Z5395 u26 26) u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u121 Z2123 121),Z6280,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2961 121),(R Z7147 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z484,(R Z5032 u117 117),Z484,Z484⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5507 u127 127),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2269,(R Z6556 u28 28),Z2269,Z2269⟩,⟨Z3382,Z7475,Z3382,Z3382⟩⟩,⟨⟨Z682,(R Z5157 u84 84),Z682,Z682⟩,⟨(R (R Z1605 u93 93) u127 127),Z5729,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2463,(R Z6789 u68 68),Z2463,Z2463⟩,⟨Z3663,(R Z7742 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5318 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1876,(R Z6006 u68 68),Z1876,Z1876⟩,⟨Z2738,Z6913,Z2738,Z2738⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3862,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,(R Z6016 u68 68),Z1893,Z1893⟩,⟨(R Z2745 u61 61),Z6932,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z292,(R (R Z4405 u93 93) u117 117),Z292,Z292⟩,⟨Z1106,(R (R Z5400 u26 26) u90 90),Z1106,Z1106⟩,⟨Z2136,Z6304,Z2136,Z2136⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7164 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z491 u90 90),Z5040,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1364 u28 28),(R Z5513 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6572,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3390,Z7492,Z3390,Z3390⟩⟩,⟨⟨Z693,(R (R Z5171 u84 84) u127 127),Z693,Z693⟩,⟨(R (R Z1631 u28 28) u64 64),Z5740,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2484,(R Z6798 u68 68),Z2484,Z2484⟩,⟨Z3672,(R (R Z7754 u28 28) u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4121 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z924,(R (R Z5341 u26 26) u90 90),Z924,Z924⟩,⟨(R (R Z1948 u46 46) u54 54),Z6080,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2836,(R Z6997 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5416 u26 26) u90 90) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2185,Z6370,Z2185,Z2185⟩,⟨(R u121 Z3058 121),Z7227,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u12 Z548 12),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1388,(R Z5559 u93 93),Z1388,Z1388⟩,⟨Z2347,Z6692,Z2347,Z2347⟩,⟨Z3470,(R Z7557 u104 104),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5200 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5785 u117 117) u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u121 Z2548 121),(R (R Z6829 u28 28) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3733,(R Z7811 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4260 u26 26) u90 90) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z976,(R (R Z5368 u26 26) u90 90),Z976,Z976⟩,⟨(R u7 Z1987 7),(R Z6150 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2888,Z7069,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4946 u26 26) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),Z5435,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u99 Z2226 99),Z6436,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u126 Z3205 126),Z7294,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z618,(R Z5091 u84 84),Z618,Z618⟩,⟨Z1461,Z5602,Z1461,Z1461⟩,⟨Z2407,(R Z6733 u68 68),Z2407,Z2407⟩,⟨Z3519,(R Z7623 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u12 Z771 12),Z5259,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1755,(R Z5837 u127 127),Z1755,Z1755⟩,⟨Z2613,(R Z6860 u68 68),Z2613,Z2613⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4297 u26 26) u90 90) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5384 u26 26) u90 90),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u36 Z2047 36),Z6224,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2950 121),(R Z7118 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4988,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1223,(R Z5480 u127 127),Z1223,Z1223⟩,⟨(R u12 Z2252 12),(R Z6516 u104 104),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3328,Z7412,Z3328,Z3328⟩⟩,⟨⟨(R u30 Z655 30),(R Z5138 u84 84),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1574,Z5644,Z1574,Z1574⟩,⟨Z2434,(R Z6756 u68 68),Z2434,Z2434⟩,⟨Z3609,(R Z7688 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R Z809 u76 76),Z5305,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u100 100),(R Z5972 u68 68),(R (R u99 (R Z1816 u67 67) 99) u100 100),(R (R u99 (R Z1816 u67 67) 99) u100 100)⟩,⟨(R u116 Z2693 116),(R Z6891 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3868,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z885 u26 26),(R (R (R Z5327 u26 26) u90 90) u93 93),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1899,Z6032,Z1899,Z1899⟩,⟨(R u126 Z2815 126),Z6942,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z296,(R (R Z4420 u93 93) u127 127),Z296,Z296⟩,⟨Z1115,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1115,Z1115⟩,⟨(R (R Z2161 u46 46) u58 58),Z6316,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3020 57),Z7184,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z499 12),Z5054,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1370,(R Z5518 u93 93),Z1370,Z1370⟩,⟨Z2295,Z6592,Z2295,Z2295⟩,⟨Z3427,Z7508,Z3427,Z3427⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z5177 u84 84) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1649,Z5750,Z1649,Z1649⟩,⟨(R Z2503 u128 128),(R Z6805 u68 68),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3689,(R (R Z7762 u28 28) u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z4127 u26 26) u84 84) u90 90),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z941,(R (R Z5345 u26 26) u90 90),Z941,Z941⟩,⟨Z1957,Z6100,Z1957,Z1957⟩,⟨Z2848,Z7041,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4917 u84 84) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),(R Z5421 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2189,Z6386,Z2189,Z2189⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7249 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z555 12),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1392,(R Z5564 u93 93),Z1392,Z1392⟩,⟨(R u126 Z2384 126),(R Z6715 u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3491,Z7577,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1712,Z5800,Z1712,Z1712⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z6839 u28 28) u68 68),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3739,(R Z7843 u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4272 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R (R Z5372 u26 26) u90 90) u127 127),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6172,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7082,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4950 u26 26) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1195,Z5441,Z1195,Z1195⟩,⟨(R u99 Z2235 99),(R Z6456 u28 28),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7309,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z625,(R (R Z5104 u84 84) u93 93),Z625,Z625⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5616 u127 127),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2413,(R (R Z6738 u28 28) u68 68),Z2413,Z2413⟩,⟨Z3525,(R Z7633 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z782,Z5266,Z782,Z782⟩,⟨(R Z1759 u100 100),(R Z5846 u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2640 116),(R (R Z6874 u68 68) u104 104),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3784⟩⟩,⟨⟨⟨Z247,(R (R Z4303 u26 26) u90 90),Z247,Z247⟩,⟨Z1077,(R (R Z5388 u26 26) u90 90),Z1077,Z1077⟩,⟨(R u57 Z2089 57),Z6244,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2954 121),(R Z7129 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5011 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1230 u84 84),Z5491,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u36 Z2256 36),(R Z6534 u28 28),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3339,(R Z7445 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z663,(R (R Z5144 u84 84) u117 117),Z663,Z663⟩,⟨Z1584,(R Z5651 u127 127),Z1584,Z1584⟩,⟨Z2449,(R (R Z6769 u28 28) u68 68),Z2449,Z2449⟩,⟨Z3616,(R Z7723 u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u1 Z817 1),Z5310,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1833 36),(R Z5984 u68 68),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z6896 u104 104),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3882,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5332 u26 26) u90 90) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1921 u117 117),Z6046,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2825,(R Z6972 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z308 7),(R Z4636 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1124 u94 94),(R (R (R Z5408 u26 26) u90 90) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2166,Z6340,Z2166,Z2166⟩,⟨(R u57 Z3030 57),Z7203,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z535,(R Z5062 u84 84),Z535,Z535⟩,⟨Z1375,(R Z5535 u93 93),Z1375,Z1375⟩,⟨(R (R Z2319 u46 46) u61 61),Z6628,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3439,Z7518,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5771,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2507,(R (R Z6813 u68 68) u104 104),Z2507,Z2507⟩,⟨Z3710,(R Z7771 u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4191 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z961,(R (R Z5349 u26 26) u90 90),Z961,Z961⟩,⟨(R Z1972 u104 104),Z6116,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2857,Z7047,Z2857,Z2857⟩⟩,⟨⟨Z334,(R (R Z4937 u26 26) u90 90),Z334,Z334⟩,⟨(R u71 Z1161 71),(R Z5425 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2213 u35 35),Z6408,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u116 Z3105 116),(R Z7256 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u12 Z564 12),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5570 u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2391 126),(R Z6720 u68 68),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3503,(R Z7589 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z746 71),(R Z5222 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1724 36),Z5820,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u116 Z2589 116),(R (R Z6844 u28 28) u68 68),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3758⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),(R (R Z4283 u26 26) u90 90),(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨Z1038,(R (R Z5376 u26 26) u90 90),Z1038,Z1038⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6188,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7090 u104 104),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4958,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1203,Z5457,Z1203,Z1203⟩,⟨(R u36 Z2244 36),Z6472,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3318,(R (R Z7357 u28 28) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z5112 u84 84) u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u30 (R Z1521 u26 26) 30),(R Z5631 u127 127),(R u30 (R Z1521 u26 26) 30),(R u30 (R Z1521 u26 26) 30)⟩,⟨Z2418,(R Z6744 u68 68),Z2418,Z2418⟩,⟨Z3547,(R (R Z7647 u28 28) u104 104),Z3547,Z3547⟩⟩,⟨⟨Z798,Z5283,Z798,Z798⟩,⟨Z1763,(R Z5851 u127 127),Z1763,Z1763⟩,⟨(R u116 (R u99 Z2645 99) 116),(R Z6880 u68 68),(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩,Z3792⟩⟩,⟨⟨⟨Z270,(R (R (R Z4309 u26 26) u90 90) u127 127),Z270,Z270⟩,⟨Z1082,(R (R Z5392 u26 26) u90 90),Z1082,Z1082⟩,⟨(R u121 Z2117 121),Z6260,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2958 121),(R Z7136 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z440,Z5022,Z440,Z440⟩,⟨(R u57 Z1248 57),(R Z5499 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u36 (R u12 Z2260 12) 36),(R (R Z6550 u28 28) u104 104),(R u36 (R u12 Z2260 12) 36),(R u36 (R u12 Z2260 12) 36)⟩,⟨Z3375,(R Z7452 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z674 u46 46),(R Z5150 u84 84),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5717,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2453 u127 127),(R Z6780 u68 68),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3656,(R (R Z7736 u28 28) u104 104),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5314 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u36 (R Z1843 u35 35) 36) u52 52),(R Z5996 u68 68),(R (R u36 (R Z1843 u35 35) 36) u52 52),(R (R u36 (R Z1843 u35 35) 36) u52 52)⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z6903,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z915 u90 90),(R (R (R (R Z5336 u26 26) u90 90) u93 93) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1928,Z6060,Z1928,Z1928⟩,⟨Z2829,Z6988,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z317 7),(R Z4669 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,(R (R (R Z5412 u26 26) u90 90) u117 117),Z1129,Z1129⟩,⟨Z2175,Z6360,Z2175,Z2175⟩,⟨(R u57 Z3034 57),Z7211,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z5068 u84 84),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1381,(R (R Z5550 u93 93) u127 127),Z1381,Z1381⟩,⟨Z2342,Z6672,Z2342,Z2342⟩,⟨Z3447,(R Z7527 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5195 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5779 u117 117),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u121 Z2535 121),(R (R Z6819 u28 28) u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3716,(R Z7803 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4240 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z5364 u26 26) u90 90),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R Z1976 u104 104),(R Z6130 u28 28),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2875 u117 117) u127 127),Z7055,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4942 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),(R (R Z5430 u93 93) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2222,Z6428,Z2222,Z2222⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7283 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z599,(R (R (R Z5086 u26 26) u84 84) u90 90),Z599,Z599⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5582 u93 93) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2401,(R (R Z6726 u68 68) u104 104),Z2401,Z2401⟩,⟨Z3510,(R Z7594 u28 28),Z3510,Z3510⟩⟩,⟨⟨Z754,(R (R Z5231 u93 93) u117 117),Z754,Z754⟩,⟨Z1729,Z5829,Z1729,Z1729⟩,⟨(R u116 Z2599 116),(R Z6852 u68 68),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4288 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1047,(R (R Z5380 u26 26) u90 90),Z1047,Z1047⟩,⟨(R u36 Z2041 36),Z6200,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z2945 57),(R Z7102 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4969 u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1210,Z5466,Z1210,Z1210⟩,⟨Z2248,Z6492,Z2248,Z2248⟩,⟨Z3322,Z7400,Z3322,Z3322⟩⟩,⟨⟨(R Z651 u93 93),(R Z5121 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1560,(R Z5639 u117 117),Z1560,Z1560⟩,⟨Z2428,(R Z6751 u68 68),Z2428,Z2428⟩,⟨Z3577,Z7674,Z3577,Z3577⟩⟩,⟨⟨(R Z805 u76 76),Z5290,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u99 Z1808 99),(R Z5956 u68 68),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u116 (R u99 Z2649 99) 116),Z6887,(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩,Z3806⟩⟩,⟨⟨⟨Z288,(R Z4371 u93 93),Z288,Z288⟩,⟨(R u30 Z1093 30),(R (R (R Z5396 u26 26) u90 90) u127 127),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u121 Z2125 121),Z6284,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2962 121),Z7148,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5034,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1341,(R Z5508 u127 127),Z1341,Z1341⟩,⟨Z2271,(R Z6558 u28 28),Z2271,Z2271⟩,⟨Z3384,(R Z7479 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z683,(R Z5158 u84 84),Z683,Z683⟩,⟨Z1606,(R Z5731 u127 127),Z1606,Z1606⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6794 u68 68),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3666,(R (R Z7743 u28 28) u104 104),Z3666,Z3666⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5319 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1877,(R Z6008 u68 68),Z1877,Z1877⟩,⟨(R (R Z2740 u54 54) u61 61),Z6918,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3863,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z859,(R (R Z5324 u26 26) u90 90),Z859,Z859⟩,⟨Z1894,(R Z6020 u68 68),Z1894,Z1894⟩,⟨(R u126 Z2809 126),Z6933,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z293,(R (R Z4408 u93 93) u117 117),Z293,Z293⟩,⟨Z1108,(R (R Z5401 u26 26) u90 90),Z1108,Z1108⟩,⟨Z2151,Z6308,Z2151,Z2151⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7166 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5041 u127 127),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1366 u28 28),(R Z5514 u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6580,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3422,Z7497,Z3422,Z3422⟩⟩,⟨⟨Z696,(R Z5172 u84 84),Z696,Z696⟩,⟨Z1637,Z5741,Z1637,Z1637⟩,⟨Z2487,(R Z6800 u68 68),Z2487,Z2487⟩,⟨Z3674,(R Z7755 u28 28),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4123 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,(R (R Z5342 u26 26) u90 90),Z926,Z926⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6082 u104 104),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2837,Z7033,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z324 71),(R Z4908 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5417 u26 26) u90 90) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2186,Z6380,Z2186,Z2186⟩,⟨(R u121 Z3059 121),Z7234,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 Z550 12),(R (R (R (R Z5074 u26 26) u84 84) u90 90) u93 93),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1389,(R Z5561 u93 93),Z1389,Z1389⟩,⟨(R u126 Z2377 126),Z6700,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3473,Z7561,Z3473,Z3473⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5201 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5787 u127 127),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2556 u117 117),(R Z6831 u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3735,Z7814,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4261 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z982,(R (R (R Z5369 u26 26) u90 90) u117 117),Z982,Z982⟩,⟨(R u7 Z1992 7),(R Z6152 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7072 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4947 u26 26) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1182,Z5436,Z1182,Z1182⟩,⟨(R u99 Z2230 99),Z6440,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u126 Z3207 126),(R Z7302 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z620,(R Z5092 u84 84),Z620,Z620⟩,⟨(R Z1473 u61 61),Z5606,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2409,(R Z6734 u68 68),Z2409,Z2409⟩,⟨Z3521,(R Z7626 u104 104),Z3521,Z3521⟩⟩,⟨⟨Z773,Z5261,Z773,Z773⟩,⟨Z1756,(R Z5842 u127 127),Z1756,Z1756⟩,⟨(R (R Z2634 u35 35) u52 52),(R Z6862 u68 68),(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4299 u26 26) u90 90) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5385 u26 26) u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2054,Z6232,Z2054,Z2054⟩,⟨(R u121 Z2951 121),(R Z7123 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4989,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1224,Z5481,Z1224,Z1224⟩,⟨(R u36 Z2253 36),Z6520,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3333,(R Z7413 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z657,(R Z5140 u84 84),Z657,Z657⟩,⟨Z1577,(R Z5647 u117 117),Z1577,Z1577⟩,⟨Z2438,(R (R Z6759 u68 68) u104 104),Z2438,Z2438⟩,⟨Z3610,(R (R Z7692 u28 28) u104 104),Z3610,Z3610⟩⟩,⟨⟨(R Z810 u76 76),(R Z5307 u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5974 u68 68),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u116 Z2694 116),Z6892,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3875,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z889 u26 26),(R (R (R Z5329 u26 26) u90 90) u93 93),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1902,Z6036,Z1902,Z1902⟩,⟨(R u126 Z2816 126),(R Z6949 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z297,Z4445,Z297,Z297⟩,⟨Z1118,(R (R Z5405 u26 26) u90 90),Z1118,Z1118⟩,⟨(R (R Z2162 u46 46) u58 58),Z6328,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3021 57),Z7188,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z503 12),(R Z5056 u127 127),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1372,(R Z5519 u93 93),Z1372,Z1372⟩,⟨Z2310,Z6600,Z2310,Z2310⟩,⟨Z3428,Z7511,Z3428,Z3428⟩⟩,⟨⟨(R Z703 u94 94),(R Z5180 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1653 u94 94),(R Z5752 u127 127),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R Z2504 u104 104) u128 128),(R (R Z6808 u28 28) u68 68),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3696,(R Z7763 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z942,(R (R Z5346 u26 26) u90 90),Z942,Z942⟩,⟨Z1968,Z6104,Z1968,Z1968⟩,⟨Z2849,Z7042,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4920 u84 84) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),(R Z5422 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2196,Z6392,Z2196,Z2196⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7252 u28 28) u104 104),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z557 12),(R (R (R Z5079 u26 26) u84 84) u90 90),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1393,(R (R Z5565 u93 93) u127 127),Z1393,Z1393⟩,⟨(R u126 Z2386 126),(R Z6716 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3498,(R Z7578 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5205 u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u36 Z1713 36),(R Z5801 u127 127),(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z6840 u28 28) u68 68),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3754,(R Z7845 u104 104),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4275 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5373 u26 26) u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2018 71),Z6176,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u116 Z2905 116),Z7083,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4951 u26 26) u90 90) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1197,(R Z5442 u127 127),Z1197,Z1197⟩,⟨Z2238,Z6460,Z2238,Z2238⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7322 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z626,(R (R Z5107 u84 84) u93 93),Z626,Z626⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5624 u127 127),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2414,(R Z6739 u68 68),Z2414,Z2414⟩,⟨Z3534,Z7637,Z3534,Z3534⟩⟩,⟨⟨Z787,Z5268,Z787,Z787⟩,⟨(R Z1760 u100 100),(R Z5847 u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 (R u99 Z2642 99) 116),(R (R Z6875 u68 68) u104 104),(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩,Z3786⟩⟩,⟨⟨⟨Z267,(R (R Z4304 u26 26) u90 90),Z267,Z267⟩,⟨(R u30 Z1078 30),(R (R (R Z5389 u26 26) u90 90) u127 127),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u57 Z2095 57),Z6248,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2955 121),(R (R Z7132 u28 28) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z430 65),Z5012,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1231 u84 84),Z5492,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u36 (R u12 Z2257 12) 36),(R Z6536 u28 28),(R u36 (R u12 Z2257 12) 36),(R u36 (R u12 Z2257 12) 36)⟩,⟨Z3341,(R Z7447 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u30 Z664 30),(R Z5145 u84 84),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1585,(R Z5652 u127 127),Z1585,Z1585⟩,⟨(R Z2450 u127 127),(R (R Z6774 u68 68) u104 104),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3620,Z7727,Z3620,Z3620⟩⟩,⟨⟨(R u1 Z823 1),(R Z5311 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1836 36),(R Z5988 u68 68),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6897,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5333 u26 26) u90 90) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1923 u117 117),Z6048,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2826,Z6976,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z311 7),(R Z4645 u127 127),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R Z1126 u94 94),(R (R Z5409 u26 26) u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2167,Z6348,Z2167,Z2167⟩,⟨(R u57 Z3031 57),Z7204,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z538,(R Z5065 u84 84),Z538,Z538⟩,⟨Z1376,(R Z5540 u93 93),Z1376,Z1376⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6656 u104 104),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3441,(R Z7522 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5191 u84 84) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5772,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u57 Z2509 57),(R Z6814 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3712,Z7772,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4192 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R Z5350 u26 26) u90 90),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R Z1973 u104 104),Z6120,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2858,Z7049,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4938 u26 26) u90 90) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),(R (R Z5427 u93 93) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u99 Z2217 99),(R Z6410 u28 28),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u116 Z3106 116),Z7261,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R (R Z5083 u26 26) u84 84) u90 90),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5571 u93 93) u127 127),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 Z2393 126),(R (R Z6721 u28 28) u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3505,(R Z7591 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z748 71),(R Z5224 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1725 36),(R Z5822 u127 127),(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R u116 Z2590 116),(R (R Z6845 u28 28) u68 68),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3759⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4284 u26 26) u90 90),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1041,(R (R Z5377 u26 26) u90 90),Z1041,Z1041⟩,⟨(R u71 Z2023 71),Z6192,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2939 57),Z7091,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4959,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1205,Z5458,Z1205,Z1205⟩,⟨Z2245,(R Z6476 u104 104),Z2245,Z2245⟩,⟨Z3319,(R Z7358 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z647,(R (R (R Z5114 u84 84) u93 93) u127 127),Z647,Z647⟩,⟨Z1553,Z5635,Z1553,Z1553⟩,⟨Z2425,(R Z6748 u68 68),Z2425,Z2425⟩,⟨Z3550,(R Z7648 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z799,Z5285,Z799,Z799⟩,⟨(R Z1764 u100 100),(R Z5852 u127 127),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2646 116),Z6884,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3801⟩⟩,⟨⟨⟨Z284,(R (R (R Z4311 u26 26) u90 90) u127 127),Z284,Z284⟩,⟨(R u30 Z1087 30),(R (R (R Z5393 u26 26) u90 90) u117 117),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u121 Z2119 121),Z6272,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2959 121),Z7141,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u12 Z453 12),(R Z5028 u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u121 Z1276 121),(R Z5503 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u12 Z2261 12),(R (R Z6552 u28 28) u104 104),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3376,Z7457,Z3376,Z3376⟩⟩,⟨⟨Z679,(R Z5151 u84 84),Z679,Z679⟩,⟨(R (R Z1603 u93 93) u127 127),Z5722,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2454,(R Z6782 u68 68),Z2454,Z2454⟩,⟨Z3658,(R Z7737 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5316 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z5998 u68 68),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z6905,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4059 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5337 u26 26) u90 90) u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1931,(R Z6064 u28 28),Z1931,Z1931⟩,⟨Z2830,(R Z6993 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z318 71),(R Z4671 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2177,(R Z6362 u28 28),Z2177,Z2177⟩,⟨(R u121 Z3046 121),(R Z7217 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z5069 u84 84) u117 117),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1384,(R Z5551 u93 93),Z1384,Z1384⟩,⟨Z2344,(R Z6676 u104 104),Z2344,Z2344⟩,⟨Z3449,Z7535,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5197 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),Z5780,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),(R Z6821 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3718,Z7804,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4255 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z969 u67 67),(R (R Z5365 u26 26) u90 90),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1977,(R Z6132 u28 28),Z1977,Z1977⟩,⟨(R Z2876 u127 127),(R Z7063 u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4943 u26 26) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),Z5432,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u99 Z2223 99),(R Z6430 u104 104),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u126 Z3197 126),Z7287,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z606,(R (R (R (R Z5087 u26 26) u84 84) u90 90) u127 127),Z606,Z606⟩,⟨(R u30 Z1449 30),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2402,(R Z6727 u68 68),Z2402,Z2402⟩,⟨Z3512,(R Z7596 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z758,Z5236,Z758,Z758⟩,⟨Z1743,(R Z5832 u117 117),Z1743,Z1743⟩,⟨(R u116 Z2602 116),(R Z6857 u68 68),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4291 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,(R (R (R Z5381 u26 26) u90 90) u127 127),Z1049,Z1049⟩,⟨(R u36 Z2042 36),Z6212,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z2946 57),Z7103,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4971 u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1212,Z5471,Z1212,Z1212⟩,⟨(R u12 Z2249 12),(R Z6496 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3324,(R Z7401 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z652,(R (R Z5123 u84 84) u117 117),Z652,Z652⟩,⟨Z1566,Z5640,Z1566,Z1566⟩,⟨Z2429,(R Z6753 u68 68),Z2429,Z2429⟩,⟨Z3579,(R Z7678 u104 104),Z3579,Z3579⟩⟩,⟨⟨(R Z806 u76 76),Z5295,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u100 100),(R Z5960 u68 68),(R (R u99 (R Z1813 u67 67) 99) u100 100),(R (R u99 (R Z1813 u67 67) 99) u100 100)⟩,⟨(R u99 Z2655 99),Z6888,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3808⟩⟩,⟨⟨⟨Z289,(R Z4391 u93 93),Z289,Z289⟩,⟨(R Z1099 u54 54),(R (R Z5397 u26 26) u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u121 Z2126 121),Z6292,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2963 121),(R Z7158 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z488 u76 76),(R Z5035 u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1358,(R Z5510 u93 93),Z1358,Z1358⟩,⟨Z2274,(R Z6560 u28 28),Z2274,Z2274⟩,⟨Z3385,Z7483,Z3385,Z3385⟩⟩,⟨⟨Z687,(R Z5165 u84 84),Z687,Z687⟩,⟨(R u30 Z1608 30),Z5733,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6795 u68 68),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3668,(R Z7744 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5320 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1879,(R (R Z6010 u68 68) u104 104),Z1879,Z1879⟩,⟨(R (R Z2741 u54 54) u61 61),Z6919,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3864,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z864,(R (R Z5325 u26 26) u90 90),Z864,Z864⟩,⟨Z1895,(R Z6028 u68 68),Z1895,Z1895⟩,⟨(R u126 Z2812 126),(R Z6936 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z294,(R Z4411 u93 93),Z294,Z294⟩,⟨Z1112,(R (R (R Z5402 u26 26) u90 90) u127 127),Z1112,Z1112⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6310 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3018,Z7167,Z3018,Z3018⟩⟩,⟨⟨Z493,(R Z5052 u117 117),Z493,Z493⟩,⟨Z1368,(R Z5515 u93 93),Z1368,Z1368⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z6584 u104 104),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3424,(R Z7502 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z5174 u84 84) u117 117),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1638,Z5744,Z1638,Z1638⟩,⟨Z2493,(R (R Z6801 u68 68) u104 104),Z2493,Z2493⟩,⟨Z3675,(R (R Z7759 u28 28) u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4124 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z938,(R (R Z5343 u26 26) u90 90),Z938,Z938⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6084 u104 104),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2839,Z7038,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z325 71),(R Z4911 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),(R Z5418 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2187,(R Z6382 u104 104),Z2187,Z2187⟩,⟨(R u121 Z3060 121),Z7244,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u12 Z551 12),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1390,(R (R Z5562 u93 93) u117 117),Z1390,Z1390⟩,⟨(R u126 Z2380 126),Z6708,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3488,Z7563,Z3488,Z3488⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5202 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5788 u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2560,(R (R Z6834 u68 68) u104 104),Z2560,Z2560⟩,⟨Z3737,Z7837,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4263 u26 26) u90 90),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5370 u26 26) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1993 7),Z6160,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7077 u104 104),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4948 u26 26) u90 90) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1189,Z5437,Z1189,Z1189⟩,⟨(R u99 Z2232 99),Z6448,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7303,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z621,(R (R Z5101 u84 84) u127 127),Z621,Z621⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5607 u127 127),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2411,(R Z6735 u68 68),Z2411,Z2411⟩,⟨Z3522,Z7627,Z3522,Z3522⟩⟩,⟨⟨(R u12 Z775 12),Z5262,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1757,(R Z5843 u117 117),Z1757,Z1757⟩,⟨(R Z2635 u52 52),(R (R Z6869 u68 68) u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4300 u26 26) u90 90) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z5386 u26 26) u90 90) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2083,Z6236,Z2083,Z2083⟩,⟨(R u121 Z2952 121),Z7124,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z424 65),Z5005,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1228,(R Z5484 u117 117),Z1228,Z1228⟩,⟨Z2254,Z6524,Z2254,Z2254⟩,⟨Z3335,Z7419,Z3335,Z3335⟩⟩,⟨⟨(R u30 Z658 30),(R Z5141 u84 84),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1578,(R Z5648 u117 117),Z1578,Z1578⟩,⟨Z2440,(R Z6760 u68 68),Z2440,Z2440⟩,⟨Z3611,(R Z7707 u104 104),Z3611,Z3611⟩⟩,⟨⟨Z811,(R Z5308 u117 117),Z811,Z811⟩,⟨(R u36 Z1829 36),(R Z5976 u68 68),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u116 Z2697 116),Z6893,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,(R (R (R Z5330 u26 26) u90 90) u93 93),Z897,Z897⟩,⟨Z1919,Z6040,Z1919,Z1919⟩,⟨(R u126 Z2818 126),Z6955,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z298,(R Z4467 u127 127),Z298,Z298⟩,⟨Z1121,(R (R Z5406 u26 26) u90 90),Z1121,Z1121⟩,⟨Z2163,(R Z6332 u104 104),Z2163,Z2163⟩,⟨(R u57 Z3022 57),(R Z7192 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z519,(R (R (R Z5057 u26 26) u84 84) u90 90),Z519,Z519⟩,⟨Z1373,(R (R Z5520 u93 93) u127 127),Z1373,Z1373⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6610 u104 104),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3434,(R Z7512 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z5183 u84 84) u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5754,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6809 u68 68),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3707,(R Z7765 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4172 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z943,(R (R Z5347 u26 26) u90 90),Z943,Z943⟩,⟨Z1969,Z6108,Z1969,Z1969⟩,⟨Z2850,(R Z7043 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4921 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),(R Z5423 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2210 u35 35),Z6400,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7253 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z559 12),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1427,(R Z5567 u93 93),Z1427,Z1427⟩,⟨(R u126 Z2388 126),(R Z6717 u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3500,Z7584,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5206 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1714 36),(R (R Z5813 u117 117) u127 127),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6842 u28 28) u68 68),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3756⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R Z4276 u26 26) u90 90),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1023,(R (R Z5374 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u71 Z2019 71),Z6180,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 Z2911 116),Z7084,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z4953,(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨Z1200,Z5454,Z1200,Z1200⟩,⟨Z2242,Z6462,Z2242,Z2242⟩,⟨(R (R Z3234 u61 61) u64 64),Z7339,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z629,(R (R Z5110 u84 84) u93 93),Z629,Z629⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5628 u117 117),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2415,(R Z6740 u68 68),Z2415,Z2415⟩,⟨Z3545,(R Z7638 u104 104),Z3545,Z3545⟩⟩,⟨⟨Z788,Z5270,Z788,Z788⟩,⟨(R Z1761 u100 100),(R (R Z5849 u117 117) u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2643 116),(R (R Z6877 u68 68) u104 104),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3787⟩⟩,⟨⟨⟨Z268,(R (R Z4307 u26 26) u90 90),Z268,Z268⟩,⟨Z1079,(R (R Z5390 u26 26) u90 90),Z1079,Z1079⟩,⟨(R u121 Z2112 121),Z6252,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2956 121),(R Z7133 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z431 65),Z5013,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1233 u84 84),(R Z5493 u127 127),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u12 Z2258 12),(R Z6538 u28 28),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3372,(R (R Z7448 u28 28) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u30 Z666 30),(R Z5146 u84 84),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R Z1600 u93 93),Z5714,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2451 u127 127),(R Z6775 u68 68),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3653,Z7729,Z3653,Z3653⟩⟩,⟨⟨(R u1 Z825 1),(R Z5312 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R u36 (R Z1839 u35 35) 36) u52 52),(R (R Z5990 u28 28) u68 68),(R (R u36 (R Z1839 u35 35) 36) u52 52),(R (R u36 (R Z1839 u35 35) 36) u52 52)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z6898,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z913 u84 84),(R (R (R Z5334 u26 26) u90 90) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1924,Z6052,Z1924,Z1924⟩,⟨Z2827,Z6978,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z314 7),(R Z4648 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1127 u94 94),(R (R Z5410 u26 26) u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2171,Z6352,Z2171,Z2171⟩,⟨(R u57 Z3032 57),(R Z7205 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z5066 u84 84),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1377,(R (R Z5541 u93 93) u127 127),Z1377,Z1377⟩,⟨Z2334,Z6660,Z2334,Z2334⟩,⟨Z3443,(R Z7523 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5193 u26 26) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,Z5776,Z1659,Z1659⟩,⟨(R u57 Z2512 57),(R Z6817 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3713,(R Z7787 u104 104),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4221,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R (R Z5351 u26 26) u90 90) u127 127),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z1974 u104 104),Z6124,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2872 u117 117) u127 127),Z7052,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4939 u26 26) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),(R Z5428 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2219,(R Z6412 u28 28),Z2219,Z2219⟩,⟨(R u116 Z3117 116),Z7268,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5576 u93 93) u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2394 126),(R Z6723 u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3508,(R (R Z7592 u28 28) u104 104),Z3508,Z3508⟩⟩,⟨⟨(R u71 Z749 71),(R Z5225 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1726 36),(R Z5827 u127 127),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2596,(R (R Z6847 u28 28) u68 68),Z2596,Z2596⟩,Z3760⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),(R (R Z4285 u26 26) u90 90),(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨Z1044,(R (R (R Z5378 u26 26) u90 90) u117 117),Z1044,Z1044⟩,⟨(R u36 Z2035 36),(R Z6194 u28 28),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u57 Z2940 57),Z7096,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4962 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1206,Z5461,Z1206,Z1206⟩,⟨(R u12 Z2246 12),Z6480,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3320,Z7394,Z3320,Z3320⟩⟩,⟨⟨(R Z649 u93 93),(R Z5119 u84 84),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1554,Z5636,Z1554,Z1554⟩,⟨Z2426,(R Z6749 u68 68),Z2426,Z2426⟩,⟨Z3572,(R Z7662 u104 104),Z3572,Z3572⟩⟩,⟨⟨Z800,(R Z5288 u117 117),Z800,Z800⟩,⟨(R u99 Z1803 99),(R (R Z5871 u117 117) u127 127),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R u116 (R u99 Z2647 99) 116),Z6885,(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩,Z3803⟩⟩,⟨⟨⟨Z285,Z4319,Z285,Z285⟩,⟨Z1088,(R (R Z5394 u26 26) u90 90),Z1088,Z1088⟩,⟨(R u121 Z2121 121),(R Z6276 u104 104),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2960 121),Z7146,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z473,Z5029,Z473,Z473⟩,⟨(R u121 Z1277 121),(R (R Z5505 u117 117) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u36 (R u12 Z2262 12) 36),(R Z6554 u28 28),(R u36 (R u12 Z2262 12) 36),(R u36 (R u12 Z2262 12) 36)⟩,⟨Z3378,Z7464,Z3378,Z3378⟩⟩,⟨⟨Z680,(R (R Z5156 u84 84) u127 127),Z680,Z680⟩,⟨(R Z1604 u127 127),Z5725,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2459,(R (R Z6783 u28 28) u68 68),Z2459,Z2459⟩,⟨Z3661,(R Z7740 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5317 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,(R Z6000 u68 68),Z1871,Z1871⟩,⟨Z2735,Z6906,Z2735,Z2735⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4060 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R (R (R Z5338 u26 26) u90 90) u93 93),Z917,Z917⟩,⟨Z1937,Z6068,Z1937,Z1937⟩,⟨Z2833,(R Z6995 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4719 u117 117) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),(R (R (R (R Z5414 u26 26) u90 90) u117 117) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2180,(R Z6364 u28 28),Z2180,Z2180⟩,⟨(R u121 Z3047 121),Z7223,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z545 u67 67),(R Z5071 u84 84),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1385,(R (R Z5555 u93 93) u117 117),Z1385,Z1385⟩,⟨Z2345,(R Z6680 u104 104),Z2345,Z2345⟩,⟨Z3452,(R Z7541 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5198 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),(R Z5782 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),(R Z6825 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3719,(R Z7808 u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4256 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z971,(R (R Z5366 u26 26) u90 90),Z971,Z971⟩,⟨(R u7 Z1981 7),Z6136,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7064,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4944 u26 26) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),Z5433,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u99 Z2224 99),(R Z6432 u104 104),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u126 Z3198 126),Z7289,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z609,(R (R Z5088 u84 84) u93 93),Z609,Z609⟩,⟨(R u30 Z1450 30),(R (R Z5585 u93 93) u127 127),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2403,(R Z6731 u68 68),Z2403,Z2403⟩,⟨Z3515,(R Z7607 u104 104),Z3515,Z3515⟩⟩,⟨⟨Z762,Z5241,Z762,Z762⟩,⟨Z1744,(R (R Z5834 u117 117) u127 127),Z1744,Z1744⟩,⟨Z2605,(R (R Z6858 u68 68) u104 104),Z2605,Z2605⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4292 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1070 u93 93),(R (R Z5382 u26 26) u90 90),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u36 Z2043 36),(R Z6216 u104 104),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7107,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),Z4981,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1217,(R Z5472 u127 127),Z1217,Z1217⟩,⟨(R u36 Z2250 36),Z6500,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3325,Z7403,Z3325,Z3325⟩⟩,⟨⟨Z653,(R Z5124 u84 84),Z653,Z653⟩,⟨Z1571,(R Z5642 u127 127),Z1571,Z1571⟩,⟨Z2431,(R (R Z6754 u28 28) u68 68),Z2431,Z2431⟩,⟨Z3591,Z7682,Z3591,Z3591⟩⟩,⟨⟨(R Z807 u76 76),Z5296,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),(R Z5964 u68 68),(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,⟨(R u99 Z2658 99),Z6889,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3809⟩⟩,⟨⟨⟨Z290,(R Z4392 u93 93),Z290,Z290⟩,⟨Z1103,(R (R Z5398 u26 26) u90 90),Z1103,Z1103⟩,⟨(R u121 Z2128 121),Z6296,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2964 121),Z7159,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5037,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1362 u28 28),(R Z5511 u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2280,(R Z6566 u28 28),Z2280,Z2280⟩,⟨Z3386,Z7489,Z3386,Z3386⟩⟩,⟨⟨Z689,(R (R Z5168 u84 84) u117 117),Z689,Z689⟩,⟨(R u30 Z1609 30),Z5736,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R Z2479 u64 64),(R (R Z6796 u28 28) u68 68),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3670,(R Z7745 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5321 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1885,(R (R Z6012 u68 68) u104 104),Z1885,Z1885⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6927 u104 104),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38486 ok38486)
